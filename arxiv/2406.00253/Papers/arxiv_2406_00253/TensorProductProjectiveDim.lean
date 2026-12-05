module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.TensorProduct
public import Papers.arxiv_2406_00253.TensorProductRestrict

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Tensor
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Projective Dimension of Tensor Products of Modules (Lemma 4.1(1))

This module formalizes the projective-dimension additivity ingredient of Lemma 4.1(1)
(`lem:tensor product`) of Ruoyu Guo's *Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`),
Section 4: for nontrivial right modules `M` and `N` over finite-dimensional `K`-algebras `Λ₁`
and `Λ₂`, `pd_{(Λ₁ ⊗ Λ₂)ᵒᵖ}(M ⊗ N) = pd_{Λ₁ᵒᵖ} M + pd_{Λ₂ᵒᵖ} N`.

## Main results

* `projectiveDimension_tensorRight_eq_add`: for nontrivial modules `M ∈ Mod Λ₁` and `N ∈ Mod Λ₂`
  over finite-dimensional `K`-algebras, `pd_{(Λ₁ ⊗ Λ₂)ᵒᵖ}(M ⊗ N) = pd_{Λ₁ᵒᵖ} M + pd_{Λ₂ᵒᵖ} N`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TensorProduct

universe u v w

private lemma nontrivial_tensorProduct_of_field (K : Type u) [Field K]
    (M : Type v) [AddCommGroup M] [Module K M] [Nontrivial M]
    (N : Type w) [AddCommGroup N] [Module K N] [Nontrivial N] :
    Nontrivial (M ⊗[K] N) := by
  let bM := Module.Basis.ofVectorSpace K M
  let bN := Module.Basis.ofVectorSpace K N
  let b := bM.tensorProduct bN
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have hm_repr : bM.repr m ≠ 0 := fun h ↦ hm (bM.repr.injective (h.trans (map_zero _).symm))
  have hn_repr : bN.repr n ≠ 0 := fun h ↦ hn (bN.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, bM.repr m i ≠ 0 := Finsupp.ne_iff.mp hm_repr
  obtain ⟨j, hj⟩ : ∃ j, bN.repr n j ≠ 0 := Finsupp.ne_iff.mp hn_repr
  have hne : m ⊗ₜ[K] n ≠ 0 := by
    intro hzero
    have h0 : b.repr (m ⊗ₜ[K] n) (i, j) = 0 := by rw [hzero, map_zero, Finsupp.zero_apply]
    rw [bM.tensorProduct_repr_tmul_apply bN m n i j, smul_eq_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hj h0
    · exact hi h0
  exact ⟨⟨0, m ⊗ₜ[K] n, hne.symm⟩⟩

private lemma hasProjectiveDimensionLT_tensorRight_add (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] :
    ∀ (s p q : ℕ), p + q = s →
      ∀ (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
        (N : Type u) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N],
        HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ M) (p + 1) →
        HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ N) (q + 1) →
        let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
        HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) (p + q + 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p q hpq M _ _ _ _ N _ _ _ _ hM hN
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    rcases p with _ | p'
    · rcases q with _ | q'
      · have hMp : Module.Projective Λ₁ᵐᵒᵖ M :=
          (IsProjective.iff_projective M).mpr
            ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₁ᵐᵒᵖ M)).mpr hM)
        have hNp : Module.Projective Λ₂ᵐᵒᵖ N :=
          (IsProjective.iff_projective N).mpr
            ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₂ᵐᵒᵖ N)).mpr hN)
        have hMNp : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) :=
          moduleProjective_tensorRight K Λ₁ Λ₂ M N
        exact (projective_iff_hasProjectiveDimensionLT_one
          (X := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N))).mp
          ((IsProjective.iff_projective (M ⊗[K] N)).mp hMNp)
      · let Q := KRightMod K Λ₂ (N →₀ Λ₂ᵐᵒᵖ)
        let ρ : Q →ₗ[Λ₂ᵐᵒᵖ] N :=
          (Finsupp.linearCombination Λ₂ᵐᵒᵖ id).comp (KRightMod.linearEquiv K Λ₂ _).toLinearMap
        have hρ_surj : Function.Surjective ρ := fun n ↦
          ⟨KRightMod.ofOrig (Finsupp.single n 1), by
            change Finsupp.linearCombination Λ₂ᵐᵒᵖ id (Finsupp.single n 1) = n
            simp⟩
        let K₂ := KRightMod K Λ₂ (LinearMap.ker ρ)
        let ι₂ : K₂ →ₗ[Λ₂ᵐᵒᵖ] Q :=
          (LinearMap.ker ρ).subtype.comp (KRightMod.linearEquiv K Λ₂ _).toLinearMap
        have hι₂_inj : Function.Injective ι₂ :=
          Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₂ _).injective
        have hex_N : Function.Exact (ι₂.restrictScalars K) (ρ.restrictScalars K) := by
          intro x
          exact ⟨fun hx ↦ ⟨KRightMod.ofOrig ⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩,
            by rintro ⟨z, rfl⟩; exact LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₂ _) z).2⟩
        have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ (LinearMap.ker ρ)) (q' + 1) :=
          (ρ.hasProjectiveDimensionLE_succ_iff_ker hρ_surj q').mp hN
        have hK₂ : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ K₂) (q' + 1) :=
          hasProjectiveDimensionLT_of_iso (KRightMod.linearEquiv K Λ₂ _).symm.toModuleIso (q' + 1)
        let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ M K₂
        let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
        let ι₂M : (M ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] Q) :=
          tensorRightMap K Λ₁ Λ₂ LinearMap.id ι₂
        let ρM : (M ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) :=
          tensorRightMap K Λ₁ Λ₂ LinearMap.id ρ
        have hρM_surj : Function.Surjective ρM := by
          intro y
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ ih₁ ih₂ =>
            obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
          | tmul m n =>
            obtain ⟨q₀, rfl⟩ := hρ_surj n
            exact ⟨m ⊗ₜ[K] q₀, TensorProduct.map_tmul _ _ m q₀⟩
        have hex_MN : Function.Exact ι₂M ρM := Module.Flat.lTensor_exact M hex_N
        have hι₂M_inj : Function.Injective ι₂M :=
          injective_tensorRightMap_right K Λ₁ Λ₂ M hι₂_inj
        let T : ShortComplex (ModuleCat.{u} (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
          ModuleCat.shortComplexOfCompEqZero ι₂M ρM (by
            ext x
            exact hex_MN.apply_apply_eq_zero x)
        have hT : T.ShortExact :=
          ModuleCat.shortComplex_shortExact T hex_MN hι₂M_inj hρM_surj
        have hX₁ : HasProjectiveDimensionLT T.X₁ (0 + (q' + 1)) := by
          simpa using ih q' (by omega) 0 q' (Nat.zero_add q') M K₂ hM hK₂
        have _ : HasProjectiveDimensionLT T.X₂ (0 + 0 + 1) := by
          have hMp : Module.Projective Λ₁ᵐᵒᵖ M :=
            (IsProjective.iff_projective M).mpr
              ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₁ᵐᵒᵖ M)).mpr hM)
          have hMQp : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) :=
            moduleProjective_tensorRight K Λ₁ Λ₂ M Q
          exact (projective_iff_hasProjectiveDimensionLT_one
            (X := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q))).mp
            ((IsProjective.iff_projective (M ⊗[K] Q)).mp hMQp)
        have hX₂ : HasProjectiveDimensionLT T.X₂ (0 + (q' + 1) + 1) :=
          hasProjectiveDimensionLT_of_ge T.X₂ 1 (0 + (q' + 1) + 1) (by omega)
        exact hT.hasProjectiveDimensionLT_X₃ (0 + (q' + 1)) hX₁ hX₂
    · let P := KRightMod K Λ₁ (M →₀ Λ₁ᵐᵒᵖ)
      let π : P →ₗ[Λ₁ᵐᵒᵖ] M :=
        (Finsupp.linearCombination Λ₁ᵐᵒᵖ id).comp (KRightMod.linearEquiv K Λ₁ _).toLinearMap
      have hπ_surj : Function.Surjective π := fun m ↦
        ⟨KRightMod.ofOrig (Finsupp.single m 1), by
          change Finsupp.linearCombination Λ₁ᵐᵒᵖ id (Finsupp.single m 1) = m
          simp⟩
      let K₁ := KRightMod K Λ₁ (LinearMap.ker π)
      let ι₁ : K₁ →ₗ[Λ₁ᵐᵒᵖ] P :=
        (LinearMap.ker π).subtype.comp (KRightMod.linearEquiv K Λ₁ _).toLinearMap
      have hι₁_inj : Function.Injective ι₁ :=
        Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₁ _).injective
      have hex_M : Function.Exact (ι₁.restrictScalars K) (π.restrictScalars K) := by
        intro x
        exact ⟨fun hx ↦ ⟨KRightMod.ofOrig ⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩,
          by rintro ⟨z, rfl⟩; exact LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₁ _) z).2⟩
      have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ (LinearMap.ker π)) (p' + 1) :=
        (π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj p').mp hM
      have hK₁ : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ K₁) (p' + 1) :=
        hasProjectiveDimensionLT_of_iso (KRightMod.linearEquiv K Λ₁ _).symm.toModuleIso (p' + 1)
      let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ K₁ N
      let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ P N
      let ι₁N : (K₁ ⊗[K] N) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] N) :=
        tensorRightMap K Λ₁ Λ₂ ι₁ LinearMap.id
      let πN : (P ⊗[K] N) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) :=
        tensorRightMap K Λ₁ Λ₂ π LinearMap.id
      have hπN_surj : Function.Surjective πN := by
        intro y
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ ih₁ ih₂ =>
          obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
        | tmul m n =>
          obtain ⟨p₀, rfl⟩ := hπ_surj m
          exact ⟨p₀ ⊗ₜ[K] n, TensorProduct.map_tmul _ _ p₀ n⟩
      have hex_MN : Function.Exact ι₁N πN := Module.Flat.rTensor_exact N hex_M
      have hι₁N_inj : Function.Injective ι₁N :=
        injective_tensorRightMap_left K Λ₁ Λ₂ N hι₁_inj
      let T : ShortComplex (ModuleCat.{u} (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
        ModuleCat.shortComplexOfCompEqZero ι₁N πN (by
          ext x
          exact hex_MN.apply_apply_eq_zero x)
      have hT : T.ShortExact :=
        ModuleCat.shortComplex_shortExact T hex_MN hι₁N_inj hπN_surj
      have ihK₁ : HasProjectiveDimensionLT T.X₁ (p' + q + 1) :=
        ih (p' + q) (by omega) p' q rfl K₁ N hK₁ hN
      have _ : HasProjectiveDimensionLT T.X₂ (0 + q + 1) :=
        ih q (by omega) 0 q (Nat.zero_add q) P N
          ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₁ᵐᵒᵖ P)).mp
            ((IsProjective.iff_projective P).mp inferInstance)) hN
      have hX₂ : HasProjectiveDimensionLT T.X₂ (p' + 1 + q + 1) :=
        hasProjectiveDimensionLT_of_ge T.X₂ (0 + q + 1) (p' + 1 + q + 1) (by omega)
      have hX₁ : HasProjectiveDimensionLT T.X₁ (p' + 1 + q) := by
        have heq : p' + q + 1 = p' + 1 + q := by omega
        rwa [← heq]
      exact hT.hasProjectiveDimensionLT_X₃ (p' + 1 + q) hX₁ hX₂

private lemma withBot_top_add {x : WithBot ℕ∞} (hx : x ≠ ⊥) :
    (⊤ : WithBot ℕ∞) + x = ⊤ := by
  cases x with
  | bot => exact absurd rfl hx
  | coe _ => rfl

private lemma withBot_add_top {x : WithBot ℕ∞} (hx : x ≠ ⊥) :
    x + (⊤ : WithBot ℕ∞) = ⊤ := by
  cases x with
  | bot => exact absurd rfl hx
  | coe _ => simp

private lemma projectiveDimension_eq_of_iso {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
    (e : X ≅ Y) :
    CategoryTheory.projectiveDimension X = CategoryTheory.projectiveDimension Y := by
  have hle : ∀ {A B : ModuleCat.{u} R}, (A ≅ B) →
      CategoryTheory.projectiveDimension A ≤ CategoryTheory.projectiveDimension B := by
    intro A B iso
    cases hB : CategoryTheory.projectiveDimension B with
    | bot =>
      have hA : Limits.IsZero A := iso.isZero_iff.mpr ((projectiveDimension_eq_bot_iff B).mp hB)
      rw [(projectiveDimension_eq_bot_iff A).mpr hA]
    | coe d =>
      cases d with
      | top =>
        have htop : (↑(⊤ : ℕ∞) : WithBot ℕ∞) = ⊤ := rfl
        rw [htop]
        exact le_top
      | coe n =>
        have hB_lt : HasProjectiveDimensionLT B (n + 1) :=
          (projectiveDimension_le_iff B n).mp (hB ▸ le_rfl)
        have hA_lt : HasProjectiveDimensionLT A (n + 1) :=
          hasProjectiveDimensionLT_of_iso iso.symm (n + 1)
        exact (projectiveDimension_le_iff A n).mpr hA_lt
  exact le_antisymm (hle e) (hle e.symm)

private lemma ideal_map_left_mul_right_mem (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (J : Ideal Λ₁ᵐᵒᵖ) [J.IsTwoSided] (z : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)
    (hz : z ∈ Ideal.map
      ((Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)) J)
    (y : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :
    z * y ∈ Ideal.map
      ((Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)) J := by
  let ι_L : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
  refine Submodule.span_induction
    (p := fun w _ ↦ ∀ y', w * y' ∈ Ideal.map ι_L J)
    ?_ (fun y' ↦ by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun w₁ w₂ _ _ ih1 ih2 y' ↦ by rw [add_mul]; exact Submodule.add_mem _ (ih1 y') (ih2 y'))
    (fun c w _ ihw y' ↦ by
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ c (ihw y')) hz y
  rintro _ ⟨x, hx, rfl⟩ y'
  obtain ⟨y₀, rfl⟩ := MulOpposite.op_surjective y'
  induction y₀ using TensorProduct.inductionOn with
  | add u₁ u₂ ih1 ih2 => rw [MulOpposite.op_add, mul_add]; exact Submodule.add_mem _ ih1 ih2
  | tmul a b =>
    have heq : ι_L x * op (a ⊗ₜ[K] b) = op ((1 : Λ₁) ⊗ₜ[K] b) * ι_L (x * op a) := by
      apply unop_injective
      change (a ⊗ₜ[K] b) * (unop x ⊗ₜ[K] (1 : Λ₂)) =
        (unop (x * op a) ⊗ₜ[K] (1 : Λ₂)) * ((1 : Λ₁) ⊗ₜ[K] b)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ι_L (Ideal.mul_mem_right (op a) J hx))

private lemma ideal_map_right_mul_right_mem (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (J : Ideal Λ₂ᵐᵒᵖ) [J.IsTwoSided] (z : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)
    (hz : z ∈ Ideal.map
      ((Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeRight.toRingHom : Λ₂ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)) J)
    (y : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :
    z * y ∈ Ideal.map
      ((Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeRight.toRingHom : Λ₂ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)) J := by
  let ι_R : Λ₂ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
      (Algebra.TensorProduct.includeRight.toRingHom : Λ₂ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
  refine Submodule.span_induction
    (p := fun w _ ↦ ∀ y', w * y' ∈ Ideal.map ι_R J)
    ?_ (fun y' ↦ by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun w₁ w₂ _ _ ih1 ih2 y' ↦ by rw [add_mul]; exact Submodule.add_mem _ (ih1 y') (ih2 y'))
    (fun c w _ ihw y' ↦ by
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ c (ihw y')) hz y
  rintro _ ⟨x, hx, rfl⟩ y'
  obtain ⟨y₀, rfl⟩ := MulOpposite.op_surjective y'
  induction y₀ using TensorProduct.inductionOn with
  | add u₁ u₂ ih1 ih2 => rw [MulOpposite.op_add, mul_add]; exact Submodule.add_mem _ ih1 ih2
  | tmul a b =>
    have heq : ι_R x * op (a ⊗ₜ[K] b) = op (a ⊗ₜ[K] (1 : Λ₂)) * ι_R (x * op b) := by
      apply unop_injective
      change (a ⊗ₜ[K] b) * ((1 : Λ₁) ⊗ₜ[K] unop x) =
        ((1 : Λ₁) ⊗ₜ[K] unop (x * op b)) * (a ⊗ₜ[K] (1 : Λ₂))
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ι_R (Ideal.mul_mem_right (op b) J hx))

private lemma tensorRight_jacobson_sup_nilpotent (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [IsSemiprimaryRing Λ₁ᵐᵒᵖ]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [IsSemiprimaryRing Λ₂ᵐᵒᵖ] :
    let ι_L : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let ι_R : Λ₂ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeRight.toRingHom : Λ₂ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    ∃ N : ℕ, (Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ) ⊔
      Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ)) ^ N = ⊥ := by
  intro ι_L ι_R
  obtain ⟨N₁, hN₁⟩ := IsSemiprimaryRing.isNilpotent (R := Λ₁ᵐᵒᵖ)
  obtain ⟨N₂, hN₂⟩ := IsSemiprimaryRing.isNilpotent (R := Λ₂ᵐᵒᵖ)
  have hL_idem : ∀ k : ℕ, (Ring.jacobson Λ₁ᵐᵒᵖ ^ k).IsTwoSided := fun k ↦ by
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; infer_instance
    | succ k ih =>
      rw [Submodule.pow_succ]
      exact ⟨fun {x y} hx ↦ by
        refine Submodule.mul_induction_on hx
          (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
        rw [mul_assoc]
        exact Ideal.mul_mem_mul ha (Ideal.mul_mem_right y _ hb)⟩
  have hR_idem : ∀ k : ℕ, (Ring.jacobson Λ₂ᵐᵒᵖ ^ k).IsTwoSided := fun k ↦ by
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; infer_instance
    | succ k ih =>
      rw [Submodule.pow_succ]
      exact ⟨fun {x y} hx ↦ by
        refine Submodule.mul_induction_on hx
          (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
        rw [mul_assoc]
        exact Ideal.mul_mem_mul ha (Ideal.mul_mem_right y _ hb)⟩
  have hL_right : ∀ k : ℕ, (Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ ^ k)).IsTwoSided := fun k ↦ by
    let _ := hL_idem k
    exact ⟨fun {x y} hx ↦ ideal_map_left_mul_right_mem K Λ₁ Λ₂ (Ring.jacobson Λ₁ᵐᵒᵖ ^ k) x hx y⟩
  have hR_right : ∀ k : ℕ, (Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ ^ k)).IsTwoSided := fun k ↦ by
    let _ := hR_idem k
    exact ⟨fun {x y} hx ↦ ideal_map_right_mul_right_mem K Λ₁ Λ₂ (Ring.jacobson Λ₂ᵐᵒᵖ ^ k) x hx y⟩
  have hpow_L : ∀ k : ℕ,
      (Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ)) ^ k ≤ Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
    | succ k ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      let _ := hL_idem (k + 1)
      let _ := hL_right (k + 1)
      refine (Ideal.mul_mono_left ih).trans (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
      refine Submodule.span_induction
        (p := fun w _ ↦ ∀ u ∈ Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ ^ k),
          u * w ∈ Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ ^ (k + 1)))
        ?_ (fun _ _ ↦ by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun w₁ w₂ _ _ ih1 ih2 u hu ↦ by
          rw [mul_add]; exact Submodule.add_mem _ (ih1 u hu) (ih2 u hu))
        (fun c w _ ihw u hu ↦ by
          rw [smul_eq_mul, ← mul_assoc]
          exact ihw (u * c) (Ideal.mul_mem_right c _ hu)) hb a ha
      rintro _ ⟨y, hy, rfl⟩ u hu
      refine Submodule.span_induction
        (p := fun v _ ↦
          v * ι_L y ∈ Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ ^ (k + 1)))
        ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun v₁ v₂ _ _ ih1 ih2 ↦ by rw [add_mul]; exact Submodule.add_mem _ ih1 ih2)
        (fun c v _ ihv ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c ihv) hu
      rintro _ ⟨x, hx, rfl⟩
      rw [← map_mul, Submodule.pow_succ]
      exact Ideal.mem_map_of_mem ι_L (Ideal.mul_mem_mul hx hy)
  have hpow_R : ∀ k : ℕ,
      (Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ)) ^ k ≤ Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
    | succ k ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      let _ := hR_idem k
      let _ := hR_idem (k + 1)
      let _ := hR_right k
      let _ := hR_right (k + 1)
      refine (Ideal.mul_mono_left ih).trans (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
      refine Submodule.span_induction
        (p := fun w _ ↦ ∀ u ∈ Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ ^ k),
          u * w ∈ Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ ^ (k + 1)))
        ?_ (fun _ _ ↦ by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun w₁ w₂ _ _ ih1 ih2 u hu ↦ by
          rw [mul_add]; exact Submodule.add_mem _ (ih1 u hu) (ih2 u hu))
        (fun c w _ ihw u hu ↦ by
          rw [smul_eq_mul, ← mul_assoc]
          exact ihw (u * c) (Ideal.mul_mem_right c _ hu)) hb a ha
      rintro _ ⟨y, hy, rfl⟩ u hu
      refine Submodule.span_induction
        (p := fun v _ ↦
          v * ι_R y ∈ Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ ^ (k + 1)))
        ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
        (fun v₁ v₂ _ _ ih1 ih2 ↦ by rw [add_mul]; exact Submodule.add_mem _ ih1 ih2)
        (fun c v _ ihv ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c ihv) hu
      rintro _ ⟨x, hx, rfl⟩
      rw [← map_mul, Submodule.pow_succ]
      exact Ideal.mem_map_of_mem ι_R (Ideal.mul_mem_mul hx hy)
  let _ : (Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ)).IsTwoSided :=
    ⟨fun {x y} hx ↦ ideal_map_left_mul_right_mem K Λ₁ Λ₂ (Ring.jacobson Λ₁ᵐᵒᵖ) x hx y⟩
  let _ : (Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ)).IsTwoSided :=
    ⟨fun {x y} hx ↦ ideal_map_right_mul_right_mem K Λ₁ Λ₂ (Ring.jacobson Λ₂ᵐᵒᵖ) x hx y⟩
  have hA : (Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ)) ^ N₁ = ⊥ := by
    rw [eq_bot_iff]
    refine (hpow_L N₁).trans ?_
    rw [hN₁]
    exact Ideal.map_le_iff_le_comap.mpr fun x (hx : x = 0) ↦ hx ▸ Submodule.zero_mem _
  have hB : (Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ)) ^ N₂ = ⊥ := by
    rw [eq_bot_iff]
    refine (hpow_R N₂).trans ?_
    rw [hN₂]
    exact Ideal.map_le_iff_le_comap.mpr fun x (hx : x = 0) ↦ hx ▸ Submodule.zero_mem _
  exact ⟨N₁ + N₂, ideal_sup_pow_eq_bot_of_two_sided _ _ hA hB⟩

private lemma module_jacobson_le_ring_jacobson_smul_top {R : Type u} [Ring R] [IsSemiprimaryRing R]
    (X : Type u) [AddCommGroup X] [Module R X] :
    Module.jacobson R X ≤ Ring.jacobson R • (⊤ : Submodule R X) := by
  have _ : IsSemisimpleModule R (X ⧸ (Ring.jacobson R • (⊤ : Submodule R X))) :=
    TauCeti.isSemisimpleModule_quotient_jacobson_smul_top R X
  have hker := IsSemisimpleModule.jacobson_le_ker
    (f := Submodule.mkQ (Ring.jacobson R • (⊤ : Submodule R X)))
  rwa [Submodule.ker_mkQ] at hker

private lemma tmul_mem_tensor_jacobson_prod (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (K₁ P K₂ Q : Type u)
    [AddCommGroup K₁] [Module Λ₁ᵐᵒᵖ K₁] [Module K K₁] [IsScalarTower K Λ₁ᵐᵒᵖ K₁]
    [AddCommGroup P] [Module Λ₁ᵐᵒᵖ P] [Module K P] [IsScalarTower K Λ₁ᵐᵒᵖ P]
    [AddCommGroup K₂] [Module Λ₂ᵐᵒᵖ K₂] [Module K K₂] [IsScalarTower K Λ₂ᵐᵒᵖ K₂]
    [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    (ι₁ : K₁ →ₗ[Λ₁ᵐᵒᵖ] P) (ι₂ : K₂ →ₗ[Λ₂ᵐᵒᵖ] Q)
    (hι₁ : ∀ k₁ : K₁, ι₁ k₁ ∈ Ring.jacobson Λ₁ᵐᵒᵖ • (⊤ : Submodule Λ₁ᵐᵒᵖ P))
    (hι₂ : ∀ k₂ : K₂, ι₂ k₂ ∈ Ring.jacobson Λ₂ᵐᵒᵖ • (⊤ : Submodule Λ₂ᵐᵒᵖ Q)) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ K₁ Q
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ P K₂
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ K₁ K₂
    let ι_L : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let ι_R : Λ₂ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeRight.toRingHom : Λ₂ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let I : Ideal (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      Ideal.map ι_L (Ring.jacobson Λ₁ᵐᵒᵖ) ⊔ Ideal.map ι_R (Ring.jacobson Λ₂ᵐᵒᵖ)
    let f₁₂ : (K₁ ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (K₁ ⊗[K] Q) :=
      tensorRightMap K Λ₁ Λ₂ LinearMap.id ι₂
    let f₂₁ : (K₁ ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] K₂) :=
      tensorRightMap K Λ₁ Λ₂ ι₁ LinearMap.id
    let ψ : (K₁ ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] ((K₁ ⊗[K] Q) × (P ⊗[K] K₂)) :=
      (LinearMap.inl _ _ _).comp (-f₁₂) + (LinearMap.inr _ _ _).comp f₂₁
    ∀ u : K₁ ⊗[K] K₂, ψ u ∈ I • (⊤ : Submodule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ((K₁ ⊗[K] Q) × (P ⊗[K] K₂))) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ K₁ Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ P K₂
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ K₁ K₂
  intro _ _ _ ι_L ι_R I f₁₂ f₂₁ ψ u
  let Mprod := (K₁ ⊗[K] Q) × (P ⊗[K] K₂)
  let target : Submodule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ Mprod := I • (⊤ : Submodule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ Mprod)
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | tmul k₁ k₂ =>
    have h1 : ((-(k₁ ⊗ₜ[K] ι₂ k₂), (0 : P ⊗[K] K₂)) : Mprod) ∈ target := by
      refine Submodule.smul_induction_on
        (p := fun x : Q ↦ ((-(k₁ ⊗ₜ[K] x), (0 : P ⊗[K] K₂)) : Mprod) ∈ target) (hι₂ k₂) ?_ ?_
      · intro b hb q _
        have hsm : ((-(k₁ ⊗ₜ[K] (b • q)), (0 : P ⊗[K] K₂)) : Mprod) =
            ι_R b • ((-(k₁ ⊗ₜ[K] q), (0 : P ⊗[K] K₂)) : Mprod) := by
          ext
          · change -(k₁ ⊗ₜ[K] (b • q)) = ι_R b • (-(k₁ ⊗ₜ[K] q))
            have hιR : ι_R b = op ((1 : Λ₁) ⊗ₜ[K] unop b) := by
              simp [ι_R, Algebra.TensorProduct.opAlgEquiv]
            rw [smul_neg, hιR, moduleTensorRight_smul_tmul, op_one, one_smul, op_unop]
          · simp
        rw [hsm]
        exact Submodule.smul_mem_smul
          (Ideal.mem_sup_right (Ideal.mem_map_of_mem ι_R hb)) Submodule.mem_top
      · intro q₁ q₂ hq₁ hq₂
        have hadd : ((-(k₁ ⊗ₜ[K] (q₁ + q₂)), (0 : P ⊗[K] K₂)) : Mprod) =
            (-(k₁ ⊗ₜ[K] q₁), 0) + (-(k₁ ⊗ₜ[K] q₂), 0) := by
          ext <;> simp [TensorProduct.tmul_add, add_comm]
        rw [hadd]
        exact Submodule.add_mem _ hq₁ hq₂
    have h2 : (((0 : K₁ ⊗[K] Q), ι₁ k₁ ⊗ₜ[K] k₂) : Mprod) ∈ target := by
      refine Submodule.smul_induction_on
        (p := fun x : P ↦ (((0 : K₁ ⊗[K] Q), x ⊗ₜ[K] k₂) : Mprod) ∈ target) (hι₁ k₁) ?_ ?_
      · intro a ha p _
        have hsm : (((0 : K₁ ⊗[K] Q), (a • p) ⊗ₜ[K] k₂) : Mprod) =
            ι_L a • (((0 : K₁ ⊗[K] Q), p ⊗ₜ[K] k₂) : Mprod) := by
          ext
          · simp
          · change (a • p) ⊗ₜ[K] k₂ = ι_L a • (p ⊗ₜ[K] k₂)
            have hιL : ι_L a = op (unop a ⊗ₜ[K] (1 : Λ₂)) := by
              simp [ι_L, Algebra.TensorProduct.opAlgEquiv]
            rw [hιL, moduleTensorRight_smul_tmul, op_one, one_smul, op_unop]
        rw [hsm]
        exact Submodule.smul_mem_smul
          (Ideal.mem_sup_left (Ideal.mem_map_of_mem ι_L ha)) Submodule.mem_top
      · intro p₁ p₂ hp₁ hp₂
        have hadd : (((0 : K₁ ⊗[K] Q), (p₁ + p₂) ⊗ₜ[K] k₂) : Mprod) =
            (0, p₁ ⊗ₜ[K] k₂) + (0, p₂ ⊗ₜ[K] k₂) := by
          ext <;> simp [TensorProduct.add_tmul]
        rw [hadd]
        exact Submodule.add_mem _ hp₁ hp₂
    have hsplit : ψ (k₁ ⊗ₜ[K] k₂) =
        (-(k₁ ⊗ₜ[K] ι₂ k₂), 0) + (0, ι₁ k₁ ⊗ₜ[K] k₂) := by
      ext <;> rfl
    rw [hsplit]
    exact Submodule.add_mem _ h1 h2

/-- Base case `pd M = 1, pd N = 1 ⟹ ¬ HasProjectiveDimensionLT (M ⊗[K] N) 2` over finite-dimensional
`K`-algebras using projective covers and nilpotency of the Jacobson radical. -/
private lemma not_hasProjectiveDimensionLT_two_of_one_one (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    (N : Type u) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (hM1 : ¬ HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ M) 1)
    (hN1 : ¬ HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ N) 1) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    ¬ HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) 2 := by
  have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr (isSemiprimaryRing_of_finite_field K Λ₁)
  have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₂).mpr (isSemiprimaryRing_of_finite_field K Λ₂)
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
      (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  intro _ hMN2
  let P₀ := projCoverMod Λ₁ᵐᵒᵖ M
  let π₀ : P₀ →ₗ[Λ₁ᵐᵒᵖ] M := projCoverMap Λ₁ᵐᵒᵖ M
  have hπ₀_cov : TauCeti.IsProjectiveCover π₀ := isProjectiveCover_projCoverMap Λ₁ᵐᵒᵖ M
  have _ : Module.Projective Λ₁ᵐᵒᵖ P₀ := hπ₀_cov.projective
  let P := KRightMod K Λ₁ P₀
  let π : P →ₗ[Λ₁ᵐᵒᵖ] M := π₀.comp (KRightMod.linearEquiv K Λ₁ P₀).toLinearMap
  have hπ_surj : Function.Surjective π :=
    hπ₀_cov.surjective.comp (KRightMod.linearEquiv K Λ₁ P₀).surjective
  let K₁ := KRightMod K Λ₁ (LinearMap.ker π₀)
  let ι₁ : K₁ →ₗ[Λ₁ᵐᵒᵖ] P :=
    (KRightMod.linearEquiv K Λ₁ P₀).symm.toLinearMap.comp
      ((LinearMap.ker π₀).subtype.comp (KRightMod.linearEquiv K Λ₁ (LinearMap.ker π₀)).toLinearMap)
  have hι₁_inj : Function.Injective ι₁ :=
    (KRightMod.linearEquiv K Λ₁ P₀).symm.injective.comp
      (Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₁ _).injective)
  have hK₁_nt : Nontrivial K₁ := by
    by_contra hsub
    have _ : Subsingleton K₁ := not_nontrivial_iff_subsingleton.mp hsub
    have hsub0 : Subsingleton (LinearMap.ker π₀) :=
      (KRightMod.linearEquiv K Λ₁ (LinearMap.ker π₀)).symm.injective.subsingleton
    have hπ₀_inj : Function.Injective π₀ :=
      LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton
    have ePM : P₀ ≃ₗ[Λ₁ᵐᵒᵖ] M := LinearEquiv.ofBijective π₀ ⟨hπ₀_inj, hπ₀_cov.surjective⟩
    have hMp : Module.Projective Λ₁ᵐᵒᵖ M := Module.Projective.of_equiv ePM
    exact hM1 ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₁ᵐᵒᵖ M)).mp
      ((IsProjective.iff_projective M).mp hMp))
  let Q₀ := projCoverMod Λ₂ᵐᵒᵖ N
  let ρ₀ : Q₀ →ₗ[Λ₂ᵐᵒᵖ] N := projCoverMap Λ₂ᵐᵒᵖ N
  have hρ₀_cov : TauCeti.IsProjectiveCover ρ₀ := isProjectiveCover_projCoverMap Λ₂ᵐᵒᵖ N
  have _ : Module.Projective Λ₂ᵐᵒᵖ Q₀ := hρ₀_cov.projective
  let Q := KRightMod K Λ₂ Q₀
  let ρ : Q →ₗ[Λ₂ᵐᵒᵖ] N := ρ₀.comp (KRightMod.linearEquiv K Λ₂ Q₀).toLinearMap
  have hρ_surj : Function.Surjective ρ :=
    hρ₀_cov.surjective.comp (KRightMod.linearEquiv K Λ₂ Q₀).surjective
  let K₂ := KRightMod K Λ₂ (LinearMap.ker ρ₀)
  let ι₂ : K₂ →ₗ[Λ₂ᵐᵒᵖ] Q :=
    (KRightMod.linearEquiv K Λ₂ Q₀).symm.toLinearMap.comp
      ((LinearMap.ker ρ₀).subtype.comp (KRightMod.linearEquiv K Λ₂ (LinearMap.ker ρ₀)).toLinearMap)
  have hι₂_inj : Function.Injective ι₂ :=
    (KRightMod.linearEquiv K Λ₂ Q₀).symm.injective.comp
      (Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₂ _).injective)
  have hK₂_nt : Nontrivial K₂ := by
    by_contra hsub
    have _ : Subsingleton K₂ := not_nontrivial_iff_subsingleton.mp hsub
    have hsub0 : Subsingleton (LinearMap.ker ρ₀) :=
      (KRightMod.linearEquiv K Λ₂ (LinearMap.ker ρ₀)).symm.injective.subsingleton
    have hρ₀_inj : Function.Injective ρ₀ :=
      LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton
    have eQN : Q₀ ≃ₗ[Λ₂ᵐᵒᵖ] N := LinearEquiv.ofBijective ρ₀ ⟨hρ₀_inj, hρ₀_cov.surjective⟩
    have hNp : Module.Projective Λ₂ᵐᵒᵖ N := Module.Projective.of_equiv eQN
    exact hN1 ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₂ᵐᵒᵖ N)).mp
      ((IsProjective.iff_projective N).mp hNp))
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ P Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ K₁ Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ P K₂
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ K₁ K₂
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ M K₂
  let πρ : (P ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) := tensorRightMap K Λ₁ Λ₂ π ρ
  have hπρ_surj : Function.Surjective πρ := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
    | tmul m n =>
      obtain ⟨p₀, rfl⟩ := hπ_surj m
      obtain ⟨q₀, rfl⟩ := hρ_surj n
      exact ⟨p₀ ⊗ₜ[K] q₀, TensorProduct.map_tmul _ _ p₀ q₀⟩
  have _ : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] Q) :=
    moduleProjective_tensorRight K Λ₁ Λ₂ P Q
  have hker_proj : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (LinearMap.ker πρ) :=
    (IsProjective.iff_projective (LinearMap.ker πρ)).mpr
      ((projective_iff_hasProjectiveDimensionLE_zero
        (X := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (LinearMap.ker πρ))).mpr
        ((πρ.hasProjectiveDimensionLE_succ_iff_ker hπρ_surj 0).mp hMN2))
  have hex_M : Function.Exact (ι₁.restrictScalars K) (π.restrictScalars K) := by
    intro x
    refine ⟨fun hx ↦ ⟨KRightMod.ofOrig ⟨x.toOrig, LinearMap.mem_ker.mpr hx⟩, rfl⟩, ?_⟩
    rintro ⟨k₁, rfl⟩
    exact LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₁ _) k₁).2
  have hex_N : Function.Exact (ι₂.restrictScalars K) (ρ.restrictScalars K) := by
    intro x
    refine ⟨fun hx ↦ ⟨KRightMod.ofOrig ⟨x.toOrig, LinearMap.mem_ker.mpr hx⟩, rfl⟩, ?_⟩
    rintro ⟨k₂, rfl⟩
    exact LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₂ _) k₂).2
  let f₁ : (K₁ ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] Q) := tensorRightMap K Λ₁ Λ₂ ι₁ LinearMap.id
  let f₂ : (P ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] Q) := tensorRightMap K Λ₁ Λ₂ LinearMap.id ι₂
  let g₁Q : (P ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] Q) := tensorRightMap K Λ₁ Λ₂ π LinearMap.id
  let g₂ : (M ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) := tensorRightMap K Λ₁ Λ₂ LinearMap.id ρ
  let g₁K₂ : (P ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] K₂) := tensorRightMap K Λ₁ Λ₂ π LinearMap.id
  let f₂M : (M ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] Q) := tensorRightMap K Λ₁ Λ₂ LinearMap.id ι₂
  let f₁₂ : (K₁ ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (K₁ ⊗[K] Q) := tensorRightMap K Λ₁ Λ₂ LinearMap.id ι₂
  let f₂₁ : (K₁ ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] K₂) := tensorRightMap K Λ₁ Λ₂ ι₁ LinearMap.id
  have hex1 : Function.Exact f₁ g₁Q := Module.Flat.rTensor_exact Q hex_M
  have hex2 : Function.Exact f₂M g₂ := Module.Flat.lTensor_exact M hex_N
  have hf1_inj : Function.Injective f₁ := injective_tensorRightMap_left K Λ₁ Λ₂ Q hι₁_inj
  have hcomp_πρ : g₂.comp g₁Q = πρ := by
    ext x
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul p q => rfl
  have hcomm_sq : ∀ b : P ⊗[K] K₂, g₁Q (f₂ b) = f₂M (g₁K₂ b) := by
    intro b
    induction b using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul p k₂ => rfl
  let Φ : ((K₁ ⊗[K] Q) × (P ⊗[K] K₂)) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] LinearMap.ker πρ :=
    (f₁.coprod f₂).codRestrict (LinearMap.ker πρ) fun ⟨a, b⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_add, ← hcomp_πρ, LinearMap.comp_apply,
        LinearMap.comp_apply]
      have ha : g₁Q (f₁ a) = 0 := hex1.apply_apply_eq_zero a
      have hb : g₂ (g₁Q (f₂ b)) = 0 := by
        rw [hcomm_sq b]
        exact hex2.apply_apply_eq_zero (g₁K₂ b)
      rw [ha, map_zero, zero_add, hb]
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    have hz' : g₂ (g₁Q z) = 0 := by
      have h0 : πρ z = 0 := LinearMap.mem_ker.mp hz
      rwa [← hcomp_πρ] at h0
    obtain ⟨w, hw⟩ := (hex2 (g₁Q z)).mp hz'
    have hg₁K₂_surj : Function.Surjective g₁K₂ := by
      intro y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ =>
        obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
      | tmul m k₂ =>
        obtain ⟨p₀, rfl⟩ := hπ_surj m
        exact ⟨p₀ ⊗ₜ[K] k₂, TensorProduct.map_tmul _ _ p₀ k₂⟩
    obtain ⟨b, hb⟩ := hg₁K₂_surj w
    have hdiff : g₁Q (z - f₂ b) = 0 := by
      rw [map_sub, hcomm_sq b, hb, hw, sub_self]
    obtain ⟨a, ha⟩ := (hex1 (z - f₂ b)).mp hdiff
    refine ⟨(a, b), Subtype.ext ?_⟩
    change f₁ a + f₂ b = z
    rw [ha, sub_add_cancel]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Φ LinearMap.id hΦ_surj
  let ψ : (K₁ ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] ((K₁ ⊗[K] Q) × (P ⊗[K] K₂)) :=
    (LinearMap.inl _ _ _).comp (-f₁₂) + (LinearMap.inr _ _ _).comp f₂₁
  have hpsi1 : ∀ u : K₁ ⊗[K] K₂, (ψ u).1 = -f₁₂ u := fun _ ↦ by simp [ψ]
  have hpsi2 : ∀ u : K₁ ⊗[K] K₂, (ψ u).2 = f₂₁ u := fun _ ↦ by simp [ψ]
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hfst : -f₁₂ u = 0 := by
      rw [← hpsi1 u, hu]; rfl
    have hinj2 : Function.Injective f₁₂ := injective_tensorRightMap_right K Λ₁ Λ₂ K₁ hι₂_inj
    rw [Submodule.mem_bot]
    exact hinj2 ((neg_eq_zero.mp hfst).trans (map_zero _).symm)
  have hΦψ : Φ.comp ψ = 0 := by
    ext u : 1
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    refine Subtype.ext ?_
    change f₁ (ψ u).1 + f₂ (ψ u).2 = 0
    rw [hpsi1 u, hpsi2 u]
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, neg_add]
      calc f₁ (-f₁₂ u₁) + f₁ (-f₁₂ u₂) + (f₂ (f₂₁ u₁) + f₂ (f₂₁ u₂))
          = (f₁ (-f₁₂ u₁) + f₂ (f₂₁ u₁)) + (f₁ (-f₁₂ u₂) + f₂ (f₂₁ u₂)) := by abel
        _ = 0 + 0 := by rw [ih₁, ih₂]
        _ = 0 := add_zero 0
    | tmul k₁ k₂ =>
      change -(ι₁ k₁ ⊗ₜ[K] ι₂ k₂) + (ι₁ k₁ ⊗ₜ[K] ι₂ k₂) = 0
      exact neg_add_cancel (ι₁ k₁ ⊗ₜ[K] ι₂ k₂)
  have hψ_kerΦ : ∀ y ∈ LinearMap.ker Φ, ∃ u : K₁ ⊗[K] K₂, ψ u = y := by
    intro y hy
    have hy' : f₁ y.1 + f₂ y.2 = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp hy)
    have hg₁ : g₁K₂ y.2 = 0 := by
      have h0 : g₁Q (f₁ y.1 + f₂ y.2) = 0 := by rw [hy', map_zero]
      rw [map_add, hex1.apply_apply_eq_zero, zero_add, hcomm_sq y.2] at h0
      have hf₂M_inj : Function.Injective f₂M := injective_tensorRightMap_right K Λ₁ Λ₂ M hι₂_inj
      exact hf₂M_inj (h0.trans (map_zero _).symm)
    have hex_PK₂ : Function.Exact f₂₁ g₁K₂ := Module.Flat.rTensor_exact K₂ hex_M
    obtain ⟨u, hu⟩ := (hex_PK₂ y.2).mp hg₁
    refine ⟨u, Prod.ext ?_ ((hpsi2 u).trans hu)⟩
    rw [hpsi1 u]
    apply hf1_inj
    have h0 : f₁ (-f₁₂ u) + f₂ (f₂₁ u) = 0 := by
      have h0' : (Φ (ψ u)).1 = 0 := congr_arg Subtype.val (LinearMap.congr_fun hΦψ u)
      change f₁ (ψ u).1 + f₂ (ψ u).2 = 0 at h0'
      rwa [hpsi1 u, hpsi2 u] at h0'
    rw [hu] at h0
    exact eq_of_sub_eq_zero (by
      calc f₁ (-f₁₂ u) - f₁ y.1
          = (f₁ (-f₁₂ u) + f₂ y.2) - (f₁ y.1 + f₂ y.2) := by abel
        _ = 0 - 0 := by rw [h0, hy']
        _ = 0 := sub_zero 0)
  let eKerΦ : (K₁ ⊗[K] K₂) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] LinearMap.ker Φ :=
    LinearEquiv.ofBijective
      (ψ.codRestrict (LinearMap.ker Φ) fun u ↦
        LinearMap.mem_ker.mpr (LinearMap.congr_fun hΦψ u))
      ⟨fun u₁ u₂ h ↦ hψ_inj (congr_arg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨u, rfl⟩ := hψ_kerΦ y hy
        exact ⟨u, rfl⟩⟩
  let r_ker : ((K₁ ⊗[K] Q) × (P ⊗[K] K₂)) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] LinearMap.ker Φ :=
    (LinearMap.id - σ.comp Φ).codRestrict (LinearMap.ker Φ) fun y ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub]
      have hcomp : Φ (σ (Φ y)) = Φ y := LinearMap.congr_fun hσ (Φ y)
      rw [hcomp, sub_self]
  let r_ψ : ((K₁ ⊗[K] Q) × (P ⊗[K] K₂)) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (K₁ ⊗[K] K₂) :=
    eKerΦ.symm.toLinearMap.comp r_ker
  have hrψ_comp : r_ψ.comp ψ = LinearMap.id := by
    ext u
    have h0 : Φ (ψ u) = 0 := LinearMap.congr_fun hΦψ u
    have heq : r_ker (ψ u) = eKerΦ u := Subtype.ext (by
      change ψ u - σ (Φ (ψ u)) = ψ u
      rw [h0, map_zero, sub_zero])
    change eKerΦ.symm (r_ker (ψ u)) = u
    rw [heq, eKerΦ.symm_apply_apply]
  obtain ⟨N, hI_nil⟩ := tensorRight_jacobson_sup_nilpotent K Λ₁ Λ₂
  have hι₁_jac : ∀ k₁ : K₁, ι₁ k₁ ∈ Ring.jacobson Λ₁ᵐᵒᵖ • (⊤ : Submodule Λ₁ᵐᵒᵖ P) := by
    intro k₁
    have hk := module_jacobson_le_ring_jacobson_smul_top P₀
      (hπ₀_cov.ker_le_jacobson ((KRightMod.linearEquiv K Λ₁ (LinearMap.ker π₀)) k₁).2)
    refine Submodule.smul_induction_on
      (p := fun x : P₀ ↦ (KRightMod.linearEquiv K Λ₁ P₀).symm x ∈
        Ring.jacobson Λ₁ᵐᵒᵖ • (⊤ : Submodule Λ₁ᵐᵒᵖ P)) hk
      (fun a ha p _ ↦ Submodule.smul_mem_smul ha Submodule.mem_top)
      (fun x y hx hy ↦ Submodule.add_mem _ hx hy)
  have hι₂_jac : ∀ k₂ : K₂, ι₂ k₂ ∈ Ring.jacobson Λ₂ᵐᵒᵖ • (⊤ : Submodule Λ₂ᵐᵒᵖ Q) := by
    intro k₂
    have hk := module_jacobson_le_ring_jacobson_smul_top Q₀
      (hρ₀_cov.ker_le_jacobson ((KRightMod.linearEquiv K Λ₂ (LinearMap.ker ρ₀)) k₂).2)
    refine Submodule.smul_induction_on
      (p := fun x : Q₀ ↦ (KRightMod.linearEquiv K Λ₂ Q₀).symm x ∈
        Ring.jacobson Λ₂ᵐᵒᵖ • (⊤ : Submodule Λ₂ᵐᵒᵖ Q)) hk
      (fun a ha q _ ↦ Submodule.smul_mem_smul ha Submodule.mem_top)
      (fun x y hx hy ↦ Submodule.add_mem _ hx hy)
  have hψI := tmul_mem_tensor_jacobson_prod K Λ₁ Λ₂ K₁ P K₂ Q ι₁ ι₂ hι₁_jac hι₂_jac
  have hsub_K12 : Subsingleton (K₁ ⊗[K] K₂) :=
    subsingleton_of_isDirectSummand_le_nilpotent_smul hI_nil ψ r_ψ hrψ_comp hψI
  have hnt_K12 : Nontrivial (K₁ ⊗[K] K₂) := nontrivial_tensorProduct_of_field K K₁ K₂
  exact false_of_nontrivial_of_subsingleton (K₁ ⊗[K] K₂)

/-- Transport `HasProjectiveDimensionLT` across the swap `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ≃+* (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ`
and `M ⊗[K] N ≃ N ⊗[K] M`. -/
private lemma hasProjectiveDimensionLT_tensorRight_swap (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    (N : Type u) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (k : ℕ) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (N ⊗[K] M) := moduleTensorRight K Λ₂ Λ₁ N M
    HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) k →
    HasProjectiveDimensionLT (ModuleCat.of (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (N ⊗[K] M)) k := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (N ⊗[K] M) := moduleTensorRight K Λ₂ Λ₁ N M
  intro _ _ hMN
  let eAlg : (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ ≃+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    { toFun := fun r ↦ op (Algebra.TensorProduct.comm K Λ₂ Λ₁ (unop r))
      invFun := fun r ↦ op ((Algebra.TensorProduct.comm K Λ₂ Λ₁).symm (unop r))
      left_inv := fun r ↦ by simp
      right_inv := fun r ↦ by simp
      map_mul' := fun r s ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective s
        simp [MulOpposite.op_mul, map_mul]
      map_add' := fun r s ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        obtain ⟨b, rfl⟩ := MulOpposite.op_surjective s
        simp [MulOpposite.op_add, map_add] }
  let eMod : (N ⊗[K] M) ≃+ (M ⊗[K] N) := (TensorProduct.comm K N M).toAddEquiv
  have hsmul : ∀ (r : (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ) (x : N ⊗[K] M),
      eMod (r • x) = eAlg r • eMod x := by
    intro r x
    obtain ⟨t, rfl⟩ := MulOpposite.op_surjective r
    induction t using TensorProduct.inductionOn with
    | tmul b a =>
      induction x using TensorProduct.inductionOn with
      | tmul n m =>
        change (op a • m) ⊗ₜ[K] (op b • n) =
          (op (a ⊗ₜ[K] b) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • (m ⊗ₜ[K] n)
        rw [moduleTensorRight_smul_tmul]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [MulOpposite.op_add, add_smul, map_add, ih₁, ih₂, map_add, add_smul]
  have hres : ∀ (m : ℕ) (X : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X],
      HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X) m →
      @HasProjectiveDimensionLT (ModuleCat.{u} (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ) _ _
        (@ModuleCat.of (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ _ X _ (Module.compHom X eAlg.toRingHom)) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · intro X _ _ hX
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ X := Module.compHom X eAlg.toRingHom
        have hsub : Subsingleton X :=
          (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X)).mp
            ((hasProjectiveDimensionLT_zero_iff_isZero _).mp hX)
        exact (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
          ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ X)).mpr hsub)
      · intro X _ _ hX
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ X := Module.compHom X eAlg.toRingHom
        have hXp : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X :=
          (IsProjective.iff_projective X).mpr
            ((projective_iff_hasProjectiveDimensionLT_one
              (X := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X)).mpr hX)
        obtain ⟨s, hs⟩ := Module.projective_def.mp hXp
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
          Module.compHom (X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) eAlg.toRingHom
        let eFree : (X →₀ (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ) ≃ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] (X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
          { toFun := Finsupp.mapRange eAlg (map_zero eAlg)
            invFun := Finsupp.mapRange eAlg.symm (map_zero eAlg.symm)
            left_inv := fun f ↦ by ext x; simp
            right_inv := fun f ↦ by ext x; simp
            map_add' := fun f g ↦ by ext x; exact map_add eAlg (f x) (g x)
            map_smul' := fun r f ↦ by
              rw [RingHom.id_apply]; ext x
              change eAlg (r * f x) = eAlg r * eAlg (f x)
              rw [map_mul] }
        have _ : Module.Projective (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
          Module.Projective.of_equiv eFree
        let s₂ : X →ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] (X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
          { toFun := s, map_add' := s.map_add,
            map_smul' := fun c x ↦ by
              rw [RingHom.id_apply]
              change s (eAlg c • x) = c • s x
              rw [s.map_smul]; ext q; exact (Finsupp.smul_apply (eAlg c) (s x) q).symm }
        let r₂ : (X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) →ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] X :=
          { toFun := Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id
            map_add' := map_add _
            map_smul' := fun c f ↦ by
              rw [RingHom.id_apply]
              change Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id (c • f) =
                eAlg c • Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id f
              induction f using Finsupp.induction_linear with
              | zero => simp
              | add f₁ f₂ ih₁ ih₂ => simp [smul_add, map_add, ih₁, ih₂]
              | single p a =>
                have hsmul : (c • Finsupp.single p a : X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) =
                    Finsupp.single p (eAlg c * a) := by
                  classical
                  ext q
                  change (eAlg c • Finsupp.single p a) q = (Finsupp.single p (eAlg c * a)) q
                  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply,
                    mul_ite, mul_zero]
                rw [hsmul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
                  id_eq]
                change (eAlg c * a) • p = eAlg c • (a • p)
                rw [mul_smul] }
        have hXp2 : Module.Projective (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ X :=
          Module.Projective.of_split s₂ r₂ (LinearMap.ext fun x ↦ hs x)
        exact (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ X)).mp
          ((IsProjective.iff_projective X).mp hXp2)
      · intro X _ _ hX
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ X := Module.compHom X eAlg.toRingHom
        let P := X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        let π : P →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] X := Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id
        have hπ_surj : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by
          change Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id (Finsupp.single x 1) = x
          rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ P := Module.compHom P eAlg.toRingHom
        let eFree : (X →₀ (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ) ≃ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] P :=
          { toFun := Finsupp.mapRange eAlg (map_zero eAlg)
            invFun := Finsupp.mapRange eAlg.symm (map_zero eAlg.symm)
            left_inv := fun f ↦ by ext x; simp
            right_inv := fun f ↦ by ext x; simp
            map_add' := fun f g ↦ by
              ext x
              change eAlg (f x + g x) = eAlg (f x) + eAlg (g x)
              exact map_add eAlg (f x) (g x)
            map_smul' := fun r f ↦ by
              rw [RingHom.id_apply]; ext x
              change eAlg (r * f x) = eAlg r * eAlg (f x)
              rw [map_mul] }
        have _ : Module.Projective (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ P := Module.Projective.of_equiv eFree
        let π₂ : P →ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] X :=
          { toFun := π, map_add' := π.map_add,
            map_smul' := fun r p ↦ by rw [RingHom.id_apply]; exact π.map_smul (eAlg r) p }
        have hker : HasProjectiveDimensionLT
            (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (LinearMap.ker π)) (m + 1) :=
          (π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mp hX
        have _ := ih (m + 1) (by omega) (LinearMap.ker π) hker
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (LinearMap.ker π) :=
          Module.compHom (LinearMap.ker π) eAlg.toRingHom
        have eKer : LinearMap.ker π₂ ≃ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] LinearMap.ker π :=
          { toFun := fun z ↦ ⟨z.1, z.2⟩
            invFun := fun z ↦ ⟨z.1, z.2⟩
            left_inv _ := rfl
            right_inv _ := rfl
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        have ih_ker2 : HasProjectiveDimensionLT
            (ModuleCat.of (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (LinearMap.ker π₂)) (m + 1) :=
          hasProjectiveDimensionLT_of_iso eKer.symm.toModuleIso (m + 1)
        exact (π₂.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mpr ih_ker2
  let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (M ⊗[K] N) := Module.compHom (M ⊗[K] N) eAlg.toRingHom
  let eLin : (N ⊗[K] M) ≃ₗ[(Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ] (M ⊗[K] N) :=
    { toFun := eMod, invFun := eMod.symm, left_inv := eMod.left_inv,
      right_inv := eMod.right_inv, map_add' := eMod.map_add,
      map_smul' := fun r x ↦ by rw [RingHom.id_apply]; exact hsmul r x }
  have _ := hres k (M ⊗[K] N) hMN
  exact hasProjectiveDimensionLT_of_iso eLin.symm.toModuleIso k

private lemma not_hasProjectiveDimensionLT_tensorRight_add (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂] :
    ∀ (s p q : ℕ), p + q = s →
      ∀ (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
        [Nontrivial M]
        (N : Type u) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
        [Nontrivial N],
        HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ M) (p + 1) →
        ¬ HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ M) p →
        HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ N) (q + 1) →
        ¬ HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ N) q →
        let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
        ¬ HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) (p + q) := by
  intro s
  induction s with
  | zero =>
    intro p q hpq M _ _ _ _ _ N _ _ _ _ _ _ _ _ _
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    have _ : Nontrivial (M ⊗[K] N) := nontrivial_tensorProduct_of_field K M N
    intro _ h0
    have hsub : Subsingleton (M ⊗[K] N) :=
      (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N))).mp
        ((hasProjectiveDimensionLT_zero_iff_isZero _).mp h0)
    exact false_of_nontrivial_of_subsingleton (M ⊗[K] N)
  | succ s ih =>
    intro p q hpq M _ _ _ _ _ N _ _ _ _ _ hM_le hM_lt hN_le hN_lt
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    rcases q with _ | q'
    · rw [Nat.add_zero]
      intro _ hMN
      have _ := hasProjectiveDimensionLT_restrictLeft K Λ₁ Λ₂ p (M ⊗[K] N) hMN
      obtain ⟨sL, rL, hsrL⟩ := isDirectSummand_left_tensorRight K Λ₁ Λ₂ M N
      let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
        (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
      let _ : Module Λ₁ᵐᵒᵖ (M ⊗[K] N) := Module.compHom (M ⊗[K] N) ι₁
      have hret : Retract (ModuleCat.of Λ₁ᵐᵒᵖ M) (ModuleCat.of Λ₁ᵐᵒᵖ (M ⊗[K] N)) :=
        ⟨ModuleCat.ofHom sL, ModuleCat.ofHom rL, by ext x; exact LinearMap.congr_fun hsrL x⟩
      exact hM_lt (hret.hasProjectiveDimensionLT p)
    · rcases p with _ | p'
      · rw [Nat.zero_add]
        intro _ hMN
        have hMN_swap := hasProjectiveDimensionLT_tensorRight_swap K Λ₁ Λ₂ M N (q' + 1) hMN
        let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (N ⊗[K] M) := moduleTensorRight K Λ₂ Λ₁ N M
        have _ := hasProjectiveDimensionLT_restrictLeft K Λ₂ Λ₁ (q' + 1) (N ⊗[K] M) hMN_swap
        obtain ⟨sR, rR, hsrR⟩ := isDirectSummand_left_tensorRight K Λ₂ Λ₁ N M
        let ι₂ : Λ₂ᵐᵒᵖ →+* (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ :=
          (Algebra.TensorProduct.opAlgEquiv K K Λ₂ Λ₁).toRingHom.comp
            (Algebra.TensorProduct.includeLeftRingHom : Λ₂ᵐᵒᵖ →+* Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ)
        let _ : Module Λ₂ᵐᵒᵖ (N ⊗[K] M) := Module.compHom (N ⊗[K] M) ι₂
        have hret : Retract (ModuleCat.of Λ₂ᵐᵒᵖ N) (ModuleCat.of Λ₂ᵐᵒᵖ (N ⊗[K] M)) :=
          ⟨ModuleCat.ofHom sR, ModuleCat.ofHom rR, by ext x; exact LinearMap.congr_fun hsrR x⟩
        exact hN_lt (hret.hasProjectiveDimensionLT (q' + 1))
      · rcases p' with _ | p''
        · rcases q' with _ | q''
          · exact not_hasProjectiveDimensionLT_two_of_one_one K Λ₁ Λ₂ M N hM_lt hN_lt
          · let Q := KRightMod K Λ₂ (N →₀ Λ₂ᵐᵒᵖ)
            let ρ : Q →ₗ[Λ₂ᵐᵒᵖ] N :=
              (Finsupp.linearCombination Λ₂ᵐᵒᵖ id).comp (KRightMod.linearEquiv K Λ₂ _).toLinearMap
            have hρ_surj : Function.Surjective ρ := fun n ↦
              ⟨KRightMod.ofOrig (Finsupp.single n 1), by
                change Finsupp.linearCombination Λ₂ᵐᵒᵖ id (Finsupp.single n 1) = n
                simp⟩
            let K₂ := KRightMod K Λ₂ (LinearMap.ker ρ)
            let ι₂ : K₂ →ₗ[Λ₂ᵐᵒᵖ] Q :=
              (LinearMap.ker ρ).subtype.comp (KRightMod.linearEquiv K Λ₂ _).toLinearMap
            have hι₂_inj : Function.Injective ι₂ :=
              Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₂ _).injective
            have hex_N : Function.Exact (ι₂.restrictScalars K) (ρ.restrictScalars K) := by
              intro x
              exact ⟨fun hx ↦ ⟨KRightMod.ofOrig ⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩,
                by rintro ⟨z, rfl⟩; exact LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₂ _) z).2⟩
            have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ (LinearMap.ker ρ)) (q'' + 2) :=
              (ρ.hasProjectiveDimensionLE_succ_iff_ker hρ_surj (q'' + 1)).mp hN_le
            have hK₂_le : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ K₂) (q'' + 2) :=
              hasProjectiveDimensionLT_of_iso
                (KRightMod.linearEquiv K Λ₂ _).symm.toModuleIso (q'' + 2)
            have hK₂_lt : ¬ HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ K₂) (q'' + 1) := by
              intro _
              have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ (LinearMap.ker ρ)) (q'' + 1) :=
                hasProjectiveDimensionLT_of_iso (KRightMod.linearEquiv K Λ₂ _).toModuleIso (q'' + 1)
              exact hN_lt ((ρ.hasProjectiveDimensionLE_succ_iff_ker hρ_surj q'').mpr inferInstance)
            have hK₂_nt : Nontrivial K₂ := by
              by_contra hsub
              rw [not_nontrivial_iff_subsingleton] at hsub
              have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ K₂) 0 :=
                (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
                  ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of Λ₂ᵐᵒᵖ K₂)).mpr hsub)
              exact hK₂_lt (hasProjectiveDimensionLT_of_ge _ 0 (q'' + 1) (Nat.zero_le _))
            let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] K₂) := moduleTensorRight K Λ₁ Λ₂ M K₂
            let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
            let ι₂M : (M ⊗[K] K₂) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] Q) :=
              tensorRightMap K Λ₁ Λ₂ LinearMap.id ι₂
            let ρM : (M ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) :=
              tensorRightMap K Λ₁ Λ₂ LinearMap.id ρ
            have hρM_surj : Function.Surjective ρM := by
              intro y
              induction y using TensorProduct.inductionOn with
              | add y₁ y₂ ih₁ ih₂ =>
                obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
              | tmul m n =>
                obtain ⟨q₀, rfl⟩ := hρ_surj n
                exact ⟨m ⊗ₜ[K] q₀, TensorProduct.map_tmul _ _ m q₀⟩
            have hex_MN : Function.Exact ι₂M ρM := Module.Flat.lTensor_exact M hex_N
            have hι₂M_inj : Function.Injective ι₂M :=
              injective_tensorRightMap_right K Λ₁ Λ₂ M hι₂_inj
            let T : ShortComplex (ModuleCat.{u} (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
              ModuleCat.shortComplexOfCompEqZero ι₂M ρM
                (by ext x; exact hex_MN.apply_apply_eq_zero x)
            have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T hex_MN hι₂M_inj hρM_surj
            have _ : HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q)) 2 :=
              hasProjectiveDimensionLT_tensorRight_add K Λ₁ Λ₂ 1 1 0 rfl M Q hM_le
                ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₂ᵐᵒᵖ Q)).mp
                  ((IsProjective.iff_projective Q).mp inferInstance))
            have hX₂ : HasProjectiveDimensionLT T.X₂ (1 + (q'' + 1)) :=
              hasProjectiveDimensionLT_of_ge (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q)) 2
                (1 + (q'' + 1)) (by omega)
            have ihK₂ := ih 1 (q'' + 1) (by omega) M K₂ hM_le hM_lt hK₂_le hK₂_lt
            intro _ hMN_lt
            have hX₃ : HasProjectiveDimensionLT T.X₃ (1 + (q'' + 1) + 1) := by
              simpa [Nat.add_assoc] using hMN_lt
            exact ihK₂ (hT.hasProjectiveDimensionLT_X₁ (1 + (q'' + 1)) hX₂ hX₃)
        · let P := KRightMod K Λ₁ (M →₀ Λ₁ᵐᵒᵖ)
          let π : P →ₗ[Λ₁ᵐᵒᵖ] M :=
            (Finsupp.linearCombination Λ₁ᵐᵒᵖ id).comp (KRightMod.linearEquiv K Λ₁ _).toLinearMap
          have hπ_surj : Function.Surjective π := fun m ↦
            ⟨KRightMod.ofOrig (Finsupp.single m 1), by
              change Finsupp.linearCombination Λ₁ᵐᵒᵖ id (Finsupp.single m 1) = m
              simp⟩
          let K₁ := KRightMod K Λ₁ (LinearMap.ker π)
          let ι₁ : K₁ →ₗ[Λ₁ᵐᵒᵖ] P :=
            (LinearMap.ker π).subtype.comp (KRightMod.linearEquiv K Λ₁ _).toLinearMap
          have hι₁_inj : Function.Injective ι₁ :=
            Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₁ _).injective
          have hex_M : Function.Exact (ι₁.restrictScalars K) (π.restrictScalars K) := by
            intro x
            exact ⟨fun hx ↦ ⟨KRightMod.ofOrig ⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩,
              by rintro ⟨z, rfl⟩; exact LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₁ _) z).2⟩
          have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ (LinearMap.ker π)) (p'' + 2) :=
            (π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj (p'' + 1)).mp hM_le
          have hK₁_le : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ K₁) (p'' + 2) :=
            hasProjectiveDimensionLT_of_iso
              (KRightMod.linearEquiv K Λ₁ _).symm.toModuleIso (p'' + 2)
          have hK₁_lt : ¬ HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ K₁) (p'' + 1) := by
            intro _
            have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ (LinearMap.ker π)) (p'' + 1) :=
              hasProjectiveDimensionLT_of_iso (KRightMod.linearEquiv K Λ₁ _).toModuleIso (p'' + 1)
            exact hM_lt ((π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj p'').mpr inferInstance)
          have hK₁_nt : Nontrivial K₁ := by
            by_contra hsub
            rw [not_nontrivial_iff_subsingleton] at hsub
            have _ : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ K₁) 0 :=
              (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
                ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of Λ₁ᵐᵒᵖ K₁)).mpr hsub)
            exact hK₁_lt (hasProjectiveDimensionLT_of_ge _ 0 (p'' + 1) (Nat.zero_le _))
          let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (K₁ ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ K₁ N
          let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ P N
          let ι₁N : (K₁ ⊗[K] N) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] N) :=
            tensorRightMap K Λ₁ Λ₂ ι₁ LinearMap.id
          let πN : (P ⊗[K] N) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] N) :=
            tensorRightMap K Λ₁ Λ₂ π LinearMap.id
          have hπN_surj : Function.Surjective πN := by
            intro y
            induction y using TensorProduct.inductionOn with
            | add y₁ y₂ ih₁ ih₂ =>
              obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂; exact ⟨z₁ + z₂, map_add _ _ _⟩
            | tmul m n =>
              obtain ⟨p₀, rfl⟩ := hπ_surj m
              exact ⟨p₀ ⊗ₜ[K] n, TensorProduct.map_tmul _ _ p₀ n⟩
          have hex_MN : Function.Exact ι₁N πN := Module.Flat.rTensor_exact N hex_M
          have hι₁N_inj : Function.Injective ι₁N :=
            injective_tensorRightMap_left K Λ₁ Λ₂ N hι₁_inj
          let T : ShortComplex (ModuleCat.{u} (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
            ModuleCat.shortComplexOfCompEqZero ι₁N πN (by ext x; exact hex_MN.apply_apply_eq_zero x)
          have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T hex_MN hι₁N_inj hπN_surj
          have _ : HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] N)) (q' + 2) := by
            simpa using hasProjectiveDimensionLT_tensorRight_add K Λ₁ Λ₂ (q' + 1) 0 (q' + 1)
              (by omega) P N
              ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₁ᵐᵒᵖ P)).mp
                ((IsProjective.iff_projective P).mp inferInstance)) hN_le
          have hX₂ : HasProjectiveDimensionLT T.X₂ (p'' + 1 + (q' + 1)) :=
            hasProjectiveDimensionLT_of_ge (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] N)) (q' + 2)
              (p'' + 1 + (q' + 1)) (by omega)
          have ihK₁ := ih (p'' + 1) (q' + 1) (by omega) K₁ N hK₁_le hK₁_lt hN_le hN_lt
          intro _ hMN_lt
          have hX₃ : HasProjectiveDimensionLT T.X₃ (p'' + 1 + (q' + 1) + 1) := by
            have heq : p'' + 1 + 1 + (q' + 1) = p'' + 1 + (q' + 1) + 1 := by omega
            rwa [← heq]
          exact ihK₁ (hT.hasProjectiveDimensionLT_X₁ (p'' + 1 + (q' + 1)) hX₂ hX₃)

private lemma projectiveDimension_ne_bot_of_nontrivial {R : Type u} [Ring R]
    (M : Type u) [AddCommGroup M] [Module R M] [Nontrivial M] :
    CategoryTheory.projectiveDimension (ModuleCat.of R M) ≠ ⊥ := by
  intro hbot
  have _ : Subsingleton M :=
    (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of R M)).mp
      ((projectiveDimension_eq_bot_iff _).mp hbot)
  exact false_of_nontrivial_of_subsingleton M

private lemma exists_nat_of_projectiveDimension_ne_bot_ne_top {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) (hbot : CategoryTheory.projectiveDimension X ≠ ⊥)
    (htop : CategoryTheory.projectiveDimension X ≠ ⊤) :
    ∃ d : ℕ, CategoryTheory.projectiveDimension X = (d : WithBot ℕ∞) := by
  cases h : CategoryTheory.projectiveDimension X with
  | bot => exact absurd h hbot
  | coe x =>
    cases x with
    | top => exact absurd h htop
    | coe d => exact ⟨d, rfl⟩

private lemma not_hasProjectiveDimensionLT_of_projectiveDimension_eq {R : Type u} [Ring R]
    (X : ModuleCat.{u} R) (p : ℕ) (hbot : CategoryTheory.projectiveDimension X ≠ ⊥)
    (hp : CategoryTheory.projectiveDimension X = (p : WithBot ℕ∞)) :
    ¬ HasProjectiveDimensionLT X p := by
  rcases p with _ | p'
  · intro h0
    exact hbot ((projectiveDimension_eq_bot_iff _).mpr
      ((hasProjectiveDimensionLT_zero_iff_isZero _).mp h0))
  · intro hle
    have hle' : CategoryTheory.projectiveDimension X ≤ (p' : WithBot ℕ∞) :=
      (projectiveDimension_le_iff _ _).mpr hle
    rw [hp] at hle'
    exact Nat.not_succ_le_self p' (WithBot.coe_le_coe.mp (by exact_mod_cast hle'))

/-- Additivity of projective dimension on tensor products of nontrivial modules over
finite-dimensional `K`-algebras: `pd_{(Λ₁ ⊗ Λ₂)ᵒᵖ}(M ⊗ N) = pd_{Λ₁ᵒᵖ} M + pd_{Λ₂ᵒᵖ} N`. -/
theorem projectiveDimension_tensorRight_eq_add (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    [Nontrivial M]
    (N : Type u) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    [Nontrivial N] :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    CategoryTheory.projectiveDimension (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) =
      CategoryTheory.projectiveDimension (ModuleCat.of Λ₁ᵐᵒᵖ M) +
        CategoryTheory.projectiveDimension (ModuleCat.of Λ₂ᵐᵒᵖ N) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  have _ : Nontrivial (M ⊗[K] N) := nontrivial_tensorProduct_of_field K M N
  have hM_ne_bot := projectiveDimension_ne_bot_of_nontrivial M (R := Λ₁ᵐᵒᵖ)
  have hN_ne_bot := projectiveDimension_ne_bot_of_nontrivial N (R := Λ₂ᵐᵒᵖ)
  have hMN_ne_bot := projectiveDimension_ne_bot_of_nontrivial (M ⊗[K] N) (R := (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)
  by_cases hM_top : CategoryTheory.projectiveDimension (ModuleCat.of Λ₁ᵐᵒᵖ M) = ⊤
  · rw [hM_top, withBot_top_add hN_ne_bot]
    by_contra hMN_ne_top
    obtain ⟨d, hd⟩ := exists_nat_of_projectiveDimension_ne_bot_ne_top _ hMN_ne_bot hMN_ne_top
    have hlt : HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) (d + 1) :=
      (projectiveDimension_le_iff _ _).mp (hd ▸ le_rfl)
    have _ := hasProjectiveDimensionLT_restrictLeft K Λ₁ Λ₂ (d + 1) (M ⊗[K] N) hlt
    obtain ⟨sL, rL, hsrL⟩ := isDirectSummand_left_tensorRight K Λ₁ Λ₂ M N
    let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let _ : Module Λ₁ᵐᵒᵖ (M ⊗[K] N) := Module.compHom (M ⊗[K] N) ι₁
    have hret : Retract (ModuleCat.of Λ₁ᵐᵒᵖ M) (ModuleCat.of Λ₁ᵐᵒᵖ (M ⊗[K] N)) :=
      ⟨ModuleCat.ofHom sL, ModuleCat.ofHom rL, by ext x; exact LinearMap.congr_fun hsrL x⟩
    have hM_le_d : CategoryTheory.projectiveDimension (ModuleCat.of Λ₁ᵐᵒᵖ M) ≤ (d : WithBot ℕ∞) :=
      (projectiveDimension_le_iff _ _).mpr (hret.hasProjectiveDimensionLT (d + 1))
    rw [hM_top] at hM_le_d
    exact absurd hM_le_d (by simp only [top_le_iff]; intro h; cases h)
  · by_cases hN_top : CategoryTheory.projectiveDimension (ModuleCat.of Λ₂ᵐᵒᵖ N) = ⊤
    · rw [hN_top, withBot_add_top hM_ne_bot]
      by_contra hMN_ne_top
      obtain ⟨d, hd⟩ := exists_nat_of_projectiveDimension_ne_bot_ne_top _ hMN_ne_bot hMN_ne_top
      have hlt : HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) (d + 1) :=
        (projectiveDimension_le_iff _ _).mp (hd ▸ le_rfl)
      have hNM_lt := hasProjectiveDimensionLT_tensorRight_swap K Λ₁ Λ₂ M N (d + 1) hlt
      let _ : Module (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ (N ⊗[K] M) := moduleTensorRight K Λ₂ Λ₁ N M
      have _ := hasProjectiveDimensionLT_restrictLeft K Λ₂ Λ₁ (d + 1) (N ⊗[K] M) hNM_lt
      obtain ⟨sR, rR, hsrR⟩ := isDirectSummand_left_tensorRight K Λ₂ Λ₁ N M
      let ι₂ : Λ₂ᵐᵒᵖ →+* (Λ₂ ⊗[K] Λ₁)ᵐᵒᵖ :=
        (Algebra.TensorProduct.opAlgEquiv K K Λ₂ Λ₁).toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom : Λ₂ᵐᵒᵖ →+* Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ)
      let _ : Module Λ₂ᵐᵒᵖ (N ⊗[K] M) := Module.compHom (N ⊗[K] M) ι₂
      have hret2 : Retract (ModuleCat.of Λ₂ᵐᵒᵖ N) (ModuleCat.of Λ₂ᵐᵒᵖ (N ⊗[K] M)) :=
        ⟨ModuleCat.ofHom sR, ModuleCat.ofHom rR, by ext x; exact LinearMap.congr_fun hsrR x⟩
      have hN_le_d : CategoryTheory.projectiveDimension (ModuleCat.of Λ₂ᵐᵒᵖ N) ≤ (d : WithBot ℕ∞) :=
        (projectiveDimension_le_iff _ _).mpr (hret2.hasProjectiveDimensionLT (d + 1))
      rw [hN_top] at hN_le_d
      exact absurd hN_le_d (by simp only [top_le_iff]; intro h; cases h)
    · obtain ⟨p, hp⟩ := exists_nat_of_projectiveDimension_ne_bot_ne_top _ hM_ne_bot hM_top
      obtain ⟨q, hq⟩ := exists_nat_of_projectiveDimension_ne_bot_ne_top _ hN_ne_bot hN_top
      rw [hp, hq]
      have hM_le : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ M) (p + 1) :=
        (projectiveDimension_le_iff _ _).mp (hp ▸ le_rfl)
      have hN_le : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ N) (q + 1) :=
        (projectiveDimension_le_iff _ _).mp (hq ▸ le_rfl)
      have hM_lt := not_hasProjectiveDimensionLT_of_projectiveDimension_eq _ p hM_ne_bot hp
      have hN_lt := not_hasProjectiveDimensionLT_of_projectiveDimension_eq _ q hN_ne_bot hq
      have hup : HasProjectiveDimensionLT
          (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) ((p + q) + 1) :=
        hasProjectiveDimensionLT_tensorRight_add K Λ₁ Λ₂ (p + q) p q rfl M N hM_le hN_le
      have hlo : ¬ HasProjectiveDimensionLT
          (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) (p + q) :=
        not_hasProjectiveDimensionLT_tensorRight_add K Λ₁ Λ₂ (p + q) p q rfl M N
          hM_le hM_lt hN_le hN_lt
      refine le_antisymm ?_ ?_
      · have hle : CategoryTheory.projectiveDimension
            (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) ≤ ((p + q : ℕ) : WithBot ℕ∞) :=
          (projectiveDimension_le_iff _ _).mpr hup
        exact_mod_cast hle
      · by_contra hlt_pq
        push Not at hlt_pq
        cases h : CategoryTheory.projectiveDimension (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) with
        | bot => exact hMN_ne_bot h
        | coe x =>
          cases x with
          | top =>
            rw [h] at hlt_pq
            exact not_top_lt hlt_pq
          | coe d =>
            rw [h] at hlt_pq
            have hd_lt : d < p + q := by exact_mod_cast hlt_pq
            have _ : HasProjectiveDimensionLT
                (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N)) (d + 1) :=
              (projectiveDimension_le_iff _ _).mp (h ▸ le_rfl)
            exact hlo (hasProjectiveDimensionLT_of_ge _ (d + 1) (p + q) (by lia))

end Papers.arxiv_2406_00253
