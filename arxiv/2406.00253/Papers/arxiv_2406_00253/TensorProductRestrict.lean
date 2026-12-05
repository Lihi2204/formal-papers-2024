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

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Restriction of Scalars and Direct-Summand Nakayama Helpers for Tensor Products

Helper lemmas supporting Lemma 4.1(1) of Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`): restriction of projective dimension from `(Λ₁ ⊗[K] Λ₂)ᵒᵖ` to `Λ₁ᵒᵖ`,
direct-summand splitting of `M` inside `M ⊗[K] N`, and nilpotent ideal Nakayama for direct
summands.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TensorProduct

universe u

/-- Every projective `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-module restricts to a projective `Λ₁ᵐᵒᵖ`-module. -/
lemma moduleProjective_restrictLeft_of_tensorRight (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (P : Type u) [AddCommGroup P] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ P]
    [Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ P] :
    let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    @Module.Projective Λ₁ᵐᵒᵖ _ P _ (Module.compHom P ι₁) := by
  classical
  intro ι₁
  let _ : Module Λ₁ᵐᵒᵖ P := Module.compHom P ι₁
  let b₂ := Module.Basis.ofVectorSpace K Λ₂ᵐᵒᵖ
  let I₂ := Module.Basis.ofVectorSpaceIndex K Λ₂ᵐᵒᵖ
  let _ : Module Λ₁ᵐᵒᵖ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    Module.compHom (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ι₁
  let _ : Module Λ₁ᵐᵒᵖ (Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ) :=
    Module.compHom (Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ)
      (Algebra.TensorProduct.includeRight : Λ₁ᵐᵒᵖ →ₐ[K] Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ).toRingHom
  let eRing : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ≃ₗ[Λ₁ᵐᵒᵖ] (I₂ →₀ Λ₁ᵐᵒᵖ) :=
    let eOp : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ≃ₗ[Λ₁ᵐᵒᵖ] (Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ) :=
      { toFun := (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).symm
        invFun := (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂)
        left_inv := (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).right_inv
        right_inv := (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).left_inv
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
          induction x' using TensorProduct.inductionOn with
          | tmul a b =>
            change (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).symm
              (ι₁ r * op (a ⊗ₜ[K] b)) = (r • op a) ⊗ₜ[K] op b
            have hι : ι₁ r = op (r.unop ⊗ₜ[K] (1 : Λ₂)) := rfl
            rw [hι, ← op_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            rfl
          | add x₁ x₂ ih₁ ih₂ =>
            rw [MulOpposite.op_add]
            change (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).symm
              (ι₁ r * (op x₁ + op x₂)) = r • (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).symm
                (op x₁ + op x₂)
            rw [mul_add, map_add, map_add, smul_add]
            exact congr_arg₂ (· + ·) ih₁ ih₂ }
    let eSwap : (Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ) ≃ₗ[Λ₁ᵐᵒᵖ] (Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ) :=
      { toFun := TensorProduct.comm K Λ₁ᵐᵒᵖ Λ₂ᵐᵒᵖ
        invFun := TensorProduct.comm K Λ₂ᵐᵒᵖ Λ₁ᵐᵒᵖ
        left_inv := (TensorProduct.comm K Λ₁ᵐᵒᵖ Λ₂ᵐᵒᵖ).left_inv
        right_inv := (TensorProduct.comm K Λ₁ᵐᵒᵖ Λ₂ᵐᵒᵖ).right_inv
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          induction x using TensorProduct.inductionOn with
          | tmul a b =>
            change (b ⊗ₜ[K] (r • a)) = ((1 : Λ₂ᵐᵒᵖ) ⊗ₜ[K] r) * (b ⊗ₜ[K] a)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
          | add x₁ x₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add] }
    let toFinsuppK : (Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ) →ₗ[K] (I₂ →₀ Λ₁ᵐᵒᵖ) :=
      TensorProduct.lift
        { toFun := fun b ↦
            { toFun := fun a ↦ (b₂.repr b).mapRange (fun c ↦ c • a) (zero_smul K a)
              map_add' := fun a₁ a₂ ↦ by
                ext i; simp [smul_add]
              map_smul' := fun c a ↦ by
                rw [RingHom.id_apply]; ext i
                simp [smul_comm c] }
          map_add' := fun b₁ b₂' ↦ by
            ext a i; simp [map_add, add_smul]
          map_smul' := fun c b ↦ by
            rw [RingHom.id_apply]; ext a i
            simp [map_smul, smul_eq_mul, mul_smul] }
    let fromFinsupp : (I₂ →₀ Λ₁ᵐᵒᵖ) →ₗ[Λ₁ᵐᵒᵖ] (Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ) :=
      { toFun := fun f ↦ f.sum fun i a ↦ b₂ i ⊗ₜ[K] a
        map_add' := fun f g ↦ Finsupp.sum_add_index' (fun _ ↦ TensorProduct.tmul_zero _ _)
          (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _)
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply]
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ ih₁ ih₂ =>
            rw [smul_add, Finsupp.sum_add_index' (fun _ ↦ TensorProduct.tmul_zero _ _)
              (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _), ih₁, ih₂,
              Finsupp.sum_add_index' (fun _ ↦ TensorProduct.tmul_zero _ _)
              (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _), smul_add]
          | single i a =>
            have hs1 : ((Finsupp.single i (r • a)).sum fun j c ↦ b₂ j ⊗ₜ[K] c) =
                b₂ i ⊗ₜ[K] (r • a) :=
              Finsupp.sum_single_index (TensorProduct.tmul_zero _ _)
            have hs2 : ((Finsupp.single i a).sum fun j c ↦ b₂ j ⊗ₜ[K] c) =
                b₂ i ⊗ₜ[K] a :=
              Finsupp.sum_single_index (TensorProduct.tmul_zero _ _)
            rw [Finsupp.smul_single, hs1, hs2]
            change (b₂ i ⊗ₜ[K] (r • a)) = ((1 : Λ₂ᵐᵒᵖ) ⊗ₜ[K] r) * (b₂ i ⊗ₜ[K] a)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul] }
    let eBasis : (Λ₂ᵐᵒᵖ ⊗[K] Λ₁ᵐᵒᵖ) ≃ₗ[Λ₁ᵐᵒᵖ] (I₂ →₀ Λ₁ᵐᵒᵖ) :=
      { toFun := toFinsuppK
        invFun := fromFinsupp
        left_inv := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ ih₁ ih₂ =>
            rw [map_add, fromFinsupp.map_add, ih₁, ih₂]
          | tmul b a =>
            change ((b₂.repr b).mapRange (fun c ↦ c • a) (zero_smul K a)).sum
              (fun i u ↦ b₂ i ⊗ₜ[K] u) = b ⊗ₜ[K] a
            rw [Finsupp.sum_mapRange_index (fun _ ↦ TensorProduct.tmul_zero _ _)]
            have hsum : (b₂.repr b).sum (fun i c ↦ b₂ i ⊗ₜ[K] (c • a)) =
                ((b₂.repr b).sum fun i c ↦ c • b₂ i) ⊗ₜ[K] a := by
              rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            have hlin : (b₂.repr b).sum (fun i c ↦ c • b₂ i) = b := by
              simpa [Finsupp.linearCombination_apply] using b₂.linearCombination_repr b
            rw [hsum, hlin]
        right_inv := fun f ↦ by
          induction f using Finsupp.induction_linear with
          | zero => simp [fromFinsupp]
          | add f₁ f₂ ih₁ ih₂ =>
            rw [fromFinsupp.map_add, map_add, ih₁, ih₂]
          | single i a =>
            have hs : (Finsupp.single i a).sum (fun j c ↦ b₂ j ⊗ₜ[K] c) = b₂ i ⊗ₜ[K] a :=
              Finsupp.sum_single_index (TensorProduct.tmul_zero _ _)
            change toFinsuppK (fromFinsupp (Finsupp.single i a)) = Finsupp.single i a
            dsimp [fromFinsupp]
            rw [hs]
            ext j
            change ((b₂.repr (b₂ i)).mapRange (fun c ↦ c • a) (zero_smul K a)) j =
              Finsupp.single i a j
            rw [Finsupp.mapRange_apply, b₂.repr_self]
            by_cases hj : i = j
            · subst hj; simp
            · simp [hj]
        map_add' := toFinsuppK.map_add
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
          | tmul b a =>
            ext i
            have hact : r • (b ⊗ₜ[K] a) = b ⊗ₜ[K] (r • a) := by
              change ((1 : Λ₂ᵐᵒᵖ) ⊗ₜ[K] r) * (b ⊗ₜ[K] a) = b ⊗ₜ[K] (r • a)
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
            rw [hact]
            change (b₂.repr b i) • (r • a) = r • ((b₂.repr b i) • a)
            rw [smul_comm] }
    eOp.trans (eSwap.trans eBasis)
  let eFree : (P →₀ (I₂ →₀ Λ₁ᵐᵒᵖ)) ≃ₗ[Λ₁ᵐᵒᵖ] (P →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
    { toFun := Finsupp.mapRange eRing.symm (map_zero _)
      invFun := Finsupp.mapRange eRing (map_zero _)
      left_inv := fun f ↦ by ext p; simp
      right_inv := fun f ↦ by ext p; simp
      map_add' := fun f g ↦ by ext p; simp [map_add]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply]; ext p; exact eRing.symm.map_smul r (f p) }
  have _ : Module.Projective Λ₁ᵐᵒᵖ (P →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
    Module.Projective.of_equiv eFree
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ P›
  let s₁ : P →ₗ[Λ₁ᵐᵒᵖ] (P →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
    { toFun := s
      map_add' := s.map_add
      map_smul' := fun r p ↦ by
        rw [RingHom.id_apply]
        ext q
        have h1 : (s (r • p)) q = (ι₁ r • s p) q :=
          congr_fun (congr_arg DFunLike.coe (s.map_smul (ι₁ r) p)) q
        exact h1 }
  let rFree : (P →₀ (I₂ →₀ Λ₁ᵐᵒᵖ)) →ₗ[Λ₁ᵐᵒᵖ] P :=
    { toFun := fun f ↦ Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id (eFree f)
      map_add' := fun f g ↦ by rw [eFree.map_add, map_add]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply]
        induction f using Finsupp.induction_linear with
        | zero => rw [smul_zero, map_zero, map_zero, smul_zero]
        | add f₁ f₂ ih₁ ih₂ =>
          rw [smul_add, eFree.map_add, eFree.map_add, map_add, map_add, smul_add, ih₁, ih₂]
        | single p b =>
          have h1 : eFree (Finsupp.single p b) = Finsupp.single p (eRing.symm b) := by
            ext q
            change Finsupp.mapRange eRing.symm (map_zero _) (Finsupp.single p b) q = _
            rw [Finsupp.mapRange_apply, Finsupp.single_apply, Finsupp.single_apply]
            split_ifs
            · rfl
            · exact map_zero _
          have h2 : eFree (r • Finsupp.single p b) =
              Finsupp.single p (ι₁ r * eRing.symm b) := by
            rw [Finsupp.smul_single]
            ext q
            change Finsupp.mapRange eRing.symm (map_zero _)
              (Finsupp.single p (r • b)) q = _
            rw [Finsupp.mapRange_apply, Finsupp.single_apply, Finsupp.single_apply]
            split_ifs
            · exact eRing.symm.map_smul r b
            · exact map_zero _
          rw [h1, h2, Finsupp.linearCombination_single, Finsupp.linearCombination_single, id_eq]
          exact mul_smul (ι₁ r) (eRing.symm b) p }
  let s₁Free : P →ₗ[Λ₁ᵐᵒᵖ] (P →₀ (I₂ →₀ Λ₁ᵐᵒᵖ)) := eFree.symm.toLinearMap.comp s₁
  exact Module.Projective.of_split s₁Free rFree (LinearMap.ext fun p ↦ by
    change Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id (eFree (eFree.symm (s p))) = p
    rw [eFree.apply_symm_apply]
    exact hs p)

/-- Projective dimension over `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ` is at least projective dimension over `Λ₁ᵐᵒᵖ`. -/
lemma hasProjectiveDimensionLT_restrictLeft (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] :
    ∀ (n : ℕ) (X : Type u) [AddCommGroup X] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X],
      let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
        (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
      HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X) n →
      @HasProjectiveDimensionLT (ModuleCat.{u} Λ₁ᵐᵒᵖ) _ _
        (@ModuleCat.of Λ₁ᵐᵒᵖ _ X _ (Module.compHom X ι₁)) n
  | 0, X, _, _, hX => by
    let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let _ : Module Λ₁ᵐᵒᵖ X := Module.compHom X ι₁
    have hsub : Subsingleton X :=
      (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X)).mp
        ((hasProjectiveDimensionLT_zero_iff_isZero _).mp hX)
    exact (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of Λ₁ᵐᵒᵖ X)).mpr hsub)
  | 1, X, _, _, hX => by
    let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let _ : Module Λ₁ᵐᵒᵖ X := Module.compHom X ι₁
    have hXp : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X :=
      (IsProjective.iff_projective X).mpr
        ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ X)).mpr hX)
    have hXp1 : Module.Projective Λ₁ᵐᵒᵖ X :=
      moduleProjective_restrictLeft_of_tensorRight K Λ₁ Λ₂ X
    exact (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Λ₁ᵐᵒᵖ X)).mp
      ((IsProjective.iff_projective X).mp hXp1)
  | m + 2, X, _, _, hX => by
    let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let _ : Module Λ₁ᵐᵒᵖ X := Module.compHom X ι₁
    let P := X →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
    let π : P →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] X := Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ id
    have hπ_surj : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by
      dsimp [π]
      rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
    have _ : @Module.Projective Λ₁ᵐᵒᵖ _ P _ (Module.compHom P ι₁) :=
      moduleProjective_restrictLeft_of_tensorRight K Λ₁ Λ₂ P
    let _ : Module Λ₁ᵐᵒᵖ P := Module.compHom P ι₁
    let π₁ : P →ₗ[Λ₁ᵐᵒᵖ] X :=
      { toFun := π
        map_add' := π.map_add
        map_smul' := fun r p ↦ by
          rw [RingHom.id_apply]
          exact π.map_smul (ι₁ r) p }
    have hker : HasProjectiveDimensionLT (ModuleCat.of (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (LinearMap.ker π)) (m + 1) :=
      (π.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mp hX
    have _ := hasProjectiveDimensionLT_restrictLeft K Λ₁ Λ₂ (m + 1) (LinearMap.ker π) hker
    let _ : Module Λ₁ᵐᵒᵖ (LinearMap.ker π) := Module.compHom (LinearMap.ker π) ι₁
    have eKer : LinearMap.ker π₁ ≃ₗ[Λ₁ᵐᵒᵖ] LinearMap.ker π :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩
        invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have ih_ker1 : HasProjectiveDimensionLT (ModuleCat.of Λ₁ᵐᵒᵖ (LinearMap.ker π₁)) (m + 1) :=
      hasProjectiveDimensionLT_of_iso eKer.symm.toModuleIso (m + 1)
    exact (π₁.hasProjectiveDimensionLE_succ_iff_ker hπ_surj m).mpr ih_ker1

/-- For nontrivial `N`, `M` is a `Λ₁ᵐᵒᵖ`-direct summand of `M ⊗[K] N`. -/
lemma isDirectSummand_left_tensorRight (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    (N : Type u) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    [Nontrivial N] :
    let ι₁ : Λ₁ᵐᵒᵖ →+* (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : Λ₁ᵐᵒᵖ →+* Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ)
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    let _ : Module Λ₁ᵐᵒᵖ (M ⊗[K] N) := Module.compHom (M ⊗[K] N) ι₁
    IsDirectSummand Λ₁ᵐᵒᵖ M (M ⊗[K] N) := by
  intro ι₁
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  let _ : Module Λ₁ᵐᵒᵖ (M ⊗[K] N) := Module.compHom (M ⊗[K] N) ι₁
  let bN := Module.Basis.ofVectorSpace K N
  obtain ⟨n₀, hn₀⟩ := exists_ne (0 : N)
  have hn₀_repr : bN.repr n₀ ≠ 0 := fun h ↦ hn₀ (bN.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨j₀, hj₀⟩ : ∃ j, bN.repr n₀ j ≠ 0 := Finsupp.ne_iff.mp hn₀_repr
  let φ : N →ₗ[K] K := (Finsupp.lapply j₀).comp bN.repr.toLinearMap
  have hφ : φ n₀ ≠ 0 := hj₀
  let n₁ : N := (φ n₀)⁻¹ • n₀
  have hφn₁ : φ n₁ = 1 := by
    simp only [n₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hφ]
  let s : M →ₗ[Λ₁ᵐᵒᵖ] (M ⊗[K] N) :=
    { toFun := fun m ↦ m ⊗ₜ[K] n₁
      map_add' := fun m₁ m₂ ↦ TensorProduct.add_tmul m₁ m₂ n₁
      map_smul' := fun a m ↦ by
        rw [RingHom.id_apply]
        change (a • m) ⊗ₜ[K] n₁ = ι₁ a • (m ⊗ₜ[K] n₁)
        have hι : ι₁ a = op (unop a ⊗ₜ[K] (1 : Λ₂)) := by
          simp [ι₁, Algebra.TensorProduct.opAlgEquiv]
        rw [hι, moduleTensorRight_smul_tmul, op_one, one_smul, op_unop] }
  let rK : (M ⊗[K] N) →ₗ[K] M :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun n ↦ φ n • m
            map_add' := fun n' n'' ↦ by rw [map_add, add_smul]
            map_smul' := fun c n' ↦ by
              rw [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul] }
        map_add' := fun m₁ m₂ ↦ by ext n'; simp [smul_add]
        map_smul' := fun c m' ↦ by
          ext n'
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [smul_comm] }
  let r : (M ⊗[K] N) →ₗ[Λ₁ᵐᵒᵖ] M :=
    { toFun := rK
      map_add' := rK.map_add
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply]
        have hι : ι₁ a = op (unop a ⊗ₜ[K] (1 : Λ₂)) := by
          simp [ι₁, Algebra.TensorProduct.opAlgEquiv]
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          change rK (ι₁ a • (m ⊗ₜ[K] n)) = a • rK (m ⊗ₜ[K] n)
          rw [hι, moduleTensorRight_smul_tmul, op_one, one_smul, op_unop]
          change φ n • (a • m) = a • (φ n • m)
          rw [smul_comm]
        | add x₁ x₂ ih₁ ih₂ =>
          change rK (ι₁ a • (x₁ + x₂)) = a • rK (x₁ + x₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congr_arg₂ (· + ·) ih₁ ih₂ }
  refine ⟨s, r, LinearMap.ext fun m ↦ ?_⟩
  change φ n₁ • m = m
  rw [hφn₁, one_smul]

/-- Nilpotent ideal Nakayama for direct summands: if `I^N = ⊥` and `s : X →ₗ[S] Y` is a split
monomorphism with `s x ∈ I • ⊤` for all `x`, then `Subsingleton X`. -/
lemma subsingleton_of_isDirectSummand_le_nilpotent_smul {S : Type u} [Ring S]
    {I : Ideal S} {N : ℕ} (hI : I ^ N = ⊥)
    {X Y : Type u} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    (s : X →ₗ[S] Y) (r : Y →ₗ[S] X) (hsr : r.comp s = LinearMap.id)
    (hsI : ∀ x : X, s x ∈ I • (⊤ : Submodule S Y)) :
    Subsingleton X := by
  have htop_le : (⊤ : Submodule S X) ≤ I • (⊤ : Submodule S X) := by
    intro x _
    have hx : x = r (s x) := (LinearMap.congr_fun hsr x).symm
    rw [hx]
    refine Submodule.smul_induction_on (hsI x)
      (fun a ha y _ ↦ by rw [r.map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
      (fun y₁ y₂ hy₁ hy₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hy₁ hy₂)
  have hpow : ∀ k : ℕ, (⊤ : Submodule S X) ≤ (I ^ k) • (⊤ : Submodule S X) := by
    intro k
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ k ih =>
      rw [Submodule.pow_succ, Submodule.mul_smul]
      exact ih.trans (Submodule.smul_le.mpr fun a ha x hx ↦
        Submodule.smul_mem_smul ha (htop_le hx))
  refine ⟨fun x₁ x₂ ↦ ?_⟩
  have h0 : ∀ x : X, x = 0 := fun x ↦ by
    have hx := hpow N (Submodule.mem_top (x := x))
    rw [hI, Submodule.bot_smul, Submodule.mem_bot] at hx
    exact hx
  rw [h0 x₁, h0 x₂]

lemma ideal_sup_pow_eq_bot_of_two_sided {R : Type*} [Ring R]
    (J₁ J₂ : Ideal R) [J₁.IsTwoSided] [J₂.IsTwoSided]
    {N₁ N₂ : ℕ} (hA : J₁ ^ N₁ = ⊥) (hB : J₂ ^ N₂ = ⊥) :
    (J₁ ⊔ J₂) ^ (N₁ + N₂) = ⊥ := by
  have hpow_bot_add : ∀ {J : Ideal R} {N : ℕ}, J ^ N = ⊥ → ∀ d : ℕ, J ^ (N + d) = ⊥ := by
    intro J N hN d
    induction d with
    | zero => exact hN
    | succ d ih =>
      rw [← Nat.add_assoc, Submodule.pow_succ, ih, Submodule.bot_mul]
  have hsum_le : ∀ (m : ℕ),
      (J₁ ⊔ J₂) ^ m ≤ ⨆ (a : Fin (m + 1)), J₁ ^ (a : ℕ) ⊓ J₂ ^ (m - (a : ℕ)) := by
    intro m
    induction m with
    | zero =>
      refine le_iSup_of_le ⟨0, Nat.zero_lt_one⟩ ?_
      simp only [Nat.sub_self, Submodule.pow_zero, inf_idem, le_rfl]
    | succ m ihm =>
      rw [Submodule.pow_succ]
      refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
      have hx' := ihm hx
      rw [Submodule.mem_sup] at hy
      rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [mul_add]
      refine Submodule.add_mem _ ?_ ?_
      · have hsub1 :
            (⨆ (a : Fin (m + 1)), (J₁ ^ (a : ℕ) ⊓ J₂ ^ (m - (a : ℕ)) : Submodule R R)) ≤
              Submodule.comap (LinearMap.mulRight R y₁)
                (⨆ (a : Fin (m + 2)), J₁ ^ (a : ℕ) ⊓ J₂ ^ (m + 1 - (a : ℕ))) := by
          refine iSup_le fun a z hz ↦
            Submodule.mem_iSup_of_mem ⟨(a : ℕ) + 1, Nat.succ_lt_succ a.isLt⟩ ?_
          rw [Nat.succ_sub_succ, Submodule.mem_inf]
          exact ⟨by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hz.1 hy₁,
            Ideal.mul_mem_right _ _ hz.2⟩
        exact hsub1 hx'
      · have hsub2 :
            (⨆ (a : Fin (m + 1)), (J₁ ^ (a : ℕ) ⊓ J₂ ^ (m - (a : ℕ)) : Submodule R R)) ≤
              Submodule.comap (LinearMap.mulRight R y₂)
                (⨆ (a : Fin (m + 2)), J₁ ^ (a : ℕ) ⊓ J₂ ^ (m + 1 - (a : ℕ))) := by
          refine iSup_le fun a z hz ↦
            Submodule.mem_iSup_of_mem ⟨(a : ℕ), Nat.lt_succ_of_lt a.isLt⟩ ?_
          rw [Nat.succ_sub (Nat.le_of_lt_succ a.isLt), Submodule.mem_inf]
          exact ⟨Ideal.mul_mem_right _ _ hz.1,
            by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hz.2 hy₂⟩
        exact hsub2 hx'
  refine le_antisymm ((hsum_le (N₁ + N₂)).trans (iSup_le fun a ↦ ?_)) bot_le
  by_cases ha1 : N₁ ≤ (a : ℕ)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha1
    rw [hd, hpow_bot_add hA d, bot_inf_eq]
  · have hb2 : N₂ ≤ N₁ + N₂ - (a : ℕ) := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb2
    rw [hd, hpow_bot_add hB d, inf_bot_eq]

end Papers.arxiv_2406_00253
