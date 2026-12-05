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

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2406_00253.BoundsAndGlobalDim
public import TauCeti.RingTheory.Jacobson.MulOpposite

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Tensor Products of Algebras: Lemma 4.1(2)–(3)

This module formalizes the tensor-product module structure, `KRightMod` scalar-tower wrapper,
and Lemma 4.1(2)–(3) (`lem:tensor product`) of Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`), Section 4. The projective-dimension additivity and opposite big finitistic
dimension superadditivity results of Lemma 4.1(1) (`projectiveDimension_tensorRight_eq_add` and
`FindimLeft_tensor_ge_add`) reside in `Papers.arxiv_2406_00253.TensorProductProjectiveDim` and
`Papers.arxiv_2406_00253.TensorProductFindim`.

## Main results

* `moduleTensorRight`: canonical `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-module structure on `M ⊗[K] N` via
  `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ≃ₐ[K] Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ`.
* `isDirectSummand_tensorRight_left`, `isDirectSummand_tensorRight_right`: Lemma 4.1(2), showing
  that tensoring with `- ⊗[K] N` or `M ⊗[K] -` preserves direct summands.
* `kdellMod_tensor_projective_le`: Lemma 4.1(3), showing `k-dell_{Λ₁ ⊗ Λ₂}(M ⊗ Q) ≤ k-dell_{Λ₁} M`
  when `Q ∈ mod Λ₂` is projective.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TensorProduct

universe u v w

/-! ### 1. Right `(Λ₁ ⊗[K] Λ₂)`-Modules on Tensor Products -/

section TensorModule

/-- The `K`-algebra homomorphism `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ →ₐ[K] Module.End K (M ⊗[K] N)` induced by the
right `Λ₁`-action on `M` and the right `Λ₂`-action on `N`. -/
def tensorRightAlgHom (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type v) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    (N : Type w) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N] :
    (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ →ₐ[K] Module.End K (M ⊗[K] N) :=
  let f : Λ₁ᵐᵒᵖ →ₐ[K] Module.End K (M ⊗[K] N) :=
    { toFun := fun a ↦ (Algebra.lsmul K K M a).rTensor N
      map_one' := by
        apply TensorProduct.ext'
        intro m n
        change ((1 : Λ₁ᵐᵒᵖ) • m) ⊗ₜ[K] n = m ⊗ₜ[K] n
        rw [one_smul]
      map_mul' := fun a₁ a₂ ↦ by
        apply TensorProduct.ext'
        intro m n
        change ((a₁ * a₂) • m) ⊗ₜ[K] n = (a₁ • (a₂ • m)) ⊗ₜ[K] n
        rw [mul_smul]
      map_zero' := by
        apply TensorProduct.ext'
        intro m n
        change ((0 : Λ₁ᵐᵒᵖ) • m) ⊗ₜ[K] n = 0
        rw [zero_smul, TensorProduct.zero_tmul]
      map_add' := fun a₁ a₂ ↦ by
        apply TensorProduct.ext'
        intro m n
        change ((a₁ + a₂) • m) ⊗ₜ[K] n = (a₁ • m) ⊗ₜ[K] n + (a₂ • m) ⊗ₜ[K] n
        rw [add_smul, TensorProduct.add_tmul]
      commutes' := fun c ↦ by
        apply TensorProduct.ext'
        intro m n
        change (algebraMap K Λ₁ᵐᵒᵖ c • m) ⊗ₜ[K] n = c • (m ⊗ₜ[K] n)
        rw [algebraMap_smul, TensorProduct.smul_tmul'] }
  let g : Λ₂ᵐᵒᵖ →ₐ[K] Module.End K (M ⊗[K] N) :=
    { toFun := fun b ↦ (Algebra.lsmul K K N b).lTensor M
      map_one' := by
        apply TensorProduct.ext'
        intro m n
        change m ⊗ₜ[K] ((1 : Λ₂ᵐᵒᵖ) • n) = m ⊗ₜ[K] n
        rw [one_smul]
      map_mul' := fun b₁ b₂ ↦ by
        apply TensorProduct.ext'
        intro m n
        change m ⊗ₜ[K] ((b₁ * b₂) • n) = m ⊗ₜ[K] (b₁ • (b₂ • n))
        rw [mul_smul]
      map_zero' := by
        apply TensorProduct.ext'
        intro m n
        change m ⊗ₜ[K] ((0 : Λ₂ᵐᵒᵖ) • n) = 0
        rw [zero_smul, TensorProduct.tmul_zero]
      map_add' := fun b₁ b₂ ↦ by
        apply TensorProduct.ext'
        intro m n
        change m ⊗ₜ[K] ((b₁ + b₂) • n) = m ⊗ₜ[K] (b₁ • n) + m ⊗ₜ[K] (b₂ • n)
        rw [add_smul, TensorProduct.tmul_add]
      commutes' := fun c ↦ by
        apply TensorProduct.ext'
        intro m n
        change m ⊗ₜ[K] (algebraMap K Λ₂ᵐᵒᵖ c • n) = c • (m ⊗ₜ[K] n)
        rw [algebraMap_smul, TensorProduct.tmul_smul] }
  have hcomm : ∀ a b, Commute (f a) (g b) := fun a b ↦ by
    apply TensorProduct.ext'
    intro m n
    change (a • m) ⊗ₜ[K] (b • n) = (a • m) ⊗ₜ[K] (b • n)
    rfl
  (Algebra.TensorProduct.lift f g hcomm).comp
    (Algebra.TensorProduct.opAlgEquiv K K Λ₁ Λ₂).symm.toAlgHom

/-- Canonical `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-module structure on `M ⊗[K] N` induced from
`(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ≃ₐ[K] Λ₁ᵐᵒᵖ ⊗[K] Λ₂ᵐᵒᵖ`. -/
@[instance_reducible]
def moduleTensorRight (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type v) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    (N : Type w) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N] :
    Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) where
  smul r x := (tensorRightAlgHom K Λ₁ Λ₂ M N r) x
  one_smul x := by
    change (tensorRightAlgHom K Λ₁ Λ₂ M N 1) x = x
    rw [map_one]
    rfl
  mul_smul r s x := by
    change (tensorRightAlgHom K Λ₁ Λ₂ M N (r * s)) x =
      (tensorRightAlgHom K Λ₁ Λ₂ M N r) ((tensorRightAlgHom K Λ₁ Λ₂ M N s) x)
    rw [map_mul]
    rfl
  smul_zero r := map_zero _
  smul_add r x y := map_add _ x y
  add_smul r s x := by
    change (tensorRightAlgHom K Λ₁ Λ₂ M N (r + s)) x =
      (tensorRightAlgHom K Λ₁ Λ₂ M N r) x + (tensorRightAlgHom K Λ₁ Λ₂ M N s) x
    rw [map_add, LinearMap.add_apply]
  zero_smul x := by
    change (tensorRightAlgHom K Λ₁ Λ₂ M N 0) x = 0
    rw [map_zero, LinearMap.zero_apply]

lemma moduleTensorRight_smul_tmul (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M : Type v} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type w} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (a : Λ₁) (b : Λ₂) (m : M) (n : N) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    (op (a ⊗ₜ[K] b) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • (m ⊗ₜ[K] n) = (op a • m) ⊗ₜ[K] (op b • n) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  change (tensorRightAlgHom K Λ₁ Λ₂ M N (op (a ⊗ₜ[K] b))) (m ⊗ₜ[K] n) = _
  unfold tensorRightAlgHom
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.opAlgEquiv_symm_tmul,
    Algebra.TensorProduct.lift_tmul]
  rfl

/-- Lift an `Λ₁ᵐᵒᵖ`-linear map `f : M₁ →ₗ[Λ₁ᵐᵒᵖ] M₂` and an `Λ₂ᵐᵒᵖ`-linear map
`g : N₁ →ₗ[Λ₂ᵐᵒᵖ] N₂` to a `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-linear map `M₁ ⊗[K] N₁ →ₗ M₂ ⊗[K] N₂`. -/
def tensorRightMap (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M₁ : Type v} [AddCommGroup M₁] [Module Λ₁ᵐᵒᵖ M₁] [Module K M₁] [IsScalarTower K Λ₁ᵐᵒᵖ M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module Λ₁ᵐᵒᵖ M₂] [Module K M₂] [IsScalarTower K Λ₁ᵐᵒᵖ M₂]
    {N₁ : Type w} [AddCommGroup N₁] [Module Λ₂ᵐᵒᵖ N₁] [Module K N₁] [IsScalarTower K Λ₂ᵐᵒᵖ N₁]
    {N₂ : Type*} [AddCommGroup N₂] [Module Λ₂ᵐᵒᵖ N₂] [Module K N₂] [IsScalarTower K Λ₂ᵐᵒᵖ N₂]
    (f : M₁ →ₗ[Λ₁ᵐᵒᵖ] M₂) (g : N₁ →ₗ[Λ₂ᵐᵒᵖ] N₂) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₁ ⊗[K] N₁) := moduleTensorRight K Λ₁ Λ₂ M₁ N₁
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₂ ⊗[K] N₂) := moduleTensorRight K Λ₁ Λ₂ M₂ N₂
    (M₁ ⊗[K] N₁) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M₂ ⊗[K] N₂) :=
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₁ ⊗[K] N₁) := moduleTensorRight K Λ₁ Λ₂ M₁ N₁
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₂ ⊗[K] N₂) := moduleTensorRight K Λ₁ Λ₂ M₂ N₂
  let fK : M₁ →ₗ[K] M₂ := f.restrictScalars K
  let gK : N₁ →ₗ[K] N₂ := g.restrictScalars K
  { toFun := TensorProduct.map fK gK
    map_add' := (TensorProduct.map fK gK).map_add
    map_smul' := fun r x ↦ by
      rw [RingHom.id_apply]
      obtain ⟨t, rfl⟩ := MulOpposite.op_surjective r
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          rw [moduleTensorRight_smul_tmul K Λ₁ Λ₂ a b m n]
          change TensorProduct.map fK gK ((op a • m) ⊗ₜ[K] (op b • n)) =
            (op (a ⊗ₜ[K] b) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) •
              TensorProduct.map fK gK (m ⊗ₜ[K] n)
          rw [TensorProduct.map_tmul]
          change f (op a • m) ⊗ₜ[K] g (op b • n) =
            (op (a ⊗ₜ[K] b) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • (f m ⊗ₜ[K] g n)
          rw [f.map_smul, g.map_smul, ← moduleTensorRight_smul_tmul K Λ₁ Λ₂ a b]
        | add x₁ x₂ ih₁ ih₂ =>
          rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [MulOpposite.op_add, add_smul, map_add, ih₁, ih₂, add_smul] }

/-- `M ⊗[K] N` is finitely generated over `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ` whenever `M` and `N` are finitely
generated over `Λ₁ᵐᵒᵖ` and `Λ₂ᵐᵒᵖ`. -/
theorem moduleFinite_tensorRight (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type v) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    [hM : Module.Finite Λ₁ᵐᵒᵖ M]
    (N : Type w) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    [hN : Module.Finite Λ₂ᵐᵒᵖ N] :
    @Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) _ _ (moduleTensorRight K Λ₁ Λ₂ M N) := by
  classical
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  rcases hM with ⟨sM, hsM⟩
  rcases hN with ⟨sN, hsN⟩
  let gen : Finset (M ⊗[K] N) := (sM ×ˢ sN).image fun p ↦ p.1 ⊗ₜ[K] p.2
  refine ⟨gen, eq_top_iff.mpr fun x _ ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => exact Submodule.add_mem _ (ih₁ Submodule.mem_top) (ih₂ Submodule.mem_top)
  | tmul m n =>
    have hm : m ∈ Submodule.span Λ₁ᵐᵒᵖ (sM : Set M) := by rw [hsM]; trivial
    have hn : n ∈ Submodule.span Λ₂ᵐᵒᵖ (sN : Set N) := by rw [hsN]; trivial
    induction hm using Submodule.span_induction with
    | mem m₀ hm₀ =>
      induction hn using Submodule.span_induction with
      | mem n₀ hn₀ =>
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(m₀, n₀), Finset.mem_product.mpr ⟨hm₀, hn₀⟩, rfl⟩))
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add n₁ n₂ _ _ ihn₁ ihn₂ =>
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ (ihn₁ Submodule.mem_top) (ihn₂ Submodule.mem_top)
      | smul b n₁ _ ihn₁ =>
        have hsm : m₀ ⊗ₜ[K] (b • n₁) =
            (op ((1 : Λ₁) ⊗ₜ[K] unop b) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • (m₀ ⊗ₜ[K] n₁) := by
          rw [moduleTensorRight_smul_tmul, op_one, one_smul, op_unop]
        rw [hsm]
        exact Submodule.smul_mem _ _ (ihn₁ Submodule.mem_top)
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add m₁ m₂ _ _ ihm₁ ihm₂ =>
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ (ihm₁ Submodule.mem_top) (ihm₂ Submodule.mem_top)
    | smul a m₁ _ ihm₁ =>
      have hsm : (a • m₁) ⊗ₜ[K] n =
          (op (unop a ⊗ₜ[K] (1 : Λ₂)) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • (m₁ ⊗ₜ[K] n) := by
        rw [moduleTensorRight_smul_tmul, op_one, one_smul, op_unop]
      rw [hsm]
      exact Submodule.smul_mem _ _ (ihm₁ Submodule.mem_top)

private noncomputable def pairFinsuppTensorRight (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {P : Type v} {Q : Type w}
    (a : P →₀ Λ₁ᵐᵒᵖ) (b : Q →₀ Λ₂ᵐᵒᵖ) : (P × Q) →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
  a.sum fun i r₁ ↦ b.sum fun j r₂ ↦ Finsupp.single (i, j) (op (unop r₁ ⊗ₜ[K] unop r₂))

private lemma pairFinsuppTensorRight_apply (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {P : Type v} {Q : Type w}
    (a : P →₀ Λ₁ᵐᵒᵖ) (b : Q →₀ Λ₂ᵐᵒᵖ) (i : P) (j : Q) :
    pairFinsuppTensorRight K Λ₁ Λ₂ a b (i, j) = op (unop (a i) ⊗ₜ[K] unop (b j)) := by
  classical
  unfold pairFinsuppTensorRight
  rw [Finsupp.sum_apply, Finsupp.sum]
  have hinner : ∀ i' : P,
      (b.sum fun j' r₂ ↦ Finsupp.single (i', j') (op (unop (a i') ⊗ₜ[K] unop r₂))) (i, j) =
        if i' = i then op (unop (a i) ⊗ₜ[K] unop (b j)) else 0 := by
    intro i'
    rw [Finsupp.sum_apply, Finsupp.sum]
    simp only [Finsupp.single_apply, Prod.mk.injEq]
    by_cases hi' : i' = i
    · subst hi'
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [hj']
      · intro hj
        simp [Finsupp.notMem_support_iff.mp hj]
    · simp [hi']
  simp_rw [hinner]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · intro hi
    simp [Finsupp.notMem_support_iff.mp hi]

private lemma pairFinsuppTensorRight_eq_sum (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {P : Type v} {Q : Type w}
    (a : P →₀ Λ₁ᵐᵒᵖ) (b : Q →₀ Λ₂ᵐᵒᵖ) :
    pairFinsuppTensorRight K Λ₁ Λ₂ a b =
      a.sum fun i r₁ ↦ b.sum fun j r₂ ↦ Finsupp.single (i, j) (op (unop r₁ ⊗ₜ[K] unop r₂)) :=
  rfl

attribute [irreducible] pairFinsuppTensorRight

private noncomputable def tensorRightSplitK (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {P : Type v} [AddCommGroup P] [Module Λ₁ᵐᵒᵖ P] [Module K P] [IsScalarTower K Λ₁ᵐᵒᵖ P]
    {Q : Type w} [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    (sP : P →ₗ[Λ₁ᵐᵒᵖ] P →₀ Λ₁ᵐᵒᵖ) (sQ : Q →ₗ[Λ₂ᵐᵒᵖ] Q →₀ Λ₂ᵐᵒᵖ) :
    (P ⊗[K] Q) →ₗ[K] ((P × Q) →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
  TensorProduct.lift
    { toFun := fun p ↦
        { toFun := fun q ↦ pairFinsuppTensorRight K Λ₁ Λ₂ (sP p) (sQ q)
          map_add' := fun q₁ q₂ ↦ by
            ext ⟨i, j⟩
            rw [pairFinsuppTensorRight_apply, Finsupp.add_apply, pairFinsuppTensorRight_apply,
              pairFinsuppTensorRight_apply, sQ.map_add, Finsupp.add_apply,
              MulOpposite.unop_add, TensorProduct.tmul_add, MulOpposite.op_add]
          map_smul' := fun c q ↦ by
            rw [RingHom.id_apply]
            ext ⟨i, j⟩
            rw [pairFinsuppTensorRight_apply, Finsupp.smul_apply, pairFinsuppTensorRight_apply]
            have hsc : (sQ (c • q) j).unop = c • (sQ q j).unop := by
              rw [← algebraMap_smul Λ₂ᵐᵒᵖ c q, sQ.map_smul, Finsupp.smul_apply, algebraMap_smul]
              rfl
            rw [hsc, TensorProduct.tmul_smul, MulOpposite.op_smul] }
      map_add' := fun p₁ p₂ ↦ by
        ext q ⟨i, j⟩
        change (pairFinsuppTensorRight K Λ₁ Λ₂ (sP (p₁ + p₂)) (sQ q)) (i, j) =
          (pairFinsuppTensorRight K Λ₁ Λ₂ (sP p₁) (sQ q)) (i, j) +
            (pairFinsuppTensorRight K Λ₁ Λ₂ (sP p₂) (sQ q)) (i, j)
        rw [pairFinsuppTensorRight_apply, pairFinsuppTensorRight_apply,
          pairFinsuppTensorRight_apply, sP.map_add, Finsupp.add_apply,
          MulOpposite.unop_add, TensorProduct.add_tmul, MulOpposite.op_add]
      map_smul' := fun c p ↦ by
        rw [RingHom.id_apply]
        ext q ⟨i, j⟩
        change (pairFinsuppTensorRight K Λ₁ Λ₂ (sP (c • p)) (sQ q)) (i, j) =
          c • (pairFinsuppTensorRight K Λ₁ Λ₂ (sP p) (sQ q)) (i, j)
        rw [pairFinsuppTensorRight_apply, pairFinsuppTensorRight_apply]
        have hsc : (sP (c • p) i).unop = c • (sP p i).unop := by
          rw [← algebraMap_smul Λ₁ᵐᵒᵖ c p, sP.map_smul, Finsupp.smul_apply, algebraMap_smul]
          rfl
        rw [hsc, ← TensorProduct.smul_tmul', MulOpposite.op_smul] }

private lemma tensorRightSplitK_tmul (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {P : Type v} [AddCommGroup P] [Module Λ₁ᵐᵒᵖ P] [Module K P] [IsScalarTower K Λ₁ᵐᵒᵖ P]
    {Q : Type w} [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    (sP : P →ₗ[Λ₁ᵐᵒᵖ] P →₀ Λ₁ᵐᵒᵖ) (sQ : Q →ₗ[Λ₂ᵐᵒᵖ] Q →₀ Λ₂ᵐᵒᵖ) (p : P) (q : Q) :
    tensorRightSplitK K Λ₁ Λ₂ sP sQ (p ⊗ₜ[K] q) =
      pairFinsuppTensorRight K Λ₁ Λ₂ (sP p) (sQ q) :=
  rfl

/-- `P ⊗[K] Q` is projective over `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ` whenever `P` and `Q` are projective over
`Λ₁ᵐᵒᵖ` and `Λ₂ᵐᵒᵖ`. -/
theorem moduleProjective_tensorRight (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (P : Type v) [AddCommGroup P] [Module Λ₁ᵐᵒᵖ P] [Module K P] [IsScalarTower K Λ₁ᵐᵒᵖ P]
    [hP : Module.Projective Λ₁ᵐᵒᵖ P]
    (Q : Type w) [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    [hQ : Module.Projective Λ₂ᵐᵒᵖ Q] :
    @Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ _ (P ⊗[K] Q) _ (moduleTensorRight K Λ₁ Λ₂ P Q) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (P ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ P Q
  rw [Module.projective_def] at hP hQ
  obtain ⟨sP, hsP⟩ := hP
  obtain ⟨sQ, hsQ⟩ := hQ
  let splitK := tensorRightSplitK K Λ₁ Λ₂ sP sQ
  let toFree : (P ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] ((P × Q) →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) :=
    { toFun := splitK
      map_add' := splitK.map_add
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        obtain ⟨t, rfl⟩ := MulOpposite.op_surjective r
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          induction x using TensorProduct.inductionOn with
          | tmul p q =>
            rw [moduleTensorRight_smul_tmul K Λ₁ Λ₂ u v p q]
            change splitK ((op u • p) ⊗ₜ[K] (op v • q)) =
              (op (u ⊗ₜ[K] v) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • splitK (p ⊗ₜ[K] q)
            rw [tensorRightSplitK_tmul, tensorRightSplitK_tmul]
            ext ⟨i, j⟩
            rw [Finsupp.smul_apply, pairFinsuppTensorRight_apply, pairFinsuppTensorRight_apply,
              sP.map_smul, sQ.map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul, unop_mul, unop_mul, unop_op, unop_op,
              ← Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.op_mul, smul_eq_mul]
          | add x₁ x₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [MulOpposite.op_add, add_smul, map_add, ih₁, ih₂, add_smul] }
  let fromFree : ((P × Q) →₀ (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (P ⊗[K] Q) :=
    Finsupp.linearCombination (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ fun pq : P × Q ↦ pq.1 ⊗ₜ[K] pq.2
  refine Module.Projective.of_split toFree fromFree (LinearMap.ext fun x ↦ ?_)
  change fromFree (splitK x) = x
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | tmul p q =>
    rw [tensorRightSplitK_tmul, pairFinsuppTensorRight_eq_sum, map_finsuppSum]
    have hp : (sP p).sum (fun i r₁ ↦ r₁ • i) = p := by
      have h0 := hsP p
      rwa [Finsupp.linearCombination_apply] at h0
    have hq : (sQ q).sum (fun j r₂ ↦ r₂ • j) = q := by
      have h0 := hsQ q
      rwa [Finsupp.linearCombination_apply] at h0
    have hterm : ∀ (i : P) (r₁ : Λ₁ᵐᵒᵖ),
        fromFree ((sQ q).sum fun j r₂ ↦ Finsupp.single (i, j) (op (unop r₁ ⊗ₜ[K] unop r₂))) =
          (r₁ • i) ⊗ₜ[K] q := by
      intro i r₁
      rw [map_finsuppSum]
      have hinner : ∀ (j : Q) (r₂ : Λ₂ᵐᵒᵖ),
          fromFree (Finsupp.single (i, j) (op (unop r₁ ⊗ₜ[K] unop r₂))) =
            (r₁ • i) ⊗ₜ[K] (r₂ • j) := by
        intro j r₂
        simp only [fromFree, Finsupp.linearCombination_single]
        rw [moduleTensorRight_smul_tmul, op_unop, op_unop]
      rw [Finsupp.sum]
      simp only [hinner]
      rw [← TensorProduct.tmul_sum]
      exact congr_arg (fun y ↦ (r₁ • i) ⊗ₜ[K] y) hq
    rw [Finsupp.sum]
    simp only [hterm]
    rw [← TensorProduct.sum_tmul]
    exact congr_arg (fun x ↦ x ⊗ₜ[K] q) hp

/-- Wrapper equipping any right `A`-module `M` with its canonical `K`-vector space and scalar-tower
instances via `K →+* Aᵐᵒᵖ`. -/
structure KRightMod (K A : Type u) (M : Type v) where
  ofOrig ::
  /-- Underlying element of `M`. -/
  toOrig : M

lemma KRightMod.toOrig_injective {K A : Type u} {M : Type v} :
    Function.Injective (KRightMod.toOrig : KRightMod K A M → M) :=
  fun _ _ h ↦ congr_arg KRightMod.ofOrig h

instance instAddCommGroupKRightMod (K A : Type u) (M : Type v) [AddCommGroup M] :
    AddCommGroup (KRightMod K A M) where
  add x y := ⟨x.toOrig + y.toOrig⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toOrig⟩
  nsmul n x := ⟨n • x.toOrig⟩
  zsmul z x := ⟨z • x.toOrig⟩
  add_assoc x y z := congr_arg KRightMod.ofOrig (add_assoc x.toOrig y.toOrig z.toOrig)
  zero_add x := congr_arg KRightMod.ofOrig (zero_add x.toOrig)
  add_zero x := congr_arg KRightMod.ofOrig (add_zero x.toOrig)
  nsmul_zero x := congr_arg KRightMod.ofOrig (zero_nsmul x.toOrig)
  nsmul_succ n x := congr_arg KRightMod.ofOrig (succ_nsmul x.toOrig n)
  zsmul_zero' x := congr_arg KRightMod.ofOrig (zero_zsmul x.toOrig)
  zsmul_succ' n x := congr_arg KRightMod.ofOrig (SubNegMonoid.zsmul_succ' n x.toOrig)
  zsmul_neg' n x := congr_arg KRightMod.ofOrig (SubNegMonoid.zsmul_neg' n x.toOrig)
  neg_add_cancel x := congr_arg KRightMod.ofOrig (neg_add_cancel x.toOrig)
  add_comm x y := congr_arg KRightMod.ofOrig (add_comm x.toOrig y.toOrig)

instance instModuleOppKRightMod (K A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Module Aᵐᵒᵖ (KRightMod K A M) where
  smul r x := ⟨r • x.toOrig⟩
  one_smul x := congr_arg KRightMod.ofOrig (one_smul _ x.toOrig)
  mul_smul r s x := congr_arg KRightMod.ofOrig (mul_smul r s x.toOrig)
  smul_zero r := congr_arg KRightMod.ofOrig (smul_zero r)
  smul_add r x y := congr_arg KRightMod.ofOrig (smul_add r x.toOrig y.toOrig)
  add_smul r s x := congr_arg KRightMod.ofOrig (add_smul r s x.toOrig)
  zero_smul x := congr_arg KRightMod.ofOrig (zero_smul _ x.toOrig)

instance instModuleKKRightMod (K A : Type u) [Field K] [Ring A] [Algebra K A]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Module K (KRightMod K A M) :=
  Module.compHom (KRightMod K A M) (algebraMap K Aᵐᵒᵖ)

instance instIsScalarTowerKRightMod (K A : Type u) [Field K] [Ring A] [Algebra K A]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    IsScalarTower K Aᵐᵒᵖ (KRightMod K A M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Canonical `Aᵐᵒᵖ`-linear equivalence between `KRightMod K A M` and `M`. -/
def KRightMod.linearEquiv (K A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    KRightMod K A M ≃ₗ[Aᵐᵒᵖ] M where
  toFun := KRightMod.toOrig
  invFun := KRightMod.ofOrig
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFiniteKRightMod (K A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M] :
    Module.Finite Aᵐᵒᵖ (KRightMod K A M) :=
  Module.Finite.equiv (KRightMod.linearEquiv K A M).symm

instance instModuleProjectiveKRightMod (K A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M] :
    Module.Projective Aᵐᵒᵖ (KRightMod K A M) :=
  Module.Projective.of_equiv (KRightMod.linearEquiv K A M).symm

end TensorModule

/-! ### 2. Lemma 4.1(2)–(3): Direct Summands and `k`-Delooping Level of Tensor Products -/

section Lemma41Part23

/-- Every finite-dimensional algebra over a field is semiprimary. -/
lemma isSemiprimaryRing_of_finite_field (K : Type u) [Field K]
    (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A] :
    IsSemiprimaryRing A :=
  have hart : IsArtinian K A := isArtinian_of_fg_of_artinian'
  have hArt := isArtinian_of_tower K (S := A) hart
  have _ : IsArtinianRing A := ⟨hArt.apply⟩
  inferInstance

/-- The opposite algebra of a finite-dimensional algebra over a field is semiprimary. -/
lemma isSemiprimaryRing_op_of_finite_field (K : Type u) [Field K]
    (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A] :
    IsSemiprimaryRing Aᵐᵒᵖ :=
  (TauCeti.isSemiprimaryRing_mulOpposite_iff A).mpr (isSemiprimaryRing_of_finite_field K A)

/-- The opposite algebra of a finite-dimensional algebra over a field is Noetherian. -/
lemma isNoetherianRing_op_of_finite_field (K : Type u) [Field K]
    (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A] :
    IsNoetherianRing Aᵐᵒᵖ :=
  have _ : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have hart : IsArtinian K Aᵐᵒᵖ := isArtinian_of_fg_of_artinian'
  have hArt := isArtinian_of_tower K (S := Aᵐᵒᵖ) hart
  have _ : IsArtinianRing Aᵐᵒᵖ := ⟨hArt.apply⟩
  inferInstance

/-- Lemma 4.1(2) (left factor): if `M` is a direct summand of `M'` over `Λ₁ᵐᵒᵖ`, then `M ⊗[K] N`
is a direct summand of `M' ⊗[K] N` over `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`. -/
theorem isDirectSummand_tensorRight_left (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M : Type v} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {M' : Type*} [AddCommGroup M'] [Module Λ₁ᵐᵒᵖ M'] [Module K M'] [IsScalarTower K Λ₁ᵐᵒᵖ M']
    (N : Type w) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    (h : IsDirectSummand Λ₁ᵐᵒᵖ M M') :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M' ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M' N
    IsDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) (M' ⊗[K] N) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M' ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M' N
  rcases h with ⟨s, r, hsr⟩
  refine ⟨tensorRightMap K Λ₁ Λ₂ s LinearMap.id, tensorRightMap K Λ₁ Λ₂ r LinearMap.id, ?_⟩
  ext x
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul m n =>
    change r (s m) ⊗ₜ[K] n = m ⊗ₜ[K] n
    have hm : r (s m) = m := LinearMap.congr_fun hsr m
    rw [hm]

/-- Lemma 4.1(2) (right factor): if `N` is a direct summand of `N'` over `Λ₂ᵐᵒᵖ`, then `M ⊗[K] N`
is a direct summand of `M ⊗[K] N'` over `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`. -/
theorem isDirectSummand_tensorRight_right (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type v) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N : Type w} [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    {N' : Type*} [AddCommGroup N'] [Module Λ₂ᵐᵒᵖ N'] [Module K N'] [IsScalarTower K Λ₂ᵐᵒᵖ N']
    (h : IsDirectSummand Λ₂ᵐᵒᵖ N N') :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N') := moduleTensorRight K Λ₁ Λ₂ M N'
    IsDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) (M ⊗[K] N') := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M N
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N') := moduleTensorRight K Λ₁ Λ₂ M N'
  rcases h with ⟨s, r, hsr⟩
  refine ⟨tensorRightMap K Λ₁ Λ₂ LinearMap.id s, tensorRightMap K Λ₁ Λ₂ LinearMap.id r, ?_⟩
  ext x
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul m n =>
    change m ⊗ₜ[K] r (s n) = m ⊗ₜ[K] n
    have hn : r (s n) = n := LinearMap.congr_fun hsr n
    rw [hn]

private lemma isStableDirectSummand_tensorRight_left (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M : Type v} [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {M' : Type v} [AddCommGroup M'] [Module Λ₁ᵐᵒᵖ M'] [Module K M'] [IsScalarTower K Λ₁ᵐᵒᵖ M']
    (Q : Type u) [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    [Module.Finite Λ₂ᵐᵒᵖ Q] [Module.Projective Λ₂ᵐᵒᵖ Q]
    (h : IsStableDirectSummand Λ₁ᵐᵒᵖ M M') :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M' ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M' Q
    IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) (M' ⊗[K] Q) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M' ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M' Q
  rcases h with ⟨P, _, _, hP_fin, hP_proj, hd⟩
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ P ⊗[K] Q) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ P) Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ ((M' × KRightMod K Λ₁ P) ⊗[K] Q) :=
    moduleTensorRight K Λ₁ Λ₂ (M' × KRightMod K Λ₁ P) Q
  have hPQ_fin : Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ P ⊗[K] Q) :=
    moduleFinite_tensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ P) Q
  have hPQ_proj : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ P ⊗[K] Q) :=
    moduleProjective_tensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ P) Q
  have hd' : IsDirectSummand Λ₁ᵐᵒᵖ M (M' × KRightMod K Λ₁ P) :=
    hd.of_linearEquiv_right
      ((LinearEquiv.refl Λ₁ᵐᵒᵖ M').prodCongr (KRightMod.linearEquiv K Λ₁ P).symm)
  let eProd : ((M' × KRightMod K Λ₁ P) ⊗[K] Q) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
      ((M' ⊗[K] Q) × (KRightMod K Λ₁ P ⊗[K] Q)) :=
    let eK := TensorProduct.prodLeft K K M' (KRightMod K Λ₁ P) Q
    { toFun := eK
      invFun := eK.symm
      left_inv := eK.left_inv
      right_inv := eK.right_inv
      map_add' := eK.map_add
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        obtain ⟨t, rfl⟩ := MulOpposite.op_surjective r
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          induction x using TensorProduct.inductionOn with
          | tmul mp q =>
            rcases mp with ⟨m', p⟩
            rw [moduleTensorRight_smul_tmul K Λ₁ Λ₂ a b]
            change eK ((op a • m', op a • p) ⊗ₜ[K] (op b • q)) =
              (op (a ⊗ₜ[K] b) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • eK ((m', p) ⊗ₜ[K] q)
            simp only [eK, TensorProduct.prodLeft_tmul, Prod.smul_mk,
              moduleTensorRight_smul_tmul K Λ₁ Λ₂ a b]
          | add x₁ x₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [MulOpposite.op_add, add_smul, map_add, ih₁, ih₂, add_smul] }
  exact ⟨KRightMod K Λ₁ P ⊗[K] Q, inferInstance, inferInstance, hPQ_fin, hPQ_proj,
    (isDirectSummand_tensorRight_left K Λ₁ Λ₂ Q hd').of_linearEquiv_right eProd⟩

private lemma exact_zero_left_of_injective {R Z M₁ M₂ : Type*} [Ring R]
    [AddCommGroup Z] [Module R Z]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {f : M₁ →ₗ[R] M₂} (hf : Function.Injective f) :
    Function.Exact (0 : Z →ₗ[R] M₁) f := by
  intro x
  exact ⟨fun h ↦ ⟨0, by simp [hf (h.trans (map_zero f).symm)]⟩,
    fun h ↦ by obtain ⟨z, rfl⟩ := h; simp⟩

private lemma injective_of_exact_zero_left {R Z M₁ M₂ : Type*} [Ring R]
    [AddCommGroup Z] [Module R Z]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {f : M₁ →ₗ[R] M₂} (hex : Function.Exact (0 : Z →ₗ[R] M₁) f) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨z, rfl⟩ := (hex x).mp hx
  simp

lemma injective_tensorRightMap_left (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    {M₁ : Type v} [AddCommGroup M₁] [Module Λ₁ᵐᵒᵖ M₁] [Module K M₁] [IsScalarTower K Λ₁ᵐᵒᵖ M₁]
    {M₂ : Type*} [AddCommGroup M₂] [Module Λ₁ᵐᵒᵖ M₂] [Module K M₂] [IsScalarTower K Λ₁ᵐᵒᵖ M₂]
    (N : Type w) [AddCommGroup N] [Module Λ₂ᵐᵒᵖ N] [Module K N] [IsScalarTower K Λ₂ᵐᵒᵖ N]
    {f : M₁ →ₗ[Λ₁ᵐᵒᵖ] M₂} (hf : Function.Injective f) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₁ ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M₁ N
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₂ ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M₂ N
    Function.Injective (tensorRightMap K Λ₁ Λ₂ f (LinearMap.id : N →ₗ[Λ₂ᵐᵒᵖ] N)) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₁ ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M₁ N
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M₂ ⊗[K] N) := moduleTensorRight K Λ₁ Λ₂ M₂ N
  have hexN : Function.Exact ((0 : PUnit.{1} →ₗ[K] M₁).rTensor N)
      ((f.restrictScalars K).rTensor N) :=
    Module.Flat.rTensor_exact N (exact_zero_left_of_injective hf)
  rw [LinearMap.rTensor_zero N] at hexN
  exact injective_of_exact_zero_left hexN

lemma injective_tensorRightMap_right (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (M : Type v) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    {N₁ : Type w} [AddCommGroup N₁] [Module Λ₂ᵐᵒᵖ N₁] [Module K N₁] [IsScalarTower K Λ₂ᵐᵒᵖ N₁]
    {N₂ : Type*} [AddCommGroup N₂] [Module Λ₂ᵐᵒᵖ N₂] [Module K N₂] [IsScalarTower K Λ₂ᵐᵒᵖ N₂]
    {g : N₁ →ₗ[Λ₂ᵐᵒᵖ] N₂} (hg : Function.Injective g) :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N₁) := moduleTensorRight K Λ₁ Λ₂ M N₁
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N₂) := moduleTensorRight K Λ₁ Λ₂ M N₂
    Function.Injective (tensorRightMap K Λ₁ Λ₂ (LinearMap.id : M →ₗ[Λ₁ᵐᵒᵖ] M) g) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N₁) := moduleTensorRight K Λ₁ Λ₂ M N₁
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] N₂) := moduleTensorRight K Λ₁ Λ₂ M N₂
  have hexK : Function.Exact (0 : (M ⊗[K] PUnit.{1}) →ₗ[K] (M ⊗[K] N₁))
      ((g.restrictScalars K).lTensor M) := by
    rw [← LinearMap.lTensor_zero M]
    exact Module.Flat.lTensor_exact M (exact_zero_left_of_injective (R := K) hg)
  exact injective_of_exact_zero_left (R := K) hexK

private lemma isStableDirectSummand_map_syzygy1 {S : Type u} [Ring S] [IsSemiprimaryRing S]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (h : IsStableDirectSummand S M N) :
    IsStableDirectSummand S (syzygy1 S M) (syzygy1 S N) := by
  rcases h with ⟨P, _, _, hP_fin, hP_proj, hsum⟩
  rcases hsum.exists_prod_linearEquiv with ⟨K, ⟨eK⟩⟩
  obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S eK
  obtain ⟨eprodMK⟩ := syzygy1_prod_nonempty_linearEquiv S M K
  obtain ⟨eprod⟩ := syzygy1_prod_nonempty_linearEquiv S N P
  have hsum' : IsStableDirectSummand S (syzygy1 S M) (syzygy1 S N × syzygy1 S P) :=
    ((IsDirectSummand.inl_prod S (syzygy1 S M) (syzygy1 S K)).of_linearEquiv_right
      (eprodMK.symm.trans (e1.symm.trans eprod))).isStableDirectSummand
  have hPcov_fin : Module.Finite S (projCoverMod S P) := instModuleFiniteProjCoverMod S P
  have hsyzP_ds : IsDirectSummand S (syzygy1 S P) (projCoverMod S P) := by
    have hcov_top : LinearMap.range (projCoverMap S P) = ⊤ :=
      LinearMap.range_eq_top.mpr (isProjectiveCover_projCoverMap S P).surjective
    obtain ⟨sec, hsec⟩ := @LinearMap.exists_rightInverse_of_surjective
      (M := projCoverMod S P) (P := P) _ _ _ _ _ _ hP_proj (projCoverMap S P) hcov_top
    let r : projCoverMod S P →ₗ[S] syzygy1 S P :=
      (LinearMap.id - sec.comp (projCoverMap S P)).codRestrict
        (LinearMap.ker (projCoverMap S P)) fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          map_sub]
        have hsec_apply : projCoverMap S P (sec (projCoverMap S P x)) = projCoverMap S P x :=
          LinearMap.congr_fun hsec ((projCoverMap S P) x)
        rw [hsec_apply, sub_self]
    refine ⟨syzygy1Subtype S P, r, ?_⟩
    ext x
    apply Subtype.ext
    change x.1 - sec ((projCoverMap S P) x.1) = x.1
    rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero]
  have hsyzP_proj : Module.Projective S (syzygy1 S P) := by
    obtain ⟨K', ⟨eK'⟩⟩ := hsyzP_ds.exists_prod_linearEquiv
    have _ : Module.Projective S (syzygy1 S P × K') := Module.Projective.of_equiv eK'
    exact Module.Projective.of_split (LinearMap.inl S (syzygy1 S P) K')
      (LinearMap.fst S (syzygy1 S P) K') rfl
  have hsyzP_fin : Module.Finite S (syzygy1 S P) := by
    obtain ⟨K', ⟨eK'⟩⟩ := hsyzP_ds.exists_prod_linearEquiv
    have _ : Module.Finite S (syzygy1 S P × K') := Module.Finite.equiv eK'
    exact Module.Finite.of_surjective (LinearMap.fst S (syzygy1 S P) K') Prod.fst_surjective
  have hsyzP_st : IsStableDirectSummand S (syzygy1 S P) (PUnit.{u + 1}) :=
    IsStableDirectSummand.of_projective S (syzygy1 S P) (PUnit.{u + 1})
  rcases hsum' with ⟨Q₁, _, _, hQ₁_fin, hQ₁_proj, hd1⟩
  rcases hsyzP_st with ⟨Q₂, _, _, hQ₂_fin, hQ₂_proj, hd2⟩
  have hQ₂Q₁_fin : Module.Finite S (Q₂ × Q₁) := by
    obtain ⟨d₁, f₁, hf₁⟩ := @Module.Finite.exists_fin' S Q₁ _ _ _ hQ₁_fin
    obtain ⟨d₂, f₂, hf₂⟩ := @Module.Finite.exists_fin' S Q₂ _ _ _ hQ₂_fin
    let g : (Fin (d₂ + d₁) → S) →ₗ[S] Q₂ × Q₁ :=
      (f₂.comp (LinearMap.funLeft S S (Fin.castAdd d₁))).prod
        (f₁.comp (LinearMap.funLeft S S (Fin.natAdd d₂)))
    refine Module.Finite.of_surjective g fun ⟨q₂, q₁⟩ ↦ ?_
    obtain ⟨v₂, rfl⟩ := hf₂ q₂
    obtain ⟨v₁, rfl⟩ := hf₁ q₁
    refine ⟨Fin.append v₂ v₁, Prod.ext ?_ ?_⟩
    · change f₂ (Fin.append v₂ v₁ ∘ Fin.castAdd d₁) = f₂ v₂
      congr 1; ext i; exact Fin.append_left v₂ v₁ i
    · change f₁ (Fin.append v₂ v₁ ∘ Fin.natAdd d₂) = f₁ v₁
      congr 1; ext i; exact Fin.append_right v₂ v₁ i
  refine ⟨Q₂ × Q₁, inferInstance, inferInstance, hQ₂Q₁_fin, inferInstance, ?_⟩
  have hstep1 : IsDirectSummand S ((syzygy1 S N × syzygy1 S P) × Q₁)
      ((syzygy1 S N × (PUnit.{u + 1} × Q₂)) × Q₁) :=
    ((IsDirectSummand.refl S (syzygy1 S N)).prodMap hd2).prodMap (IsDirectSummand.refl S Q₁)
  let eShuffle : ((syzygy1 S N × (PUnit.{u + 1} × Q₂)) × Q₁) ≃ₗ[S]
      (syzygy1 S N × (Q₂ × Q₁)) :=
    { toFun := fun x ↦ (x.1.1, (x.1.2.2, x.2))
      invFun := fun y ↦ ((y.1, (PUnit.unit, y.2.1)), y.2.2)
      left_inv := fun ⟨⟨a, ⟨⟨⟩, b⟩⟩, c⟩ ↦ rfl
      right_inv := fun ⟨a, ⟨b, c⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (hd1.trans hstep1).of_linearEquiv_right eShuffle

private lemma syzygy_tensorRight_projective_stable_iff (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (Q : Type u) [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    [Module.Finite Λ₂ᵐᵒᵖ Q] [Module.Projective Λ₂ᵐᵒᵖ Q] :
    have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr
        (isSemiprimaryRing_of_finite_field K Λ₁)
    have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
        (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M]
      [IsScalarTower K Λ₁ᵐᵒᵖ M] [Module.Finite Λ₁ᵐᵒᵖ M],
      let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
      let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M) ⊗[K] Q) :=
        moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M)) Q
      IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        (syzygy (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ n (M ⊗[K] Q))
        (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M) ⊗[K] Q) ∧
      IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M) ⊗[K] Q)
        (syzygy (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ n (M ⊗[K] Q)) := by
  have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr (isSemiprimaryRing_of_finite_field K Λ₁)
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
      (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
  have _ : IsNoetherianRing Λ₁ᵐᵒᵖ := isNoetherianRing_op_of_finite_field K Λ₁
  intro _ _ n
  induction n with
  | zero =>
    intro M _ _ _ _ _
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ 0 M) ⊗[K] Q) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ 0 M)) Q
    let e0 : KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ 0 M) ≃ₗ[Λ₁ᵐᵒᵖ] M :=
      (KRightMod.linearEquiv K Λ₁ (syzygy Λ₁ᵐᵒᵖ 0 M)).trans (syzygyZeroEquiv Λ₁ᵐᵒᵖ M)
    let e0Q : (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ 0 M) ⊗[K] Q) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (M ⊗[K] Q) :=
      { toFun := tensorRightMap K Λ₁ Λ₂ e0.toLinearMap LinearMap.id
        invFun := tensorRightMap K Λ₁ Λ₂ e0.symm.toLinearMap LinearMap.id
        left_inv := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | tmul z q => simp [tensorRightMap]
        right_inv := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | tmul m q => simp [tensorRightMap]
        map_add' := map_add _
        map_smul' := (tensorRightMap K Λ₁ Λ₂ e0.toLinearMap LinearMap.id).map_smul }
    let eTot : syzygy (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ 0 (M ⊗[K] Q) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
        (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ 0 M) ⊗[K] Q) :=
      (syzygyZeroEquiv (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q)).trans e0Q.symm
    exact ⟨(IsDirectSummand.refl _ _).of_linearEquiv_left eTot |>.isStableDirectSummand,
      (IsDirectSummand.refl _ _).of_linearEquiv_left eTot.symm |>.isStableDirectSummand⟩
  | succ n ih =>
    intro M _ _ _ _ _
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + 1) M) ⊗[K] Q) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + 1) M)) Q
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M) ⊗[K] Q) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M)) Q
    let X := syzygy Λ₁ᵐᵒᵖ n M
    have hX_fin : Module.Finite Λ₁ᵐᵒᵖ X := moduleFinite_syzygy Λ₁ᵐᵒᵖ n M
    let P := projCoverMod Λ₁ᵐᵒᵖ X
    have hP_fin : Module.Finite Λ₁ᵐᵒᵖ P := inferInstance
    have hP_proj : Module.Projective Λ₁ᵐᵒᵖ P := inferInstance
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ P ⊗[K] Q) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ P) Q
    have hPQ_fin : Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ P ⊗[K] Q) :=
      moduleFinite_tensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ P) Q
    have hPQ_proj : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ P ⊗[K] Q) :=
      moduleProjective_tensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ P) Q
    let π : KRightMod K Λ₁ P →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ X :=
      (KRightMod.linearEquiv K Λ₁ X).symm.toLinearMap ∘ₗ
        (projCoverMap Λ₁ᵐᵒᵖ X) ∘ₗ (KRightMod.linearEquiv K Λ₁ P).toLinearMap
    have hπ_surj : Function.Surjective π :=
      (KRightMod.linearEquiv K Λ₁ X).symm.surjective.comp
        ((isProjectiveCover_projCoverMap Λ₁ᵐᵒᵖ X).surjective.comp
          (KRightMod.linearEquiv K Λ₁ P).surjective)
    let ι : KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) →ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ P :=
      (KRightMod.linearEquiv K Λ₁ P).symm.toLinearMap ∘ₗ
        (LinearMap.ker (projCoverMap Λ₁ᵐᵒᵖ X)).subtype ∘ₗ
        (KRightMod.linearEquiv K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X)).toLinearMap
    have hι_inj : Function.Injective ι :=
      (KRightMod.linearEquiv K Λ₁ P).symm.injective.comp
        (Subtype.val_injective.comp (KRightMod.linearEquiv K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X)).injective)
    have hex_X : Function.Exact (ι.restrictScalars K) (π.restrictScalars K) := by
      intro p
      simp only [LinearMap.coe_restrictScalars, ι, π,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · intro hp
        have hp' : projCoverMap Λ₁ᵐᵒᵖ X (KRightMod.toOrig p) = 0 :=
          (KRightMod.linearEquiv K Λ₁ X).symm.injective (hp.trans (map_zero _).symm)
        refine ⟨⟨⟨KRightMod.toOrig p, LinearMap.mem_ker.mpr hp'⟩⟩, rfl⟩
      · rintro ⟨z, hz⟩
        rw [← hz]
        change (KRightMod.linearEquiv K Λ₁ X).symm
          (projCoverMap Λ₁ᵐᵒᵖ X (((KRightMod.linearEquiv K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X)) z).1)) = 0
        rw [LinearMap.mem_ker.mp ((KRightMod.linearEquiv K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X)) z).2, map_zero]
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) ⊗[K] Q) :=
      moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X)) Q
    let πQ : (KRightMod K Λ₁ P ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
        (KRightMod K Λ₁ X ⊗[K] Q) :=
      tensorRightMap K Λ₁ Λ₂ π LinearMap.id
    let ιQ : (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
        (KRightMod K Λ₁ P ⊗[K] Q) :=
      tensorRightMap K Λ₁ Λ₂ ι LinearMap.id
    have hπQ_surj : Function.Surjective πQ := by
      intro y
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ =>
        obtain ⟨z₁, rfl⟩ := ih₁
        obtain ⟨z₂, rfl⟩ := ih₂
        exact ⟨z₁ + z₂, map_add _ _ _⟩
      | tmul x q =>
        obtain ⟨p, rfl⟩ := hπ_surj x
        exact ⟨p ⊗ₜ[K] q, TensorProduct.map_tmul _ _ p q⟩
    have hex_XQ : Function.Exact ιQ πQ :=
      Module.Flat.rTensor_exact Q hex_X
    have hιQ_inj : Function.Injective ιQ :=
      injective_tensorRightMap_left K Λ₁ Λ₂ Q hι_inj
    let eKer : (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) ⊗[K] Q) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
        LinearMap.ker πQ :=
      LinearEquiv.ofBijective
        (ιQ.codRestrict (LinearMap.ker πQ) fun z ↦
          LinearMap.mem_ker.mpr (hex_XQ.apply_apply_eq_zero z))
        ⟨fun z₁ z₂ h ↦ hιQ_inj (congr_arg Subtype.val h), fun ⟨w, hw⟩ ↦ by
          obtain ⟨z, rfl⟩ := (hex_XQ w).mp (LinearMap.mem_ker.mp hw)
          exact ⟨z, rfl⟩⟩
    have h1_step :=
      syzygy1_isDirectSummand_ker_of_projective_surjective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ hπQ_surj
    have h2_st : IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (LinearMap.ker πQ)
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q)) := by
      have hcov := isProjectiveCover_projCoverMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q)
      obtain ⟨h, hcomp, hsurj⟩ := hcov.exists_surjective hπQ_surj
      obtain ⟨s_h, hs_h⟩ := Module.projective_lifting_property h LinearMap.id hsurj
      let s_1 : LinearMap.ker πQ →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
          syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q) :=
        (h.comp (LinearMap.ker πQ).subtype).codRestrict
          (LinearMap.ker (projCoverMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q))) fun x ↦ by
          rw [LinearMap.mem_ker]
          change (projCoverMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q) ∘ₗ h) x.1 = 0
          rw [hcomp]
          exact LinearMap.mem_ker.mp x.2
      let s_2 : LinearMap.ker πQ →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (KRightMod K Λ₁ P ⊗[K] Q) :=
        (LinearMap.ker πQ).subtype - s_h.comp (h.comp (LinearMap.ker πQ).subtype)
      let r_1 : syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
          LinearMap.ker πQ :=
        (s_h.comp (syzygy1Subtype (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q))).codRestrict
          (LinearMap.ker πQ) fun y ↦ by
          rw [LinearMap.mem_ker]
          have hhs : h (s_h y.1) = y.1 := LinearMap.congr_fun hs_h y.1
          have hy : (projCoverMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q)) y.1 = 0 :=
            LinearMap.mem_ker.mp y.2
          have heq : πQ (s_h y.1) =
              (projCoverMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q) ∘ₗ h) (s_h y.1) := by
            rw [hcomp]
          change πQ (s_h y.1) = 0
          rw [heq, LinearMap.comp_apply, hhs, hy]
      let r_2 : (KRightMod K Λ₁ P ⊗[K] Q) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] LinearMap.ker πQ :=
        (LinearMap.id - s_h.comp h).codRestrict (LinearMap.ker πQ) fun p ↦ by
          rw [LinearMap.mem_ker]
          have hhs : h (s_h (h p)) = h p := LinearMap.congr_fun hs_h (h p)
          have heq : πQ (p - s_h (h p)) =
              (projCoverMap (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q) ∘ₗ h) (p - s_h (h p)) := by
            rw [hcomp]
          change πQ (p - s_h (h p)) = 0
          rw [heq, LinearMap.comp_apply, map_sub, hhs, sub_self, map_zero]
      refine ⟨KRightMod K Λ₁ P ⊗[K] Q, inferInstance, inferInstance, hPQ_fin, hPQ_proj,
        s_1.prod s_2, r_1.coprod r_2, ?_⟩
      ext x
      have h2 : h (x.1 - s_h (h x.1)) = 0 := by
        have hhs2 : h (s_h (h x.1)) = h x.1 := LinearMap.congr_fun hs_h (h x.1)
        rw [map_sub, hhs2, sub_self]
      change s_h (h x.1) + ((x.1 - s_h (h x.1)) - s_h (h (x.1 - s_h (h x.1)))) = x.1
      rw [h2, map_zero, sub_zero, add_sub_cancel]
    have h1_ker : IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q))
        (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) ⊗[K] Q) :=
      h1_step.isStableDirectSummand.of_linearEquiv_right eKer.symm
    have h2_ker : IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) ⊗[K] Q)
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q)) :=
      IsStableDirectSummand.of_linearEquiv_left eKer h2_st
    obtain ⟨ih1, ih2⟩ := ih M
    have h1_ih : IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (syzygy (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ n (M ⊗[K] Q)))
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q)) :=
      isStableDirectSummand_map_syzygy1 ih1
    have h2_ih : IsStableDirectSummand (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] Q))
        (syzygy1 (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (syzygy (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ n (M ⊗[K] Q))) :=
      isStableDirectSummand_map_syzygy1 ih2
    let eSuccΛ := syzygySuccEquiv (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ n (M ⊗[K] Q)
    let eSucc₁ : KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + 1) M) ≃ₗ[Λ₁ᵐᵒᵖ]
        KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) :=
      (KRightMod.linearEquiv K Λ₁ _).trans
        ((syzygySuccEquiv Λ₁ᵐᵒᵖ n M).trans (KRightMod.linearEquiv K Λ₁ _).symm)
    have heS_left : ∀ z, eSucc₁.symm (eSucc₁ z) = z := eSucc₁.symm_apply_apply
    have heS_right : ∀ z, eSucc₁ (eSucc₁.symm z) = z := eSucc₁.apply_symm_apply
    let eSucc₁Q : (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + 1) M) ⊗[K] Q) ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
        (KRightMod K Λ₁ (syzygy1 Λ₁ᵐᵒᵖ X) ⊗[K] Q) :=
      { toFun := tensorRightMap K Λ₁ Λ₂ eSucc₁.toLinearMap LinearMap.id
        invFun := tensorRightMap K Λ₁ Λ₂ eSucc₁.symm.toLinearMap LinearMap.id
        left_inv := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | tmul z q =>
            exact congr_arg (· ⊗ₜ[K] q) (heS_left z)
        right_inv := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | tmul z q =>
            exact congr_arg (· ⊗ₜ[K] q) (heS_right z)
        map_add' := map_add _
        map_smul' := (tensorRightMap K Λ₁ Λ₂ eSucc₁.toLinearMap LinearMap.id).map_smul }
    exact ⟨IsStableDirectSummand.of_linearEquiv_left eSuccΛ
        ((h1_ih.trans h1_ker).of_linearEquiv_right eSucc₁Q.symm),
      IsStableDirectSummand.of_linearEquiv_left eSucc₁Q
        ((h2_ker.trans h2_ih).of_linearEquiv_right eSuccΛ.symm)⟩

/-- Lemma 4.1(3) (`lem:tensor product`): if `Q ∈ mod Λ₂` is projective, then
`k-dell_{Λ₁ ⊗[K] Λ₂} (M ⊗[K] Q) ≤ k-dell_{Λ₁} M` for all `M ∈ mod Λ₁`. -/
theorem kdellMod_tensor_projective_le (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (k : ℕ)
    (M : Type u) [AddCommGroup M] [Module Λ₁ᵐᵒᵖ M] [Module K M] [IsScalarTower K Λ₁ᵐᵒᵖ M]
    [Module.Finite Λ₁ᵐᵒᵖ M]
    (Q : Type u) [AddCommGroup Q] [Module Λ₂ᵐᵒᵖ Q] [Module K Q] [IsScalarTower K Λ₂ᵐᵒᵖ Q]
    [Module.Finite Λ₂ᵐᵒᵖ Q] [Module.Projective Λ₂ᵐᵒᵖ Q] :
    have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr
        (isSemiprimaryRing_of_finite_field K Λ₁)
    have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
        (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
    kdellMod (Λ₁ ⊗[K] Λ₂) k (M ⊗[K] Q) ≤ kdellMod Λ₁ k M := by
  have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr (isSemiprimaryRing_of_finite_field K Λ₁)
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
      (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
  intro _ _
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (M ⊗[K] Q) := moduleTensorRight K Λ₁ Λ₂ M Q
  refine le_sInf ?_
  rintro x ⟨n, rfl, M', _, _, hM'_fin, hsum⟩
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M' ⊗[K] Q) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M') Q
  have hM'Q_fin : Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ M' ⊗[K] Q) :=
    moduleFinite_tensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ M') Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M) ⊗[K] Q) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M)) Q
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
      (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + k) (KRightMod K Λ₁ M')) ⊗[K] Q) :=
    moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + k) (KRightMod K Λ₁ M'))) Q
  obtain ⟨eSyzM'⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Λ₁ᵐᵒᵖ (n + k)
    (KRightMod.linearEquiv K Λ₁ M')
  have hsumK : IsStableDirectSummand Λ₁ᵐᵒᵖ
      (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ n M))
      (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ (n + k) (KRightMod K Λ₁ M'))) :=
    IsStableDirectSummand.of_linearEquiv_left (KRightMod.linearEquiv K Λ₁ _)
      ((hsum.of_linearEquiv_right eSyzM'.symm).of_linearEquiv_right
        (KRightMod.linearEquiv K Λ₁ _).symm)
  obtain ⟨hleft, _⟩ := syzygy_tensorRight_projective_stable_iff K Λ₁ Λ₂ Q n M
  obtain ⟨_, hright⟩ :=
    syzygy_tensorRight_projective_stable_iff K Λ₁ Λ₂ Q (n + k) (KRightMod K Λ₁ M')
  have hmid := isStableDirectSummand_tensorRight_left K Λ₁ Λ₂ Q hsumK
  exact kdellMod_le_of_exists (Λ₁ ⊗[K] Λ₂) (KRightMod K Λ₁ M' ⊗[K] Q)
    ((hleft.trans hmid).trans hright)

end Lemma41Part23

end Papers.arxiv_2406_00253
