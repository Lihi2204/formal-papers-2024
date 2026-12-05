module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Periodic cohomology",
   arXiv:2401.03355, https://arxiv.org/abs/2401.03355v1, DOI:
   https://doi.org/10.4310/HHA.2008.v10.n2.a6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.KrullSchmidt.StableRangeTwo
public import TauCeti.RepresentationTheory.Rep.Trivial

import PaperLib.RingTheory.KrullSchmidt.PowerCancellation
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Flat.TorsionFree
import Papers.arxiv_2401_03355.CohomologicalPeriod

/-!
# Stably Free Resolutions over Finite Groups

This module formalizes Proposition 3.1 and Theorem A of Wajid Mannan's paper
*Periodic cohomology* (`arXiv:2401.03355v1`, *Homology, Homotopy and Applications* 10(2), 2008,
135–137):

1. **Proposition 3.1 (`proposition_3_1`)**: every finitely generated stably free module over
   `MonoidAlgebra ℤ G` (for a finite group `G`) of `ℤ[G]`-rank greater than `1` is free.
2. **Theorem A (`theorem_A`)**: if `G` is a finite group and
   `⋯ → S₂ →[d₁] S₁ →[d₀] S₀ →[ε] ℤ → 0`
   is a finitely generated stably free resolution of the trivial module `ℤ` over `ℤ[G]`, then
   `S₁` and `S₂` are free `ℤ[G]`-modules.

## Main declarations

- `Papers.arxiv_2401_03355.proposition_3_1`,
  `Papers.arxiv_2401_03355.proposition_3_1_of_rank_gt_one`:
  Proposition 3.1 on freeness of finitely generated stably free `ℤ[G]`-modules of rank `> 1`.
- `Papers.arxiv_2401_03355.theorem_A`:
  Theorem A on freeness of `S₁` and `S₂` in any finitely generated stably free resolution of `ℤ`
  over `ℤ[G]`.

## Source correspondence

In `main.tex` (Section 1 *Introduction* and Section 3
*Stably free resolutions*):

* Proposition 3.1 (lines 183–187): `proposition_3_1`, `proposition_3_1_of_rank_gt_one`.
* Theorem A (lines 109–116 and proof on lines 190–226): `theorem_A`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Rep TensorProduct

namespace Papers.arxiv_2401_03355

section Proposition31

/-- **Proposition 3.1** (Mannan, *Periodic cohomology*, §3): any finitely generated stably free
module `M` over `MonoidAlgebra ℤ G` (for a finite group `G`) of `ℤ[G]`-rank greater than `1`
(equivalently `Nat.card G < Module.finrank ℤ M`) is free over `MonoidAlgebra ℤ G`. -/
theorem proposition_3_1 {G : Type*} [Group G] [Finite G]
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [Module.Finite (MonoidAlgebra ℤ G) M] [Module.IsStablyFree (MonoidAlgebra ℤ G) M]
    (hrank : Nat.card G < Module.finrank ℤ M) :
    Module.Free (MonoidAlgebra ℤ G) M :=
  Module.free_of_isStablyFree_monoidAlgebra_int_of_card_lt_finrank hrank

/-- Stable-rank formulation of **Proposition 3.1**: if `1 < r` and
`(M × (Fin m → ℤ[G])) ≃ₗ[ℤ[G]] (Fin (m + r) → ℤ[G])`, then `M` is free over `ℤ[G]`. -/
theorem proposition_3_1_of_rank_gt_one {G : Type*} [Group G] [Finite G]
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    {m r : ℕ} (hr : 1 < r)
    (e : (M × (Fin m → MonoidAlgebra ℤ G)) ≃ₗ[MonoidAlgebra ℤ G]
      (Fin (m + r) → MonoidAlgebra ℤ G)) :
    Module.Free (MonoidAlgebra ℤ G) M :=
  Module.free_of_prod_fin_equiv_of_hasStableRangeTwo (by omega : 2 ≤ r) e

end Proposition31

section RationalExtension

private def groupActionEnd (G : Type*) [Group G] (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] : G →* Module.End ℤ M where
  toFun g :=
    { toFun := fun m ↦ (MonoidAlgebra.single g (1 : ℤ)) • m
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun z m ↦ by
        simp only [RingHom.id_apply]
        exact smul_comm (MonoidAlgebra.single g (1 : ℤ)) z m }
  map_one' := by
    ext m
    change MonoidAlgebra.single (1 : G) (1 : ℤ) • m = m
    rw [← MonoidAlgebra.of_apply, map_one, one_smul]
  map_mul' g₁ g₂ := by
    ext m
    change MonoidAlgebra.single (g₁ * g₂) (1 : ℤ) • m =
      MonoidAlgebra.single g₁ (1 : ℤ) • (MonoidAlgebra.single g₂ (1 : ℤ) • m)
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

private def ratTensorGroupActionEnd (G : Type*) [Group G] (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] : G →* Module.End ℚ (ℚ ⊗[ℤ] M) where
  toFun g := LinearMap.baseChange ℚ (groupActionEnd G M g)
  map_one' := LinearMap.ext fun x ↦ by
    rw [map_one]
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ by
    rw [map_mul]
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]

@[instance_reducible]
private def ratTensorModule (G : Type*) [Group G] (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] M) :=
  Module.compHom (ℚ ⊗[ℤ] M)
    (MonoidAlgebra.lift ℚ (Module.End ℚ (ℚ ⊗[ℤ] M)) G (ratTensorGroupActionEnd G M)).toRingHom

private lemma ratTensor_single_tmul {G : Type*} [Group G] {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) (q r : ℚ) (m : M) :
    let := ratTensorModule G M
    (MonoidAlgebra.single g q) • (r ⊗ₜ[ℤ] m) =
      (q * r) ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • m) := by
  let := ratTensorModule G M
  let φ : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] M) :=
    MonoidAlgebra.lift ℚ (Module.End ℚ (ℚ ⊗[ℤ] M)) G (ratTensorGroupActionEnd G M)
  change φ (MonoidAlgebra.single g q) (r ⊗ₜ[ℤ] m) = _
  dsimp [φ]
  rw [MonoidAlgebra.lift_single]
  simp [ratTensorGroupActionEnd, groupActionEnd, TensorProduct.smul_tmul', smul_eq_mul]

private lemma ratTensor_smul_smul {G : Type*} [Group G] (X : Type*)
    [AddCommGroup X] [Module (MonoidAlgebra ℤ G) X]
    (q : ℚ) (a : MonoidAlgebra ℚ G) (z : ℚ ⊗[ℤ] X) :
    let := ratTensorModule G X
    (q • a) • z = q • (a • z) := by
  let := ratTensorModule G X
  let φ : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End ℚ (ℚ ⊗[ℤ] X) :=
    MonoidAlgebra.lift ℚ (Module.End ℚ (ℚ ⊗[ℤ] X)) G (ratTensorGroupActionEnd G X)
  change φ (q • a) z = q • (φ a z)
  rw [map_smul]
  rfl

private def ratTensorLinearMap {G : Type*} [Group G] {M N : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N]
    (f : M →ₗ[MonoidAlgebra ℤ G] N) :
    let := ratTensorModule G M
    let := ratTensorModule G N
    (ℚ ⊗[ℤ] M) →ₗ[MonoidAlgebra ℚ G] (ℚ ⊗[ℤ] N) := by
  let := ratTensorModule G M
  let := ratTensorModule G N
  refine
    { toFun := LinearMap.lTensor ℚ (f.restrictScalars ℤ)
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun a x ↦ ?_ }
  simp only [RingHom.id_apply]
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply]
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      have h1 : (MonoidAlgebra.single g (1 : ℚ)) • (r ⊗ₜ[ℤ] m) =
          r ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • m) := by
        simpa using ratTensor_single_tmul g (1 : ℚ) r m
      have h2 : (MonoidAlgebra.single g (1 : ℚ)) • (r ⊗ₜ[ℤ] f m) =
          r ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • f m) := by
        simpa using ratTensor_single_tmul g (1 : ℚ) r (f m)
      simp only [LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars, h1, h2, map_smul]
    | add x y hx hy => simp [smul_add, hx, hy]
  | add a b ha hb => simp [add_smul, ha, hb]
  | smul q a ha =>
    have hq : ∀ u : ℚ ⊗[ℤ] M,
        (LinearMap.lTensor ℚ (f.restrictScalars ℤ)) (q • u) =
          q • (LinearMap.lTensor ℚ (f.restrictScalars ℤ)) u := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul r m => simp [TensorProduct.smul_tmul']
      | add u₁ u₂ hu₁ hu₂ => rw [smul_add, map_add, map_add, smul_add, hu₁, hu₂]
    rw [ratTensor_smul_smul M, hq (a • x), ha, ratTensor_smul_smul N]

private def ratTensorLinearEquiv {G : Type*} [Group G] {M N : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N]
    (e : M ≃ₗ[MonoidAlgebra ℤ G] N) :
    let := ratTensorModule G M
    let := ratTensorModule G N
    (ℚ ⊗[ℤ] M) ≃ₗ[MonoidAlgebra ℚ G] (ℚ ⊗[ℤ] N) := by
  let := ratTensorModule G M
  let := ratTensorModule G N
  exact LinearEquiv.ofLinearMap
    (ratTensorLinearMap e.toLinearMap)
    (ratTensorLinearMap e.symm.toLinearMap)
    (LinearMap.ext fun x ↦ by
      change (ratTensorLinearMap e.toLinearMap) ((ratTensorLinearMap e.symm.toLinearMap) x) = x
      induction x using TensorProduct.inductionOn with
      | tmul r m =>
        change LinearMap.lTensor ℚ (e.toLinearMap.restrictScalars ℤ)
          (LinearMap.lTensor ℚ (e.symm.toLinearMap.restrictScalars ℤ) (r ⊗ₜ[ℤ] m)) = r ⊗ₜ[ℤ] m
        simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy])
    (LinearMap.ext fun x ↦ by
      change (ratTensorLinearMap e.symm.toLinearMap) ((ratTensorLinearMap e.toLinearMap) x) = x
      induction x using TensorProduct.inductionOn with
      | tmul r m =>
        change LinearMap.lTensor ℚ (e.symm.toLinearMap.restrictScalars ℤ)
          (LinearMap.lTensor ℚ (e.toLinearMap.restrictScalars ℤ) (r ⊗ₜ[ℤ] m)) = r ⊗ₜ[ℤ] m
        simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy])

private def ratTensorProdEquiv {G : Type*} [Group G] (M N : Type*)
    [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N] :
    let := ratTensorModule G (M × N)
    let := ratTensorModule G M
    let := ratTensorModule G N
    (ℚ ⊗[ℤ] (M × N)) ≃ₗ[MonoidAlgebra ℚ G] ((ℚ ⊗[ℤ] M) × (ℚ ⊗[ℤ] N)) := by
  let := ratTensorModule G (M × N)
  let := ratTensorModule G M
  let := ratTensorModule G N
  let toℚ : (ℚ ⊗[ℤ] (M × N)) →ₗ[ℚ] ((ℚ ⊗[ℤ] M) × (ℚ ⊗[ℤ] N)) :=
    LinearMap.prod
      (LinearMap.baseChange ℚ (LinearMap.fst ℤ M N))
      (LinearMap.baseChange ℚ (LinearMap.snd ℤ M N))
  let invℚ : ((ℚ ⊗[ℤ] M) × (ℚ ⊗[ℤ] N)) →ₗ[ℚ] (ℚ ⊗[ℤ] (M × N)) :=
    (LinearMap.baseChange ℚ (LinearMap.inl ℤ M N)).coprod
      (LinearMap.baseChange ℚ (LinearMap.inr ℤ M N))
  have h11 : ∀ x : ℚ ⊗[ℤ] M,
      LinearMap.baseChange ℚ (LinearMap.fst ℤ M N)
        (LinearMap.baseChange ℚ (LinearMap.inl ℤ M N) x) = x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have h12 : ∀ y : ℚ ⊗[ℤ] N,
      LinearMap.baseChange ℚ (LinearMap.fst ℤ M N)
        (LinearMap.baseChange ℚ (LinearMap.inr ℤ M N) y) = 0 := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul s n => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have h21 : ∀ x : ℚ ⊗[ℤ] M,
      LinearMap.baseChange ℚ (LinearMap.snd ℤ M N)
        (LinearMap.baseChange ℚ (LinearMap.inl ℤ M N) x) = 0 := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have h22 : ∀ y : ℚ ⊗[ℤ] N,
      LinearMap.baseChange ℚ (LinearMap.snd ℤ M N)
        (LinearMap.baseChange ℚ (LinearMap.inr ℤ M N) y) = y := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul s n => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine
    { toFun := toℚ
      invFun := invℚ
      left_inv := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul r mn =>
          rcases mn with ⟨m, n⟩
          simp [toℚ, invℚ, ← TensorProduct.tmul_add]
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb]
      right_inv := fun p ↦ by
        rcases p with ⟨x, y⟩
        ext
        · simp [toℚ, invℚ, h11, h12]
        · simp [toℚ, invℚ, h21, h22]
      map_add' := toℚ.map_add'
      map_smul' := fun a x ↦ ?_ }
  simp only [RingHom.id_apply]
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply]
    induction x using TensorProduct.inductionOn with
    | tmul r mn =>
      rcases mn with ⟨m, n⟩
      have h1 : (MonoidAlgebra.single g (1 : ℚ)) • (r ⊗ₜ[ℤ] (m, n)) =
          r ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • (m, n)) := by
        simpa using ratTensor_single_tmul g (1 : ℚ) r (m, n)
      have h2 : (MonoidAlgebra.single g (1 : ℚ)) • (r ⊗ₜ[ℤ] m) =
          r ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • m) := by
        simpa using ratTensor_single_tmul g (1 : ℚ) r m
      have h3 : (MonoidAlgebra.single g (1 : ℚ)) • (r ⊗ₜ[ℤ] n) =
          r ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • n) := by
        simpa using ratTensor_single_tmul g (1 : ℚ) r n
      ext
      · simp [toℚ, h1, h2]
      · simp [toℚ, h1, h3]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add a b ha hb => simp [add_smul, ha, hb]
  | smul q a ha =>
    rw [ratTensor_smul_smul (M × N), map_smul, ha]
    ext
    · exact (ratTensor_smul_smul M q a (toℚ x).1).symm
    · exact (ratTensor_smul_smul N q a (toℚ x).2).symm

private def ratTensorFinPiEquiv {G : Type*} [Group G] (n : ℕ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    let := ratTensorModule G (Fin n → M)
    let := ratTensorModule G M
    (ℚ ⊗[ℤ] (Fin n → M)) ≃ₗ[MonoidAlgebra ℚ G] (Fin n → (ℚ ⊗[ℤ] M)) := by
  let := ratTensorModule G M
  induction n with
  | zero =>
    let := ratTensorModule G (Fin 0 → M)
    have hsub : Subsingleton (ℚ ⊗[ℤ] (Fin 0 → M)) :=
      ⟨fun x y ↦ by
        have hx : x = 0 := by
          induction x using TensorProduct.inductionOn with
          | tmul r f =>
            have hf : f = 0 := Subsingleton.elim f 0
            rw [hf, TensorProduct.tmul_zero]
          | add a b ha hb => rw [ha, hb, add_zero]
        have hy : y = 0 := by
          induction y using TensorProduct.inductionOn with
          | tmul r f =>
            have hf : f = 0 := Subsingleton.elim f 0
            rw [hf, TensorProduct.tmul_zero]
          | add a b ha hb => rw [ha, hb, add_zero]
        rw [hx, hy]⟩
    exact
      { toFun := 0
        invFun := 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  | succ n ih =>
    let := ratTensorModule G (Fin (n + 1) → M)
    let := ratTensorModule G ((Fin n → M) × M)
    let := ratTensorModule G (Fin n → M)
    exact (ratTensorLinearEquiv (LinearEquiv.piFinSnoc (MonoidAlgebra ℤ G) (fun _ ↦ M))).trans <|
      (ratTensorProdEquiv (Fin n → M) M).trans <|
        (ih.prodCongr (LinearEquiv.refl _ _)).trans
          (LinearEquiv.piFinSnoc (MonoidAlgebra ℚ G) (fun _ ↦ (ℚ ⊗[ℤ] M))).symm

private def ratTensorMonoidAlgebraEquiv (G : Type*) [Group G] :
    let := ratTensorModule G (MonoidAlgebra ℤ G)
    (ℚ ⊗[ℤ] MonoidAlgebra ℤ G) ≃ₗ[MonoidAlgebra ℚ G] MonoidAlgebra ℚ G := by
  let := ratTensorModule G (MonoidAlgebra ℤ G)
  let singleRat (g : G) : ℚ →ₗ[ℚ] MonoidAlgebra ℚ G :=
    (LinearMap.lsmul ℚ (MonoidAlgebra ℚ G)).flip (MonoidAlgebra.single g (1 : ℚ))
  let toLinℤ : (ℚ ⊗[ℤ] MonoidAlgebra ℤ G) →ₗ[ℤ] MonoidAlgebra ℚ G :=
    TensorProduct.lift
      (LinearMap.restrictScalars ℤ ((MonoidAlgebra.basis G ℤ).constr ℤ singleRat).flip)
  let toLin : (ℚ ⊗[ℤ] MonoidAlgebra ℤ G) →ₗ[ℚ] MonoidAlgebra ℚ G :=
    { toFun := toLinℤ
      map_add' := toLinℤ.map_add'
      map_smul' := fun c t ↦ by
        simp only [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul q x =>
          change ((MonoidAlgebra.basis G ℤ).constr ℤ singleRat x) (c • q) =
            c • (((MonoidAlgebra.basis G ℤ).constr ℤ singleRat x) q)
          exact ((MonoidAlgebra.basis G ℤ).constr ℤ singleRat x).map_smul c q
        | add t₁ t₂ ht₁ ht₂ =>
          rw [smul_add, map_add, map_add, smul_add, ht₁, ht₂] }
  let invLin : MonoidAlgebra ℚ G →ₗ[ℚ] (ℚ ⊗[ℤ] MonoidAlgebra ℤ G) :=
    (MonoidAlgebra.basis G ℚ).constr ℚ fun g : G ↦
      (1 : ℚ) ⊗ₜ[ℤ] MonoidAlgebra.single g (1 : ℤ)
  have hto_single : ∀ (q : ℚ) (g : G),
      toLin (q ⊗ₜ[ℤ] MonoidAlgebra.single g (1 : ℤ)) = q • MonoidAlgebra.single g (1 : ℚ) := by
    intro q g
    have hb : MonoidAlgebra.single g (1 : ℤ) = MonoidAlgebra.basis G ℤ g :=
      (MonoidAlgebra.basis_apply ℤ g).symm
    rw [hb]
    change (((MonoidAlgebra.basis G ℤ).constr ℤ singleRat) (MonoidAlgebra.basis G ℤ g)) q = _
    rw [Module.Basis.constr_basis]
    rfl
  have hinv_single : ∀ (g : G),
      invLin (MonoidAlgebra.single g (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℤ] MonoidAlgebra.single g (1 : ℤ) := by
    intro g
    have hb : MonoidAlgebra.single g (1 : ℚ) = MonoidAlgebra.basis G ℚ g :=
      (MonoidAlgebra.basis_apply ℚ g).symm
    rw [hb]
    change (MonoidAlgebra.basis G ℚ).constr ℚ
      (fun g : G ↦ (1 : ℚ) ⊗ₜ[ℤ] MonoidAlgebra.single g (1 : ℤ)) (MonoidAlgebra.basis G ℚ g) = _
    rw [Module.Basis.constr_basis]
  refine
    { toFun := toLin
      invFun := invLin
      left_inv := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul q x =>
          induction x using MonoidAlgebra.induction_on with
          | of g =>
            rw [MonoidAlgebra.of_apply, hto_single, map_smul, hinv_single,
              TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          | add x y hx hy =>
            rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
          | smul z x hx =>
            rw [TensorProduct.tmul_smul, map_zsmul, map_zsmul, hx]
        | add t₁ t₂ ht₁ ht₂ =>
          rw [map_add, map_add, ht₁, ht₂]
      right_inv := fun y ↦ by
        induction y using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, hinv_single, hto_single, one_smul]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [map_add, map_add, hy₁, hy₂]
        | smul c y hy =>
          rw [map_smul, map_smul, hy]
      map_add' := toLin.map_add'
      map_smul' := fun a t ↦ ?_ }
  simp only [RingHom.id_apply]
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction t using TensorProduct.inductionOn with
    | tmul q x =>
      rw [MonoidAlgebra.of_apply]
      induction x using MonoidAlgebra.induction_on with
      | of h =>
        have h1 : (MonoidAlgebra.single g (1 : ℚ)) • (q ⊗ₜ[ℤ] (MonoidAlgebra.of ℤ G) h) =
            q ⊗ₜ[ℤ] ((MonoidAlgebra.single g (1 : ℤ)) • (MonoidAlgebra.of ℤ G) h) := by
          simpa using ratTensor_single_tmul g (1 : ℚ) q ((MonoidAlgebra.of ℤ G) h)
        rw [h1, MonoidAlgebra.of_apply]
        have hmul : (MonoidAlgebra.single g (1 : ℤ)) • MonoidAlgebra.single h (1 : ℤ) =
            MonoidAlgebra.single (g * h) (1 : ℤ) := by
          change MonoidAlgebra.single g (1 : ℤ) * MonoidAlgebra.single h (1 : ℤ) = _
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [hmul, hto_single, hto_single]
        change q • MonoidAlgebra.single (g * h) (1 : ℚ) =
          MonoidAlgebra.single g (1 : ℚ) * (q • MonoidAlgebra.single h (1 : ℚ))
        rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, smul_add, map_add, map_add, hx, hy]
        change MonoidAlgebra.single g (1 : ℚ) * toLin (q ⊗ₜ[ℤ] x) +
            MonoidAlgebra.single g (1 : ℚ) * toLin (q ⊗ₜ[ℤ] y) =
          MonoidAlgebra.single g (1 : ℚ) * (toLin (q ⊗ₜ[ℤ] x) + toLin (q ⊗ₜ[ℤ] y))
        rw [mul_add]
      | smul z x hx =>
        rw [TensorProduct.tmul_smul,
          smul_comm (MonoidAlgebra.single g (1 : ℚ)) z (q ⊗ₜ[ℤ] x),
          map_zsmul, hx, map_zsmul]
        change z • (MonoidAlgebra.single g (1 : ℚ) * toLin (q ⊗ₜ[ℤ] x)) =
          MonoidAlgebra.single g (1 : ℚ) * (z • toLin (q ⊗ₜ[ℤ] x))
        rw [mul_smul_comm]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [MonoidAlgebra.of_apply] at ht₁ ht₂ ⊢
      rw [smul_add, map_add, map_add, ht₁, ht₂]
      change MonoidAlgebra.single g (1 : ℚ) * toLin t₁ +
          MonoidAlgebra.single g (1 : ℚ) * toLin t₂ =
        MonoidAlgebra.single g (1 : ℚ) * (toLin t₁ + toLin t₂)
      rw [mul_add]
  | add a b ha hb =>
    rw [add_smul, map_add, ha, hb]
    change a * toLin t + b * toLin t = (a + b) * toLin t
    rw [add_mul]
  | smul c a ha =>
    rw [ratTensor_smul_smul (MonoidAlgebra ℤ G), map_smul, ha, smul_assoc]

private lemma split_shortExact_monoidAlgebra_rat {G : Type*} [Group G] [Finite G]
    {A B C : Type*} [AddCommGroup A] [Module (MonoidAlgebra ℚ G) A]
    [AddCommGroup B] [Module (MonoidAlgebra ℚ G) B]
    [AddCommGroup C] [Module (MonoidAlgebra ℚ G) C]
    (f : A →ₗ[MonoidAlgebra ℚ G] B) (g : B →ₗ[MonoidAlgebra ℚ G] C)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) :
    Nonempty ((A × C) ≃ₗ[MonoidAlgebra ℚ G] B) := by
  obtain ⟨Q, hcompl⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.range f)
  have hkerQ : IsCompl (LinearMap.ker g) Q := hfg ▸ hcompl
  let eRange : A ≃ₗ[MonoidAlgebra ℚ G] LinearMap.range f := LinearEquiv.ofInjective f hf
  let eQ : C ≃ₗ[MonoidAlgebra ℚ G] Q :=
    (LinearMap.quotKerEquivOfSurjective g hg).symm.trans
      (Submodule.quotientEquivOfIsCompl (LinearMap.ker g) Q hkerQ)
  exact ⟨(eRange.prodCongr eQ).trans (Submodule.prodEquivOfIsCompl (LinearMap.range f) Q hcompl)⟩

private lemma ratTensor_exact_of_exact {G : Type*} [Group G]
    {A B C : Type*} [AddCommGroup A] [Module (MonoidAlgebra ℤ G) A]
    [AddCommGroup B] [Module (MonoidAlgebra ℤ G) B]
    [AddCommGroup C] [Module (MonoidAlgebra ℤ G) C]
    (f : A →ₗ[MonoidAlgebra ℤ G] B) (g : B →ₗ[MonoidAlgebra ℤ G] C)
    (hfg : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g) :
    let := ratTensorModule G A
    let := ratTensorModule G B
    let := ratTensorModule G C
    LinearMap.range (ratTensorLinearMap f) = LinearMap.ker (ratTensorLinearMap g) ∧
      Function.Surjective (ratTensorLinearMap g) := by
  let := ratTensorModule G A
  let := ratTensorModule G B
  let := ratTensorModule G C
  have hex : Function.Exact (f.restrictScalars ℤ) (g.restrictScalars ℤ) :=
    LinearMap.exact_iff.mpr (by
      ext x
      simpa using (SetLike.ext_iff.mp hfg x).symm)
  have hlex := Module.Flat.lTensor_exact ℚ hex
  have hsurj : Function.Surjective (LinearMap.lTensor ℚ (g.restrictScalars ℤ)) :=
    LinearMap.lTensor_surjective ℚ hg
  refine ⟨?_, hsurj⟩
  ext y
  exact (hlex y).symm

private lemma ratTensor_injective_of_injective {G : Type*} [Group G]
    {A B : Type*} [AddCommGroup A] [Module (MonoidAlgebra ℤ G) A]
    [AddCommGroup B] [Module (MonoidAlgebra ℤ G) B]
    (f : A →ₗ[MonoidAlgebra ℤ G] B) (hf : Function.Injective f) :
    let := ratTensorModule G A
    let := ratTensorModule G B
    Function.Injective (ratTensorLinearMap f) := by
  let := ratTensorModule G A
  let := ratTensorModule G B
  exact Module.Flat.lTensor_preserves_injective_linearMap (f.restrictScalars ℤ) hf

private lemma ratTensor_single_eq_self_of_trivial {G : Type*} [Group G]
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (htriv : ∀ (g : G) (m : M), (MonoidAlgebra.single g (1 : ℤ)) • m = m)
    (g : G) (x : ℚ ⊗[ℤ] M) :
    let := ratTensorModule G M
    (MonoidAlgebra.single g (1 : ℚ)) • x = x := by
  let := ratTensorModule G M
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    have h1 := ratTensor_single_tmul g (1 : ℚ) r m
    simpa [htriv g m] using h1
  | add x y hx hy => simp [smul_add, hx, hy]

private lemma tmul_one_injective_of_free_int {M : Type*} [AddCommGroup M] [Module.Free ℤ M] :
    Function.Injective (fun m : M ↦ (1 : ℚ) ⊗ₜ[ℤ] m) := by
  have h1 : Function.Injective (LinearMap.rTensor M (Algebra.linearMap ℤ ℚ)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap ℤ ℚ) Int.cast_injective
  intro m₁ m₂ hm
  have hm' : LinearMap.rTensor M (Algebra.linearMap ℤ ℚ) ((1 : ℤ) ⊗ₜ[ℤ] m₁) =
      LinearMap.rTensor M (Algebra.linearMap ℤ ℚ) ((1 : ℤ) ⊗ₜ[ℤ] m₂) := by
    simpa using hm
  have h2 := h1 hm'
  exact (TensorProduct.lid ℤ M).symm.injective (by simpa using h2)

private def piFinAddEquiv (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M]
    (r m : ℕ) :
    (Fin (r + m) → M) ≃ₗ[R] ((Fin r → M) × (Fin m → M)) where
  toFun f := (fun i ↦ f (Fin.castAdd m i), fun j ↦ f (Fin.natAdd r j))
  invFun p := Fin.append p.1 p.2
  left_inv f := funext fun k ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  right_inv p := by ext i <;> simp
  map_add' f g := by ext i <;> simp
  map_smul' c f := by ext i <;> simp

end RationalExtension

section TheoremA

/-- **Theorem A** (Mannan, *Periodic cohomology*, §1 and §3): let `G` be a finite group and suppose
`⋯ → S₂ →[d₁] S₁ →[d₀] S₀ →[ε] ℤ → 0` is a finitely generated stably free resolution of the
trivial module `ℤ` over `ℤ[G]`. Then `S₁` and `S₂` are free `ℤ[G]`-modules.

Note: as remarked at the end of §3 of Mannan's paper, `S₀` itself need not be free (for example,
when `G = Q₃₂`, Johnson constructed a finitely generated stably free resolution with `S₀` not
free). -/
theorem theorem_A {G : Type} [Group G] [Finite G]
    (S : ℕ → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module (MonoidAlgebra ℤ G) (S i)]
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (S i)]
    [∀ i, Module.IsStablyFree (MonoidAlgebra ℤ G) (S i)]
    (d : ∀ i : ℕ, S (i + 1) →ₗ[MonoidAlgebra ℤ G] S i)
    (ε : S 0 →ₗ[MonoidAlgebra ℤ G] (Rep.trivial ℤ G ℤ).ρ.asModule)
    (hε : Function.Surjective ε)
    (hexact₀ : LinearMap.range (d 0) = LinearMap.ker ε)
    (hexact : ∀ i : ℕ, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) :
    Module.Free (MonoidAlgebra ℤ G) (S 1) ∧ Module.Free (MonoidAlgebra ℤ G) (S 2) := by
  by_contra hnot
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hG_two : 2 ≤ Nat.card G := by
    by_contra hlt
    have hcard1 : Nat.card G = 1 := by omega
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact hnot ⟨Module.free_of_isStablyFree_monoidAlgebra_int_of_isCyclic (S 1),
      Module.free_of_isStablyFree_monoidAlgebra_int_of_isCyclic (S 2)⟩
  let Λ := MonoidAlgebra ℤ G
  let Z₀ := (Rep.trivial ℤ G ℤ).ρ.asModule
  have hZ₀_rank : Module.finrank ℤ Z₀ = 1 := Module.finrank_self ℤ
  have hS_fin : ∀ i, Module.Finite ℤ (S i) :=
    fun i ↦ Module.finite_int_of_finite_monoidAlgebra_int G (S i)
  have hS_free : ∀ i, Module.Free ℤ (S i) :=
    fun i ↦ Module.free_int_of_finite_of_isStablyFree_monoidAlgebra_int G (S i)
  let K : Submodule Λ (S 1) := LinearMap.ker (d 0)
  let I : Submodule Λ (S 0) := LinearMap.range (d 0)
  let Kℤ : Submodule ℤ (S 1) := K.restrictScalars ℤ
  let Iℤ : Submodule ℤ (S 0) := I.restrictScalars ℤ
  have hK_fin : Module.Finite ℤ K := by
    let _ : Module.Finite ℤ (S 1) := hS_fin 1
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Kℤ)
  have hK_free : Module.Free ℤ K := by
    obtain ⟨_, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.Free.chooseBasis ℤ (S 1)) Kℤ
    exact Module.Free.of_basis b
  have hI_fin : Module.Finite ℤ I := by
    let _ : Module.Finite ℤ (S 0) := hS_fin 0
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Iℤ)
  have hI_free : Module.Free ℤ I := by
    obtain ⟨_, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Module.Free.chooseBasis ℤ (S 0)) Iℤ
    exact Module.Free.of_basis b
  have hrank_S0 : 1 + Module.finrank ℤ I = Module.finrank ℤ (S 0) := by
    have h := LinearMap.finrank_range_add_finrank_ker (ε.restrictScalars ℤ)
    have hrange_eq : LinearMap.range (ε.restrictScalars ℤ) = ⊤ := by
      ext x
      exact SetLike.ext_iff.mp (LinearMap.range_eq_top.mpr hε) x
    have hrange : Module.finrank ℤ (LinearMap.range (ε.restrictScalars ℤ)) = 1 := by
      rw [hrange_eq, finrank_top, hZ₀_rank]
    have hker : Module.finrank ℤ (LinearMap.ker (ε.restrictScalars ℤ)) = Module.finrank ℤ I := by
      have heq : LinearMap.ker (ε.restrictScalars ℤ) = Iℤ := by
        ext x
        simpa [Iℤ, I] using (SetLike.ext_iff.mp hexact₀ x).symm
      rw [heq]
      rfl
    omega
  have hrank_S1 : Module.finrank ℤ I + Module.finrank ℤ K = Module.finrank ℤ (S 1) :=
    LinearMap.finrank_range_add_finrank_ker ((d 0).restrictScalars ℤ)
  obtain ⟨m₀, r₀, ⟨e₀⟩, hfinrank₀⟩ :=
    Module.exists_prod_fin_equiv_of_isStablyFree_monoidAlgebra_int (G := G) (M := S 0)
  obtain ⟨m₁, r₁, ⟨e₁⟩, hfinrank₁⟩ :=
    Module.exists_prod_fin_equiv_of_isStablyFree_monoidAlgebra_int (G := G) (M := S 1)
  have hK_le_S1 : Module.finrank ℤ K ≤ Module.finrank ℤ (S 1) :=
    Submodule.finrank_le Kℤ
  have hK_le_S2 : Module.finrank ℤ K ≤ Module.finrank ℤ (S 2) := by
    have hrange_eq : LinearMap.range ((d 1).restrictScalars ℤ) = Kℤ := by
      ext x
      simpa [Kℤ, K] using SetLike.ext_iff.mp (hexact 0) x
    have hle := LinearMap.finrank_range_le ((d 1).restrictScalars ℤ)
    rw [hrange_eq] at hle
    exact hle
  have hS12_le : Module.finrank ℤ (S 1) ≤ Nat.card G ∨ Module.finrank ℤ (S 2) ≤ Nat.card G := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨proposition_3_1 hgt.1, proposition_3_1 hgt.2⟩
  have hK_le_card : Module.finrank ℤ K ≤ Nat.card G := by
    rcases hS12_le with h1 | h2
    · exact hK_le_S1.trans h1
    · exact hK_le_S2.trans h2
  have hrank_rel : Module.finrank ℤ K + r₀ * Nat.card G = r₁ * Nat.card G + 1 := by
    omega
  have hr₀_eq_r₁ : r₀ = r₁ := by
    by_cases hlt : r₀ < r₁
    · have : (r₀ + 1) * Nat.card G ≤ r₁ * Nat.card G := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · by_cases hgt : r₁ < r₀
      · have : (r₁ + 1) * Nat.card G ≤ r₀ * Nat.card G := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · omega
  have hK_rank_one : Module.finrank ℤ K = 1 := by
    rw [hr₀_eq_r₁] at hrank_rel
    omega
  let : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] K) := ratTensorModule G K
  let : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] I) := ratTensorModule G I
  let : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] S 0) := ratTensorModule G (S 0)
  let : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] S 1) := ratTensorModule G (S 1)
  let : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] Z₀) := ratTensorModule G Z₀
  let : Module (MonoidAlgebra ℚ G) (ℚ ⊗[ℤ] Λ) := ratTensorModule G Λ
  let ιK : K →ₗ[Λ] S 1 := K.subtype
  let q1 : S 1 →ₗ[Λ] I := (d 0).rangeRestrict
  have hq1_surj : Function.Surjective q1 := (d 0).surjective_rangeRestrict
  have hK_q1 : LinearMap.range ιK = LinearMap.ker q1 := by
    ext x
    simp [ιK, q1, K, LinearMap.mem_ker, LinearMap.rangeRestrict]
  let ιI : I →ₗ[Λ] S 0 := I.subtype
  have hI_ε : LinearMap.range ιI = LinearMap.ker ε := by
    simpa [ιI, I] using hexact₀
  obtain ⟨hex1, hsurj1⟩ := ratTensor_exact_of_exact ιK q1 hK_q1 hq1_surj
  have hinj1 := ratTensor_injective_of_injective ιK Subtype.val_injective
  obtain ⟨eSplit1⟩ := split_shortExact_monoidAlgebra_rat
    (ratTensorLinearMap ιK) (ratTensorLinearMap q1) hinj1 hex1 hsurj1
  obtain ⟨hex0, hsurj0⟩ := ratTensor_exact_of_exact ιI ε hI_ε hε
  have hinj0 := ratTensor_injective_of_injective ιI Subtype.val_injective
  obtain ⟨eSplit0⟩ := split_shortExact_monoidAlgebra_rat
    (ratTensorLinearMap ιI) (ratTensorLinearMap ε) hinj0 hex0 hsurj0
  have hArt : IsArtinianRing (MonoidAlgebra ℚ G) := by
    have : Module.Finite ℚ (MonoidAlgebra ℚ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℚ)
    exact isArtinian_of_tower ℚ inferInstance
  have hFreeRatEquiv : ∀ (n : ℕ),
      let := ratTensorModule G (Fin n → Λ)
      (ℚ ⊗[ℤ] (Fin n → Λ)) ≃ₗ[MonoidAlgebra ℚ G] (Fin n → MonoidAlgebra ℚ G) := fun n ↦
    (ratTensorFinPiEquiv n Λ).trans
      (LinearEquiv.piCongrRight fun _ ↦ ratTensorMonoidAlgebraEquiv G)
  have hS0_rat : Nonempty ((ℚ ⊗[ℤ] S 0) ≃ₗ[MonoidAlgebra ℚ G] (Fin r₀ → MonoidAlgebra ℚ G)) := by
    let := ratTensorModule G (Fin m₀ → Λ)
    let := ratTensorModule G (Fin (m₀ + r₀) → Λ)
    let := ratTensorModule G (S 0 × (Fin m₀ → Λ))
    have hprod : ((ℚ ⊗[ℤ] S 0) × (Fin m₀ → MonoidAlgebra ℚ G)) ≃ₗ[MonoidAlgebra ℚ G]
        ((Fin r₀ → MonoidAlgebra ℚ G) × (Fin m₀ → MonoidAlgebra ℚ G)) :=
      ((LinearEquiv.refl _ _).prodCongr (hFreeRatEquiv m₀).symm).trans <|
        (ratTensorProdEquiv (S 0) (Fin m₀ → Λ)).symm.trans <|
          (ratTensorLinearEquiv e₀).trans <|
            (hFreeRatEquiv (m₀ + r₀)).trans <|
              (LinearEquiv.funCongrLeft _ _ (finCongr (Nat.add_comm m₀ r₀)).symm).trans
                (piFinAddEquiv (MonoidAlgebra ℚ G) (MonoidAlgebra ℚ G) r₀ m₀)
    exact Module.stableEquivalent_iff_nonempty_linearEquiv_of_isArtinianRing.mp
      (TauCeti.stableEquivalent_iff.mpr ⟨m₀, ⟨hprod⟩⟩)
  have hS1_rat : Nonempty ((ℚ ⊗[ℤ] S 1) ≃ₗ[MonoidAlgebra ℚ G] (Fin r₁ → MonoidAlgebra ℚ G)) := by
    let := ratTensorModule G (Fin m₁ → Λ)
    let := ratTensorModule G (Fin (m₁ + r₁) → Λ)
    let := ratTensorModule G (S 1 × (Fin m₁ → Λ))
    have hprod : ((ℚ ⊗[ℤ] S 1) × (Fin m₁ → MonoidAlgebra ℚ G)) ≃ₗ[MonoidAlgebra ℚ G]
        ((Fin r₁ → MonoidAlgebra ℚ G) × (Fin m₁ → MonoidAlgebra ℚ G)) :=
      ((LinearEquiv.refl _ _).prodCongr (hFreeRatEquiv m₁).symm).trans <|
        (ratTensorProdEquiv (S 1) (Fin m₁ → Λ)).symm.trans <|
          (ratTensorLinearEquiv e₁).trans <|
            (hFreeRatEquiv (m₁ + r₁)).trans <|
              (LinearEquiv.funCongrLeft _ _ (finCongr (Nat.add_comm m₁ r₁)).symm).trans
                (piFinAddEquiv (MonoidAlgebra ℚ G) (MonoidAlgebra ℚ G) r₁ m₁)
    exact Module.stableEquivalent_iff_nonempty_linearEquiv_of_isArtinianRing.mp
      (TauCeti.stableEquivalent_iff.mpr ⟨m₁, ⟨hprod⟩⟩)
  obtain ⟨eS0_rat⟩ := hS0_rat
  obtain ⟨eS1_rat⟩ := hS1_rat
  have hWhitehead : ((ℚ ⊗[ℤ] K) × (Fin r₀ → MonoidAlgebra ℚ G)) ≃ₗ[MonoidAlgebra ℚ G]
      ((ℚ ⊗[ℤ] Z₀) × (Fin r₀ → MonoidAlgebra ℚ G)) := by
    have hL : ((ℚ ⊗[ℤ] K) × (Fin r₀ → MonoidAlgebra ℚ G)) ≃ₗ[MonoidAlgebra ℚ G]
        ((ℚ ⊗[ℤ] K) × ((ℚ ⊗[ℤ] I) × (ℚ ⊗[ℤ] Z₀))) :=
      (LinearEquiv.refl _ _).prodCongr (eSplit0.trans eS0_rat).symm
    have hMid : ((ℚ ⊗[ℤ] K) × ((ℚ ⊗[ℤ] I) × (ℚ ⊗[ℤ] Z₀))) ≃ₗ[MonoidAlgebra ℚ G]
        ((ℚ ⊗[ℤ] Z₀) × ((ℚ ⊗[ℤ] K) × (ℚ ⊗[ℤ] I))) :=
      (LinearEquiv.prodAssoc _ _ _ _).symm.trans (LinearEquiv.prodComm _ _ _)
    have hR : ((ℚ ⊗[ℤ] Z₀) × ((ℚ ⊗[ℤ] K) × (ℚ ⊗[ℤ] I))) ≃ₗ[MonoidAlgebra ℚ G]
        ((ℚ ⊗[ℤ] Z₀) × (Fin r₀ → MonoidAlgebra ℚ G)) :=
      (LinearEquiv.refl _ _).prodCongr
        ((eSplit1.trans eS1_rat).trans
          (LinearEquiv.funCongrLeft _ _ (finCongr hr₀_eq_r₁)))
    exact hL.trans (hMid.trans hR)
  obtain ⟨eKZ_rat⟩ : Nonempty ((ℚ ⊗[ℤ] K) ≃ₗ[MonoidAlgebra ℚ G] (ℚ ⊗[ℤ] Z₀)) :=
    Module.stableEquivalent_iff_nonempty_linearEquiv_of_isArtinianRing.mp
      (TauCeti.stableEquivalent_iff.mpr ⟨r₀, ⟨hWhitehead⟩⟩)
  have hZ₀_triv : ∀ (g : G) (z : Z₀), (MonoidAlgebra.single g (1 : ℤ)) • z = z := by
    intro g z
    change Representation.asAlgebraHom (Rep.trivial ℤ G ℤ).ρ (MonoidAlgebra.single g (1 : ℤ)) z = z
    rw [Representation.asAlgebraHom_single, one_smul]
    rfl
  have hKZ_rat_triv : ∀ (g : G) (x : ℚ ⊗[ℤ] K),
      (MonoidAlgebra.single g (1 : ℚ)) • x = x := by
    intro g x
    calc (MonoidAlgebra.single g (1 : ℚ)) • x
        = eKZ_rat.symm ((MonoidAlgebra.single g (1 : ℚ)) • eKZ_rat x) := by
            rw [map_smul, LinearEquiv.symm_apply_apply]
      _ = eKZ_rat.symm (eKZ_rat x) := by
            rw [ratTensor_single_eq_self_of_trivial hZ₀_triv g (eKZ_rat x)]
      _ = x := eKZ_rat.symm_apply_apply x
  have hK_triv : ∀ (g : G) (k : K), (MonoidAlgebra.single g (1 : ℤ)) • k = k := by
    intro g k
    apply tmul_one_injective_of_free_int
    have h1 := ratTensor_single_tmul g (1 : ℚ) (1 : ℚ) k
    have h2 := hKZ_rat_triv g ((1 : ℚ) ⊗ₜ[ℤ] k)
    simpa using h1.symm.trans h2
  obtain ⟨eZ_K⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (R := ℤ) (M := K) hK_rank_one
  let eK_Z : K ≃ₗ[ℤ] ℤ := eZ_K.symm
  let toZ₀ : ℤ → Z₀ := fun z ↦ z
  let ofZ₀ : Z₀ → ℤ := fun z ↦ z
  let eK_Z₀ : K ≃ₗ[Λ] Z₀ :=
    { toFun := fun k ↦ toZ₀ (eK_Z k)
      invFun := fun z ↦ eK_Z.symm (ofZ₀ z)
      left_inv := eK_Z.left_inv
      right_inv := eK_Z.right_inv
      map_add' := eK_Z.map_add'
      map_smul' := fun a k ↦ by
        simp only [RingHom.id_apply]
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, hK_triv g k, hZ₀_triv g (toZ₀ (eK_Z k))]
        | add a b ha hb =>
          rw [add_smul, add_smul, map_add]
          change toZ₀ (eK_Z (a • k)) + toZ₀ (eK_Z (b • k)) = _
          rw [ha, hb]
        | smul z a ha =>
          rw [smul_assoc, smul_assoc, eK_Z.map_smul]
          change z • toZ₀ (eK_Z (a • k)) = _
          rw [ha] }
  let F := Rep.equivalenceModuleMonoidAlgebra.{0} (k := ℤ) (G := G)
  let M_K := ModuleCat.of Λ Z₀
  let M_S1 := ModuleCat.of Λ (S 1)
  let M_S0 := ModuleCat.of Λ (S 0)
  let M_Z0 := ModuleCat.of Λ Z₀
  let g_ιK : Z₀ →ₗ[Λ] S 1 := ιK.comp eK_Z₀.symm.toLinearMap
  let f_ι : M_K ⟶ M_S1 := ModuleCat.ofHom g_ιK
  let f_d : M_S1 ⟶ M_S0 := ModuleCat.ofHom (d 0)
  let f_ε : M_S0 ⟶ M_Z0 := ModuleCat.ofHom ε
  have hf_ιd : f_ι ≫ f_d = 0 := by
    ext x
    exact LinearMap.mem_ker.mp (eK_Z₀.symm x).2
  have hf_dε : f_d ≫ f_ε = 0 := by
    ext x
    have hx : d 0 x ∈ LinearMap.ker ε := hexact₀ ▸ LinearMap.mem_range_self (d 0) x
    exact LinearMap.mem_ker.mp hx
  have hf_ι_mono : Mono f_ι := by
    rw [ModuleCat.mono_iff_injective]
    exact Subtype.val_injective.comp eK_Z₀.symm.injective
  have hf_ε_epi : Epi f_ε := by
    rw [ModuleCat.epi_iff_surjective]
    exact hε
  have hf_d_exact : (ShortComplex.mk f_ι f_d hf_ιd).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : d 0 x = 0 := hx
    obtain ⟨k, hk⟩ := (SetLike.ext_iff.mp hK_q1 x).mpr (by simpa [q1] using hx')
    refine ⟨eK_Z₀ k, ?_⟩
    change ιK (eK_Z₀.symm (eK_Z₀ k)) = x
    rw [eK_Z₀.symm_apply_apply]
    exact hk
  have hf_ε_exact : (ShortComplex.mk f_d f_ε hf_dε).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact (SetLike.ext_iff.mp hexact₀ x).mpr hx
  let P1 : Rep.{0} ℤ G := F.inverse.obj M_S1
  let P0 : Rep.{0} ℤ G := F.inverse.obj M_S0
  have hP1_proj : Module.Projective Λ P1.ρ.asModule := by
    have heq : P1.ρ.asModule ≃ₗ[Λ] S 1 := (F.counitIso.app M_S1).toLinearEquiv
    let _ : Module.IsStablyFree Λ P1.ρ.asModule := Module.IsStablyFree.equiv heq.symm
    infer_instance
  have hP0_proj : Module.Projective Λ P0.ρ.asModule := by
    have heq : P0.ρ.asModule ≃ₗ[Λ] S 0 := (F.counitIso.app M_S0).toLinearEquiv
    let _ : Module.IsStablyFree Λ P0.ρ.asModule := Module.IsStablyFree.equiv heq.symm
    infer_instance
  let isoZ : F.inverse.obj M_Z0 ≅ Rep.trivial ℤ G ℤ :=
    F.unitIso.symm.app (Rep.trivial ℤ G ℤ)
  let g_ι : Rep.trivial ℤ G ℤ ⟶ P1 := isoZ.inv ≫ F.inverse.map f_ι
  let g_d : P1 ⟶ P0 := F.inverse.map f_d
  let g_ε : P0 ⟶ Rep.trivial ℤ G ℤ := F.inverse.map f_ε ≫ isoZ.hom
  have hg_ιd : g_ι ≫ g_d = 0 := by
    simp [g_ι, g_d, ← F.inverse.map_comp, hf_ιd]
  have hg_dε : g_d ≫ g_ε = 0 := by
    simp [g_d, g_ε, ← F.inverse.map_comp_assoc, hf_dε]
  have hg_ι_mono : Mono g_ι := inferInstance
  have hg_ε_epi : Epi g_ε := inferInstance
  have hg_d_exact : (ShortComplex.mk g_ι g_d hg_ιd).Exact := by
    let sc1 := ShortComplex.mk g_ι g_d hg_ιd
    let sc2 := (ShortComplex.mk f_ι f_d hf_ιd).map F.inverse
    let φ : sc1 ⟶ sc2 := { τ₁ := isoZ.inv, τ₂ := 𝟙 P1, τ₃ := 𝟙 P0 }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
      (((ShortComplex.mk f_ι f_d hf_ιd).exact_map_iff_of_faithful F.inverse).mpr hf_d_exact)
  have hg_ε_exact : (ShortComplex.mk g_d g_ε hg_dε).Exact := by
    let sc1 := ShortComplex.mk g_d g_ε hg_dε
    let sc2 := (ShortComplex.mk f_d f_ε hf_dε).map F.inverse
    let φ : sc1 ⟶ sc2 := { τ₁ := 𝟙 P1, τ₂ := 𝟙 P0, τ₃ := isoZ.inv }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
      (((ShortComplex.mk f_d f_ε hf_dε).exact_map_iff_of_faithful F.inverse).mpr hf_ε_exact)
  have hc2 : ConditionC2 G 2 :=
    ⟨by omega, ⟨Rep.ProjectiveChain.ofFourTermExact g_ι g_d g_ε hg_ιd hg_dε
      hg_ι_mono hg_d_exact hg_ε_exact hg_ε_epi⟩⟩
  have hcyc : IsCyclic G := theorem_2_1_of_conditionC2 hc2
  exact hnot ⟨Module.free_of_isStablyFree_monoidAlgebra_int_of_isCyclic (S 1),
    Module.free_of_isStablyFree_monoidAlgebra_int_of_isCyclic (S 2)⟩

end TheoremA

end Papers.arxiv_2401_03355
