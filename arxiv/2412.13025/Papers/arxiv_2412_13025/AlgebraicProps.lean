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

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Algebraic Properties and the Weak Ordering of Free Products

This module formalizes Section 4 (introduction and Section 4.1) of Alfarano, Byrne, and Fulcher
(*The Free Product of $q$-Matroids*, `arXiv:2412.13025`):

- Direct-sum bilinear forms, coordinate reversal, and the anti-isomorphism $\varphi(X) =
  \mathrm{rev}(X^\perp)$.
- Duality of the free product: $(M_1 \square M_2)^* \cong M_2^* \square M_1^*$.
- Congruence, associativity $(M_1 \square M_2) \square M_3 \cong M_1 \square (M_2 \square M_3)$,
  and the $k$-fold free product `finFreeProduct`.
- Equality $M_1 \square M_2 = M_1 \oplus M_2$ whenever $r_1(M_1) = 0$ or $\nu_2(M_2) = 0$.
- The weak ordering $\preceq$, the cyclic-closure inequality, maximality of the $k$-fold free
  product in $\mathcal{M}_q(M_1, \dots, M_k)$, the cyclic-flat weak-isomorphism criterion, and
  the counterexample showing that the direct sum is not minimal in $\mathcal{M}_q(M, N)$.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

universe u v

/-! ### 0. Shared Lattice and Minor Helpers -/

section SharedHelpers

variable {F : Type*} [DivisionRing F]

/-- The lattice isomorphism of subspace lattices induced by a linear equivalence. -/
def linearEquivSubmoduleOrderIso {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (e : E₁ ≃ₗ[F] E₂) : Submodule F E₁ ≃o Submodule F E₂ where
  toFun X := X.map e.toLinearMap
  invFun Y := Y.map e.symm.toLinearMap
  left_inv X := by
    ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    rw [e.symm_apply_apply] at h; exact h ▸ hz
  right_inv Y := by
    ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    rw [e.apply_symm_apply] at h; exact h ▸ hz
  map_rel_iff' {X Y} := ⟨fun h x hx ↦ by
    rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy, Submodule.map_mono⟩

@[simp]
theorem linearEquivSubmoduleOrderIso_apply {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (e : E₁ ≃ₗ[F] E₂) (X : Submodule F E₁) :
    linearEquivSubmoduleOrderIso e X = X.map e.toLinearMap := by rfl

private lemma finrank_submodule_prod {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (A : Submodule F E₁) (B : Submodule F E₂) :
    Module.finrank F ↥(A.prod B) = Module.finrank F A + Module.finrank F B :=
  (A.prodEquiv B).finrank_eq.trans (Module.finrank_prod (R := F))

private lemma equiv_map_rank {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) : M₂.rank = M₁.rank := by
  rw [QMatroid.rank_def, QMatroid.rank_def, ← e.map_rk ⊤, Submodule.map_top, LinearEquiv.range]

private lemma fstInfInl_map_prodCongr {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [AddCommGroup E₂'] [Module F E₂']
    (e₁ : E₁ ≃ₗ[F] E₁') (e₂ : E₂ ≃ₗ[F] E₂') (X : Submodule F (E₁ × E₂)) :
    fstInfInl (X.map (e₁.prodCongr e₂).toLinearMap) = (fstInfInl X).map e₁.toLinearMap := by
  ext x'
  simp only [mem_fstInfInl_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, hb⟩
    have hb0 : b = 0 := e₂.injective (by simpa using hb); subst hb0; exact ⟨a, hab, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(a, 0), ha, rfl, map_zero _⟩

private lemma sndProj_map_prodCongr {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [AddCommGroup E₂'] [Module F E₂']
    (e₁ : E₁ ≃ₗ[F] E₁') (e₂ : E₂ ≃ₗ[F] E₂') (X : Submodule F (E₁ × E₂)) :
    sndProj (X.map (e₁.prodCongr e₂).toLinearMap) = (sndProj X).map e₂.toLinearMap := by
  ext y'
  simp only [mem_sndProj_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨a, b⟩, hab, _, rfl⟩; exact ⟨b, ⟨a, hab⟩, rfl⟩
  · rintro ⟨b, ⟨a, hab⟩, rfl⟩; exact ⟨e₁ a, (a, b), hab, rfl, rfl⟩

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

end SharedHelpers

/-! ### 1. Direct-Sum Bilinear Form, Coordinate Reversal, and Duality -/

section DualityFreeProduct

variable {F E₁ E₂ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- The orthogonal direct-sum bilinear form on `E₁ × E₂` induced by bilinear forms on `E₁`
and `E₂`. -/
def prodBilinForm (B₁ : LinearMap.BilinForm F E₁) (B₂ : LinearMap.BilinForm F E₂) :
    LinearMap.BilinForm F (E₁ × E₂) :=
  QMatroid.directSumBilinForm B₁ B₂

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem prodBilinForm_def (B₁ : LinearMap.BilinForm F E₁) (B₂ : LinearMap.BilinForm F E₂) :
    prodBilinForm B₁ B₂ = QMatroid.directSumBilinForm B₁ B₂ := by rfl

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem prodBilinForm_apply (B₁ : LinearMap.BilinForm F E₁) (B₂ : LinearMap.BilinForm F E₂)
    (a b : E₁ × E₂) :
    prodBilinForm B₁ B₂ a b = B₁ a.1 b.1 + B₂ a.2 b.2 :=
  QMatroid.directSumBilinForm_apply B₁ B₂ a b

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem prodBilinForm_nondegenerate {B₁ : LinearMap.BilinForm F E₁}
    {B₂ : LinearMap.BilinForm F E₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) :
    (prodBilinForm B₁ B₂).Nondegenerate :=
  QMatroid.directSumBilinForm_nondegenerate hB₁ hB₂

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem prodBilinForm_isSymm {B₁ : LinearMap.BilinForm F E₁}
    {B₂ : LinearMap.BilinForm F E₂} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) :
    (prodBilinForm B₁ B₂).IsSymm :=
  QMatroid.directSumBilinForm_isSymm hB₁ hB₂

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem prodBilinForm_orthogonal_top_prod_bot {B₁ : LinearMap.BilinForm F E₁}
    (B₂ : LinearMap.BilinForm F E₂) (hB₁ : B₁.Nondegenerate) :
    (prodBilinForm B₁ B₂).orthogonal ((⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂)) =
      (⊥ : Submodule F E₁).prod (⊤ : Submodule F E₂) := by
  rw [prodBilinForm_def, QMatroid.directSumBilinForm_orthogonal_prod,
    B₁.orthogonal_top_eq_bot hB₁, B₂.orthogonal_bot]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem prodBilinForm_orthogonal_bot_prod_top (B₁ : LinearMap.BilinForm F E₁)
    {B₂ : LinearMap.BilinForm F E₂} (hB₂ : B₂.Nondegenerate) :
    (prodBilinForm B₁ B₂).orthogonal ((⊥ : Submodule F E₁).prod (⊤ : Submodule F E₂)) =
      (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) := by
  rw [prodBilinForm_def, QMatroid.directSumBilinForm_orthogonal_prod,
    B₁.orthogonal_bot, B₂.orthogonal_top_eq_bot hB₂]

/-- Coordinate reversal linear automorphism on `Fin n → R`. -/
def revLinearEquiv {R : Type*} [DivisionRing R] (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- The lattice automorphism of subspaces of `Fin n → R` induced by coordinate reversal. -/
def revOrderIso {R : Type*} [DivisionRing R] (n : ℕ) :
    Submodule R (Fin n → R) ≃o Submodule R (Fin n → R) :=
  linearEquivSubmoduleOrderIso (revLinearEquiv n)

/-- Reversing coordinates on a subspace of `Fin n → R`. -/
def revSubmodule {R : Type*} [DivisionRing R] {n : ℕ} (X : Submodule R (Fin n → R)) :
    Submodule R (Fin n → R) :=
  revOrderIso n X

@[simp]
theorem mem_revSubmodule_iff {R : Type*} [DivisionRing R] {n : ℕ} (X : Submodule R (Fin n → R))
    (x : Fin n → R) :
    x ∈ revSubmodule X ↔ (fun i ↦ x i.rev) ∈ X := by
  change x ∈ X.map (revLinearEquiv n).toLinearMap ↔ _
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨fun i ↦ x i.rev, hx, by ext i; simp [revLinearEquiv]⟩⟩
  rw [← hyx]; convert hy using 1; ext i; simp [revLinearEquiv]

/-- The lattice anti-isomorphism `φ(X) = rev(X^⊥)` on `Fin n → F`. -/
def phiAntiIso (n : ℕ) (B : LinearMap.BilinForm F (Fin n → F))
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    Submodule F (Fin n → F) ≃o (Submodule F (Fin n → F))ᵒᵈ where
  toFun X := OrderDual.toDual (revSubmodule (B.orthogonal X))
  invFun X := B.orthogonal (revSubmodule (OrderDual.ofDual X))
  left_inv X := by
    change B.orthogonal (revSubmodule (revSubmodule (B.orthogonal X))) = X
    rw [show revSubmodule (revSubmodule (B.orthogonal X)) = B.orthogonal X from
      (revOrderIso n).left_inv _, B.orthogonal_orthogonal hB hBsymm.isRefl]
  right_inv X := by
    apply OrderDual.ofDual.injective
    change revSubmodule (B.orthogonal (B.orthogonal (revSubmodule (OrderDual.ofDual X)))) = _
    rw [B.orthogonal_orthogonal hB hBsymm.isRefl]
    exact (revOrderIso n).right_inv _
  map_rel_iff' {X Y} := by
    change revSubmodule (B.orthogonal Y) ≤ revSubmodule (B.orthogonal X) ↔ X ≤ Y
    rw [show revSubmodule (B.orthogonal Y) ≤ revSubmodule (B.orthogonal X) ↔
        B.orthogonal Y ≤ B.orthogonal X from (revOrderIso n).le_iff_le]
    exact B.orthogonal_le_orthogonal_iff hB hBsymm

@[simp]
theorem phiAntiIso_apply (n : ℕ) (B : LinearMap.BilinForm F (Fin n → F))
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (X : Submodule F (Fin n → F)) :
    phiAntiIso n B hB hBsymm X = OrderDual.toDual (revSubmodule (B.orthogonal X)) := by rfl

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma fstInfInl_prodBilinForm_orthogonal (B₁ : LinearMap.BilinForm F E₁)
    (B₂ : LinearMap.BilinForm F E₂) (X : Submodule F (E₁ × E₂)) :
    fstInfInl ((prodBilinForm B₁ B₂).orthogonal X) =
      B₁.orthogonal (sndProj (X.map (LinearEquiv.prodComm F E₁ E₂).toLinearMap)) := by
  ext x
  rw [mem_fstInfInl_iff, LinearMap.BilinForm.mem_orthogonal_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx a ha
    rw [mem_sndProj_iff] at ha
    rcases ha with ⟨b, ⟨u, v⟩, huv, hswap⟩
    simp only [LinearEquiv.coe_coe, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
      Prod.mk.injEq] at hswap
    have h0 : prodBilinForm B₁ B₂ (u, v) (x, 0) = 0 := hx (u, v) huv
    rw [hswap.2] at h0
    simpa [prodBilinForm_apply] using h0
  · intro hx ⟨a, b⟩ hab
    change prodBilinForm B₁ B₂ (a, b) (x, 0) = 0
    rw [prodBilinForm_apply, map_zero, add_zero]
    exact hx a ((mem_sndProj_iff _ a).mpr ⟨b, (a, b), hab, rfl⟩)

private lemma sndProj_prodBilinForm_orthogonal (B₁ : LinearMap.BilinForm F E₁)
    (hB₁ : B₁.Nondegenerate) (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate)
    (X : Submodule F (E₁ × E₂)) :
    sndProj ((prodBilinForm B₁ B₂).orthogonal X) =
      B₂.orthogonal (fstInfInl (X.map (LinearEquiv.prodComm F E₁ E₂).toLinearMap)) := by
  set Y := X.map (LinearEquiv.prodComm F E₁ E₂).toLinearMap
  have hle : sndProj ((prodBilinForm B₁ B₂).orthogonal X) ≤ B₂.orthogonal (fstInfInl Y) := by
    intro y hy
    rw [mem_sndProj_iff] at hy
    rcases hy with ⟨x, hxy⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hxy ⊢
    intro b hb
    rw [mem_fstInfInl_iff] at hb
    rcases hb with ⟨⟨u, v⟩, huv, hswap⟩
    simp only [LinearEquiv.coe_coe, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
      Prod.mk.injEq] at hswap
    have h0 : prodBilinForm B₁ B₂ (u, v) (x, y) = 0 := hxy (u, v) huv
    rw [hswap.1, hswap.2] at h0
    simpa [prodBilinForm_apply] using h0
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdim_orth := (prodBilinForm B₁ B₂).finrank_orthogonal
    (prodBilinForm_nondegenerate hB₁ hB₂) X
  have hdim_X : Module.finrank F X = Module.finrank F Y :=
    (Submodule.equivMapOfInjective _ (LinearEquiv.prodComm F E₁ E₂).injective X).finrank_eq
  have hdim_Y := finrank_eq_finrank_fstInfInl_add_finrank_sndProj Y
  have hdim_orth_split :=
    finrank_eq_finrank_fstInfInl_add_finrank_sndProj ((prodBilinForm B₁ B₂).orthogonal X)
  have hdim_fst : Module.finrank F (fstInfInl ((prodBilinForm B₁ B₂).orthogonal X)) =
      Module.finrank F E₁ - Module.finrank F (sndProj Y) := by
    rw [fstInfInl_prodBilinForm_orthogonal, B₁.finrank_orthogonal hB₁]
  have hdim_B₂ := B₂.finrank_orthogonal hB₂ (fstInfInl Y)
  have hdim_prod : Module.finrank F (E₁ × E₂) = Module.finrank F E₁ + Module.finrank F E₂ :=
    Module.finrank_prod
  have hle1 : Module.finrank F (sndProj Y) ≤ Module.finrank F E₁ := Submodule.finrank_le _
  have hle2 : Module.finrank F (fstInfInl Y) ≤ Module.finrank F E₂ := Submodule.finrank_le _
  omega

/-- Explicit duality equivalence for the free product:
`(M₁ □ M₂)* ≃ M₂* □ M₁*` via `LinearEquiv.prodComm`. -/
def dualFreeProductEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    ((freeProduct M₁ M₂).dual (prodBilinForm B₁ B₂)
      (prodBilinForm_nondegenerate hB₁ hB₂) (prodBilinForm_isSymm hB₁symm hB₂symm)).Equiv
      (freeProduct (M₂.dual B₂ hB₂ hB₂symm) (M₁.dual B₁ hB₁ hB₁symm)) where
  toLinearEquiv := LinearEquiv.prodComm F E₁ E₂
  map_rk' X := by
    set Y := X.map (LinearEquiv.prodComm F E₁ E₂).toLinearMap
    have hYdef : X.map (LinearEquiv.prodComm F E₁ E₂).toLinearMap = Y := rfl
    have hdual_lhs := (freeProduct M₁ M₂).dual_rk_add_rank (prodBilinForm B₁ B₂)
      (prodBilinForm_nondegenerate hB₁ hB₂) (prodBilinForm_isSymm hB₁symm hB₂symm) X
    rw [freeProduct_rank, freeProduct_rk_eq_min,
      fstInfInl_prodBilinForm_orthogonal, sndProj_prodBilinForm_orthogonal B₁ hB₁ B₂ hB₂,
      hYdef] at hdual_lhs
    have hrhs := freeProduct_rk_eq_min (M₂.dual B₂ hB₂ hB₂symm) (M₁.dual B₁ hB₁ hB₁symm) Y
    have hd1 := M₁.dual_rk_add_rank B₁ hB₁ hB₁symm (sndProj Y)
    have hd2 := M₂.dual_rk_add_rank B₂ hB₂ hB₂symm (fstInfInl Y)
    have hr2 := M₂.dual_rank_add_rank B₂ hB₂ hB₂symm
    have hdim_X : Module.finrank F X = Module.finrank F Y :=
      (Submodule.equivMapOfInjective _ (LinearEquiv.prodComm F E₁ E₂).injective X).finrank_eq
    have hdim_Y := finrank_eq_finrank_fstInfInl_add_finrank_sndProj Y
    have hdim_B₂ := B₂.finrank_orthogonal hB₂ (fstInfInl Y)
    have hle2 : Module.finrank F (fstInfInl Y) ≤ Module.finrank F E₂ := Submodule.finrank_le _
    change (freeProduct (M₂.dual B₂ hB₂ hB₂symm) (M₁.dual B₁ hB₁ hB₁symm)).rk Y = _
    rw [hrhs]
    omega

/-- Proposition 4.5 (`prop:dual_free_prod`): for any nondegenerate symmetric bilinear forms,
`(M₁ □ M₂)* ≅ M₂* □ M₁*`. -/
theorem dual_freeProduct_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B : LinearMap.BilinForm F (E₁ × E₂)) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    ((freeProduct M₁ M₂).dual B hB hBsymm).IsEquiv
      (freeProduct (M₂.dual B₂ hB₂ hB₂symm) (M₁.dual B₁ hB₁ hB₁symm)) :=
  ((freeProduct M₁ M₂).dual_isEquiv_dual B hB hBsymm (prodBilinForm B₁ B₂)
    (prodBilinForm_nondegenerate hB₁ hB₂) (prodBilinForm_isSymm hB₁symm hB₂symm)).trans
    ⟨dualFreeProductEquiv M₁ M₂ B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm⟩

end DualityFreeProduct

/-! ### 2. Congruence, Associativity, and $k$-Fold Free Products -/

section AssociativityAndIterated

variable {F : Type*} [DivisionRing F]

/-- Congruence of the free product under $q$-matroid equivalences. -/
def freeProductCongrEquiv {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [FiniteDimensional F E₁']
    [AddCommGroup E₂'] [Module F E₂'] [FiniteDimensional F E₂']
    {M₁ : QMatroid F E₁} {N₁ : QMatroid F E₁'} {M₂ : QMatroid F E₂} {N₂ : QMatroid F E₂'}
    (e₁ : M₁.Equiv N₁) (e₂ : M₂.Equiv N₂) :
    (freeProduct M₁ M₂).Equiv (freeProduct N₁ N₂) where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_rk' X := by
    rw [freeProduct_rk_eq_min, freeProduct_rk_eq_min,
      fstInfInl_map_prodCongr, sndProj_map_prodCongr, e₁.map_rk, e₂.map_rk, equiv_map_rank e₁,
      ← (Submodule.equivMapOfInjective _ e₂.toLinearEquiv.injective (sndProj X)).finrank_eq]

/-- Congruence of the free product under `QMatroid.IsEquiv`. -/
theorem freeProduct_congr_isEquiv {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [FiniteDimensional F E₁']
    [AddCommGroup E₂'] [Module F E₂'] [FiniteDimensional F E₂']
    {M₁ : QMatroid F E₁} {N₁ : QMatroid F E₁'} {M₂ : QMatroid F E₂} {N₂ : QMatroid F E₂'}
    (h₁ : M₁.IsEquiv N₁) (h₂ : M₂.IsEquiv N₂) :
    (freeProduct M₁ M₂).IsEquiv (freeProduct N₁ N₂) := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩; exact ⟨freeProductCongrEquiv e₁ e₂⟩

/-- Explicit associativity equivalence `(M₁ □ M₂) □ M₃ ≃ M₁ □ (M₂ □ M₃)` via
`LinearEquiv.prodAssoc`. -/
def freeProductAssocEquiv {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (M₃ : QMatroid F E₃) :
    (freeProduct (freeProduct M₁ M₂) M₃).Equiv (freeProduct M₁ (freeProduct M₂ M₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc F E₁ E₂ E₃
  map_rk' X := by
    set Y := X.map (LinearEquiv.prodAssoc F E₁ E₂ E₃).toLinearMap
    have hA1 : fstInfInl Y = fstInfInl (fstInfInl X) := by
      ext x₁
      simp only [Y, mem_fstInfInl_iff, Submodule.mem_map, LinearEquiv.coe_coe,
        LinearEquiv.prodAssoc_apply]
      refine ⟨fun ⟨⟨⟨a, b⟩, c⟩, habc, heq⟩ ↦ ?_, fun hx ↦ ⟨((x₁, 0), 0), hx, rfl⟩⟩
      rcases Prod.mk.inj heq with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩; exact habc
    have hA2 : fstInfInl (sndProj Y) = sndProj (fstInfInl X) := by
      ext x₂
      simp only [Y, mem_fstInfInl_iff, mem_sndProj_iff, Submodule.mem_map, LinearEquiv.coe_coe,
        LinearEquiv.prodAssoc_apply]
      refine ⟨fun ⟨x₁, ⟨⟨a, b⟩, c⟩, habc, heq⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a, ((a, x₂), 0), ha, rfl⟩⟩
      rcases Prod.mk.inj heq with ⟨rfl, hbc⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact ⟨a, habc⟩
    have hA3 : sndProj (sndProj Y) = sndProj X := by
      ext x₃
      simp only [Y, mem_sndProj_iff, Submodule.mem_map, LinearEquiv.coe_coe,
        LinearEquiv.prodAssoc_apply]
      refine ⟨fun ⟨x₂, x₁, ⟨⟨a, b⟩, c⟩, habc, heq⟩ ↦ ?_,
        fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨b, a, ((a, b), x₃), hab, rfl⟩⟩
      rcases Prod.mk.inj heq with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact ⟨(a, b), habc⟩
    rw [freeProduct_rk_eq_min, freeProduct_rk_eq_min, freeProduct_rk_eq_min,
      freeProduct_rk_eq_min, freeProduct_rank,
      finrank_eq_finrank_fstInfInl_add_finrank_sndProj (sndProj Y), hA1, hA2, hA3]
    omega

/-- Proposition 4.6 (`prop:assoc_dir_prod`): the free product of $q$-matroids is associative. -/
theorem freeProduct_assoc_isEquiv {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (M₃ : QMatroid F E₃) :
    (freeProduct (freeProduct M₁ M₂) M₃).IsEquiv (freeProduct M₁ (freeProduct M₂ M₃)) :=
  ⟨freeProductAssocEquiv M₁ M₂ M₃⟩

/-- Ground vector space `∀ i : Fin k, E i` for the $k$-fold free product. -/
abbrev finFreeProductSpace (k : ℕ) (E : Fin k → Type u) : Type u :=
  ∀ i : Fin k, E i

/-- Linear equivalence splitting the last coordinate off `∀ i : Fin (k + 1), E i`. -/
def finSplitLastEquiv {k : ℕ} (E : Fin (k + 1) → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    (∀ i : Fin (k + 1), E i) ≃ₗ[F] ((∀ i : Fin k, E i.castSucc) × E (Fin.last k)) where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  right_inv p := by
    ext i
    · simp
    · simp

@[simp]
theorem finSplitLastEquiv_apply {k : ℕ} (E : Fin (k + 1) → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] (f : ∀ i : Fin (k + 1), E i) :
    finSplitLastEquiv (F := F) E f = (fun i : Fin k ↦ f i.castSucc, f (Fin.last k)) := by rfl

@[simp]
theorem finSplitLastEquiv_symm_apply {k : ℕ} (E : Fin (k + 1) → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (p : (∀ i : Fin k, E i.castSucc) × E (Fin.last k)) :
    (finSplitLastEquiv (F := F) E).symm p = Fin.snoc p.1 p.2 := by rfl

/-- The left-associated $k$-fold free product `M₀ □ M₁ □ ⋯ □ M_{k-1}` on `∀ i : Fin k, E i`. -/
def finFreeProduct :
    ∀ {k : ℕ} {E : Fin k → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)],
      (∀ i : Fin k, QMatroid F (E i)) → QMatroid F (finFreeProductSpace k E)
  | 0, _, _, _, _, _ => QMatroid.trivial F _
  | _ + 1, E, _, _, _, M =>
      (freeProduct (finFreeProduct (fun i ↦ M i.castSucc)) (M (Fin.last _))).comap
        (finSplitLastEquiv E)

theorem finFreeProduct_zero {E : Fin 0 → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i : Fin 0, QMatroid F (E i)) :
    finFreeProduct M = QMatroid.trivial F (finFreeProductSpace 0 E) := by rfl

theorem finFreeProduct_succ {k : ℕ} {E : Fin (k + 1) → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i : Fin (k + 1), QMatroid F (E i)) :
    finFreeProduct M =
      (freeProduct (finFreeProduct (fun i ↦ M i.castSucc)) (M (Fin.last k))).comap
        (finSplitLastEquiv E) := by rfl

/-- Congruence of the $k$-fold free product under factorwise $q$-matroid equivalences. -/
def finFreeProductCongrEquiv :
    ∀ {k : ℕ} {E : Fin k → Type u} {E' : Fin k → Type v}
      [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
      [∀ i, AddCommGroup (E' i)] [∀ i, Module F (E' i)] [∀ i, FiniteDimensional F (E' i)]
      {M : ∀ i, QMatroid F (E i)} {N : ∀ i, QMatroid F (E' i)},
      (∀ i : Fin k, (M i).Equiv (N i)) →
      (finFreeProduct M).Equiv (finFreeProduct N)
  | 0, _, _, _, _, _, _, _, _, _, _, _ =>
      { toLinearEquiv :=
          { toFun := fun _ i ↦ Fin.elim0 i
            invFun := fun _ i ↦ Fin.elim0 i
            map_add' := fun _ _ ↦ by ext i; exact Fin.elim0 i
            map_smul' := fun _ _ ↦ by ext i; exact Fin.elim0 i
            left_inv := fun _ ↦ by ext i; exact Fin.elim0 i
            right_inv := fun _ ↦ by ext i; exact Fin.elim0 i }
        map_rk' := fun _ ↦ rfl }
  | _ + 1, E, E', _, _, _, _, _, _, _, _, e =>
      (QMatroid.comapEquiv _ (finSplitLastEquiv E)).trans <|
        (freeProductCongrEquiv (finFreeProductCongrEquiv (fun i ↦ e i.castSucc))
          (e (Fin.last _))).trans
          (QMatroid.comapEquiv _ (finSplitLastEquiv E')).symm

/-- The canonical flag `0 = W₀ ≤ W₁ ≤ ⋯ ≤ W_k = ⊤` in `∀ i : Fin k, E i`, where `W j` consists
of vectors vanishing at coordinates `i ≥ j`. -/
def finFreeProductChain {k : ℕ} (E : Fin k → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    Fin (k + 1) → Submodule F (finFreeProductSpace k E) := fun j ↦
  { carrier := {f | ∀ i : Fin k, j.1 ≤ i.1 → f i = 0}
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun hf hg i hi ↦ by simp [hf i hi, hg i hi]
    smul_mem' := fun c _ hf i hi ↦ by simp [hf i hi] }

theorem finFreeProductChain_zero {k : ℕ} (E : Fin k → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    finFreeProductChain (F := F) E 0 = ⊥ := by
  ext f; simp only [finFreeProductChain, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot, Fin.val_zero, zero_le,
    forall_const, funext_iff]; rfl

theorem finFreeProductChain_last {k : ℕ} (E : Fin k → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    finFreeProductChain (F := F) E (Fin.last k) = ⊤ := by
  ext f; simp only [finFreeProductChain, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
  intro i hi
  have hlt := i.isLt
  simp only [Fin.val_last] at hi
  omega

theorem finFreeProductChain_mono {k : ℕ} (E : Fin k → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    Monotone (finFreeProductChain (F := F) E) :=
  fun _ _ hij _ hf i hi ↦ hf i (le_trans hij hi)

theorem finFreeProductChain_strictMono {k : ℕ} (E : Fin k → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, Nontrivial (E i)] :
    StrictMono (finFreeProductChain (F := F) E) := by
  classical
  intro j₁ j₂ hj
  refine lt_of_le_of_ne (finFreeProductChain_mono E hj.le) fun heq ↦ ?_
  let idx : Fin k := ⟨j₁.1, by omega⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E idx)
  let f : ∀ i : Fin k, E i := fun i ↦ if h : i = idx then h ▸ v else 0
  have hf2 : f ∈ finFreeProductChain (F := F) E j₂ := fun i hi ↦ by
    have hne : i ≠ idx := fun h ↦ by subst h; change j₂.1 ≤ j₁.1 at hi; omega
    simp [f, hne]
  rw [← heq] at hf2
  have hf1 : f idx = 0 := hf2 idx le_rfl
  simp only [f, ↓reduceDIte] at hf1
  exact hv hf1

private def minorRestrictEquiv {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) {A B C : Submodule F E} (_hAB : A ≤ B) (hBC : B ≤ C) :
    (minor (M.restrict C) (A.comap C.subtype) (B.comap C.subtype)).Equiv (minor M A B) := by
  let eB : ↥(B.comap C.subtype) ≃ₗ[F] B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hBC x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine minorEquivOfSubmoduleEquiv eB ?_ ?_ ?_
  · ext ⟨x, hxB⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, LinearEquiv.coe_coe]
    refine ⟨fun ⟨⟨⟨u, _⟩, _⟩, huA, hux⟩ ↦ ?_, fun hxA ↦ ⟨⟨⟨x, hBC hxB⟩, hxB⟩, hxA, rfl⟩⟩
    have hEq : u = x := congrArg Subtype.val hux; rwa [← hEq]
  · rw [QMatroid.restrict_rk_apply]; congr 1; ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun ⟨hxA, hxB⟩ ↦ ⟨⟨x, hBC hxB⟩, ⟨hxA, hxB⟩, rfl⟩,
      fun ⟨⟨_, _⟩, ⟨huA, huB⟩, hux⟩ ↦ hux ▸ ⟨huA, huB⟩⟩
  · intro S; rw [QMatroid.restrict_rk_apply]; congr 1; ext x
    simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨⟨⟨u, huC⟩, huB⟩, huS, rfl⟩, rfl⟩
      exact ⟨⟨u, huC⟩, ⟨⟨⟨u, huC⟩, huB⟩, huS, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨u, huC⟩, huB⟩, huS, rfl⟩, rfl⟩
      exact ⟨⟨u, huB⟩, ⟨⟨⟨u, huC⟩, huB⟩, huS, rfl⟩, rfl⟩

private def minorTopEquivContract {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) (A : Submodule F E) :
    (minor M A ⊤).Equiv (M.contract A) := by
  have hmapA : (A.comap (⊤ : Submodule F E).subtype).map Submodule.topEquiv.toLinearMap = A := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.coe_coe, Submodule.topEquiv_apply]
    exact ⟨fun ⟨⟨_, _⟩, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩
  let eQ := Submodule.Quotient.equiv _ _ Submodule.topEquiv hmapA
  refine { toLinearEquiv := eQ, map_rk' := fun U ↦ ?_ }
  rw [minor_rk_apply, QMatroid.contract_rk_apply, inf_top_eq]
  congr 2; ext x
  simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.subtype_apply,
    Submodule.mkQ_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨q, hqU, hq⟩
    refine ⟨⟨x, trivial⟩, ?_, rfl⟩
    have heq : eQ (Submodule.Quotient.mk ⟨x, trivial⟩) = Submodule.Quotient.mk x := rfl
    exact eQ.injective (heq.trans hq.symm) ▸ hqU
  · rintro ⟨⟨v, _⟩, hvU, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨v, trivial⟩, hvU, rfl⟩

private def minorCongrEquiv {E E' : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']
    {M : QMatroid F E} {N : QMatroid F E'} (e : M.Equiv N) {A B : Submodule F E} (hAB : A ≤ B) :
    (minor M A B).Equiv
      (minor N (A.map e.toLinearEquiv.toLinearMap) (B.map e.toLinearEquiv.toLinearMap)) := by
  let eB := Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective B
  refine minorEquivOfSubmoduleEquiv eB ?_ ?_ ?_
  · ext ⟨y, hyB⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨⟨x, _⟩, hxA, hxy⟩ ↦ ⟨x, hxA, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxA, hxy⟩ ↦ ⟨⟨x, hAB hxA⟩, hxA, Subtype.ext hxy⟩⟩
  · rw [inf_eq_left.mpr hAB, inf_eq_left.mpr (Submodule.map_mono hAB), e.map_rk A]
  · intro S
    have hmap : (S.map eB.toLinearMap).map (B.map e.toLinearEquiv.toLinearMap).subtype =
        (S.map B.subtype).map e.toLinearEquiv.toLinearMap := by
      ext y
      simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩; exact ⟨x, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩
        exact ⟨eB ⟨x, hxB⟩, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩
    rw [hmap, e.map_rk]

private def minorFreeProductProdBotEquiv {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (A B : Submodule F E₁) :
    (minor (freeProduct M₁ M₂)
      (A.prod (⊥ : Submodule F E₂)) (B.prod (⊥ : Submodule F E₂))).Equiv (minor M₁ A B) := by
  let eB : ↥(B.prod (⊥ : Submodule F E₂)) ≃ₗ[F] B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
      invFun := fun x ↦ ⟨(x.1, 0), x.2, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, y⟩, _, hy⟩ ↦ by
        change y ∈ (⊥ : Submodule F E₂) at hy; rw [Submodule.mem_bot] at hy; subst hy; rfl
      right_inv := fun _ ↦ rfl }
  refine minorEquivOfSubmoduleEquiv eB ?_ ?_ ?_
  · ext ⟨x, hxB⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_prod, Submodule.mem_bot, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨⟨u, _⟩, _, _⟩, ⟨huA, _⟩, hux⟩
      have hEq : u = x := congrArg Subtype.val hux; rwa [← hEq]
    · intro hxA; exact ⟨⟨(x, 0), hxB, rfl⟩, ⟨hxA, rfl⟩, rfl⟩
  · have hinf : A.prod (⊥ : Submodule F E₂) ⊓ B.prod ⊥ = (A ⊓ B).prod ⊥ := by
      ext ⟨x, y⟩; simp
    rw [hinf, freeProduct_rk_prod_bot]
  · intro S
    have hmap : S.map (B.prod (⊥ : Submodule F E₂)).subtype =
        ((S.map eB.toLinearMap).map B.subtype).prod (⊥ : Submodule F E₂) := by
      ext ⟨x, y⟩
      simp only [Submodule.mem_map, Submodule.subtype_apply, Submodule.mem_prod,
        Submodule.mem_bot, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨⟨⟨u, v⟩, huB, hv0⟩, hmem, huv⟩
        change v ∈ (⊥ : Submodule F E₂) at hv0
        rw [Submodule.mem_bot] at hv0; subst hv0
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        exact ⟨⟨⟨u, huB⟩, ⟨⟨(u, 0), huB, rfl⟩, hmem, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨u, huB⟩, ⟨⟨⟨a, b⟩, haB, hb0⟩, hmem, hau⟩, hux⟩, rfl⟩
        change b ∈ (⊥ : Submodule F E₂) at hb0
        rw [Submodule.mem_bot] at hb0; subst hb0
        have hEq : a = x := (congrArg Subtype.val hau).trans hux
        subst hEq
        exact ⟨⟨(a, 0), haB, rfl⟩, hmem, rfl⟩
    rw [hmap, freeProduct_rk_prod_bot]

private lemma finSplitLast_map_chain_castSucc {k : ℕ} (E : Fin (k + 1) → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] (j : Fin (k + 1)) :
    (finFreeProductChain (F := F) E j.castSucc).map (finSplitLastEquiv E).toLinearMap =
      (finFreeProductChain (F := F) (fun i ↦ E i.castSucc) j).prod
        (⊥ : Submodule F (E (Fin.last k))) := by
  ext ⟨g, y⟩
  simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨f, hf, hfg⟩
    rcases Prod.mk.inj hfg with ⟨rfl, rfl⟩
    exact ⟨fun i hi ↦ hf i.castSucc hi, hf (Fin.last k) (by simp; omega)⟩
  · rintro ⟨hg, rfl⟩
    refine ⟨Fin.snoc g 0, fun i hi ↦ ?_, ?_⟩
    · revert hi
      refine Fin.lastCases ?_ (fun r hr ↦ ?_) i
      · intro _; simp
      · simpa using hg r hr
    · exact Prod.ext (by ext r; simp [finSplitLastEquiv]) (by simp [finSplitLastEquiv])

/-- Each consecutive minor along the canonical flag of `finFreeProduct M` is isomorphic to `M i`. -/
theorem finFreeProduct_minor_chain_isEquiv :
    ∀ {k : ℕ} {E : Fin k → Type u} [∀ i, AddCommGroup (E i)]
      [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
      (M : ∀ i : Fin k, QMatroid F (E i)) (i : Fin k),
      (minor (finFreeProduct M)
        (finFreeProductChain (F := F) E i.castSucc)
        (finFreeProductChain (F := F) E i.succ)).IsEquiv (M i)
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | k + 1, E, _, _, _, M, i => by
      let eSplit := QMatroid.comapEquiv
        (freeProduct (finFreeProduct (fun r ↦ M r.castSucc)) (M (Fin.last k)))
        (finSplitLastEquiv E)
      have heSplit : eSplit.toLinearEquiv = finSplitLastEquiv E := rfl
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hA : (finFreeProductChain (F := F) E (Fin.last k).castSucc).map
            (finSplitLastEquiv E).toLinearMap =
            LinearMap.range (LinearMap.inl F (finFreeProductSpace k (fun r ↦ E r.castSucc))
              (E (Fin.last k))) := by
          rw [finSplitLast_map_chain_castSucc, finFreeProductChain_last]
          ext ⟨x, y⟩
          simp only [Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot,
            LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq]
          exact ⟨fun hy ↦ ⟨x, rfl, hy.symm⟩, fun ⟨_, _, hy⟩ ↦ hy.symm⟩
        have hB : (finFreeProductChain (F := F) E (Fin.last k).succ).map
            (finSplitLastEquiv E).toLinearMap = ⊤ := by
          rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, finFreeProductChain_last,
            Submodule.map_top, LinearEquiv.range]
        change (minor (finFreeProduct M) _ _).IsEquiv (M (Fin.last k))
        have hStep' := minorCongrEquiv eSplit
          (finFreeProductChain_mono (F := F) E (Fin.castSucc_le_succ (Fin.last k)))
        change (minor (finFreeProduct M) _ _).Equiv
          (minor _
            ((finFreeProductChain E (Fin.last k).castSucc).map eSplit.toLinearEquiv.toLinearMap)
            ((finFreeProductChain E (Fin.last k).succ).map eSplit.toLinearEquiv.toLinearMap))
          at hStep'
        rw [heSplit, hA, hB] at hStep'
        exact ⟨hStep'.trans ((minorTopEquivContract _ _).trans (freeProductContractInlEquiv _ _))⟩
      · set A := finFreeProductChain (F := F) (fun r ↦ E r.castSucc) j.castSucc
        set B := finFreeProductChain (F := F) (fun r ↦ E r.castSucc) j.succ
        have hStep' := minorCongrEquiv eSplit
          (finFreeProductChain_mono (F := F) E (Fin.castSucc_le_succ j.castSucc))
        change (minor (finFreeProduct M) _ _).Equiv
          (minor _
            ((finFreeProductChain E j.castSucc.castSucc).map eSplit.toLinearEquiv.toLinearMap)
            ((finFreeProductChain E j.castSucc.succ).map eSplit.toLinearEquiv.toLinearMap))
          at hStep'
        rw [heSplit, finSplitLast_map_chain_castSucc,
          show j.castSucc.succ = j.succ.castSucc from rfl,
          finSplitLast_map_chain_castSucc] at hStep'
        have eBot := minorFreeProductProdBotEquiv
          (finFreeProduct (fun r ↦ M r.castSucc)) (M (Fin.last k)) A B
        exact QMatroid.IsEquiv.trans ⟨hStep'.trans eBot⟩
          (finFreeProduct_minor_chain_isEquiv (fun r ↦ M r.castSucc) j)

end AssociativityAndIterated

/-! ### 3. Free Product vs. Direct Sum -/

section FreeProductVsDirectSum

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Proposition 4.7: if `M₁.rank = 0` or `nullity M₂ ⊤ = 0`, then `M₁ □ M₂ = M₁ ⊕ M₂`. -/
theorem freeProduct_eq_directSum_of_rank_zero_or_nullity_zero
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (h : M₁.rank = 0 ∨ nullity M₂ ⊤ = 0) :
    freeProduct M₁ M₂ = M₁.directSum M₂ := by
  refine QMatroid.ext_rk fun X ↦ ?_
  rcases h with h1 | h2
  · have hM₁_zero : ∀ A : Submodule F E₁, M₁.rk A = 0 := fun A ↦ by
      have := M₁.rk_le_rank A; omega
    have hfp : (freeProduct M₁ M₂).rk X = M₂.rk (sndProj X) := by
      rw [freeProduct_rk_eq_min, h1, hM₁_zero, zero_add, zero_add]
      exact min_eq_right (M₂.rk_le_finrank _)
    rw [hfp, QMatroid.directSum_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨Y, hYX, hEq⟩ := (M₁.liftFst E₂).exists_le_union_rk_eq (QMatroid.liftSnd E₁ M₂) X
      rw [hEq, QMatroid.liftFst_rk_apply, QMatroid.liftSnd_rk_apply, hM₁_zero, zero_add,
        ← sndProj_def]
      have hsub := M₂.rk_sub_le_rk_sup_add_finrank (sndProj_mono hYX)
      have hX := finrank_eq_finrank_fstInfInl_add_finrank_sndProj X
      have hY := finrank_eq_finrank_fstInfInl_add_finrank_sndProj Y
      have hfst : Module.finrank F (fstInfInl Y) ≤ Module.finrank F (fstInfInl X) :=
        Submodule.finrank_mono (fstInfInl_mono hYX)
      omega
    · have hle := (M₁.liftFst E₂).union_rk_le (QMatroid.liftSnd E₁ M₂) (le_refl X)
      rw [QMatroid.liftFst_rk_apply, QMatroid.liftSnd_rk_apply, hM₁_zero, zero_add, Nat.sub_self,
        add_zero, ← sndProj_def] at hle
      exact hle
  · have hM₂_free : ∀ B : Submodule F E₂, M₂.rk B = Module.finrank F B := fun B ↦ by
      have hnull : nullity M₂ B ≤ nullity M₂ ⊤ := nullity_mono M₂ le_top
      rw [h2, Nat.le_zero, nullity_apply] at hnull
      have := M₂.rk_le_finrank B; omega
    have hfp : (freeProduct M₁ M₂).rk X = M₁.rk (fstInfInl X) + Module.finrank F (sndProj X) := by
      rw [freeProduct_rk_apply, hM₂_free, nullity_apply, hM₂_free, Nat.sub_self, Nat.min_zero,
        add_zero]
    rw [hfp, QMatroid.directSum_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨Y, hYX, hEq⟩ := (M₁.liftFst E₂).exists_le_union_rk_eq (QMatroid.liftSnd E₁ M₂) X
      rw [hEq, QMatroid.liftFst_rk_apply, QMatroid.liftSnd_rk_apply, hM₂_free, ← sndProj_def]
      have h1' : M₁.rk (fstInfInl Y) ≤ M₁.rk (Y.map (LinearMap.fst F E₁ E₂)) :=
        M₁.rk_mono fun x hx ↦ ⟨(x, 0), (mem_fstInfInl_iff Y x).mp hx, rfl⟩
      have hsub := M₁.rk_sub_le_rk_sup_add_finrank (fstInfInl_mono hYX)
      have hX := finrank_eq_finrank_fstInfInl_add_finrank_sndProj X
      have hY := finrank_eq_finrank_fstInfInl_add_finrank_sndProj Y
      have hYX_dim : Module.finrank F Y ≤ Module.finrank F X := Submodule.finrank_mono hYX
      omega
    · set Y := (fstInfInl X).prod (⊥ : Submodule F E₂)
      have hYX : Y ≤ X := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        change y ∈ (⊥ : Submodule F E₂) at hy
        rw [Submodule.mem_bot] at hy; subst hy
        exact (mem_fstInfInl_iff X x).mp hx
      have hle := (M₁.liftFst E₂).union_rk_le (QMatroid.liftSnd E₁ M₂) hYX
      rw [QMatroid.liftFst_rk_prod, QMatroid.liftSnd_rk_prod, QMatroid.rk_bot, add_zero] at hle
      have hdimY : Module.finrank F Y = Module.finrank F (fstInfInl X) := by
        rw [finrank_submodule_prod, finrank_bot, add_zero]
      have hX := finrank_eq_finrank_fstInfInl_add_finrank_sndProj X
      omega

end FreeProductVsDirectSum

/-! ### 4. Weak Ordering, Maximality of the Free Product, and Example 4.15 -/

section WeakOrderBasic

variable {F : Type*} [DivisionRing F]

/-- Reflexivity of the weak ordering `WeakLe`. -/
theorem weakLe_refl {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) : WeakLe M M :=
  (weakLe_def _ _).mpr ⟨OrderIso.refl _, (isWeakIso_def _ _ _).mpr fun _ ↦ le_rfl⟩

/-- Transitivity of the weak ordering `WeakLe`. -/
theorem weakLe_trans {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {M₃ : QMatroid F E₃}
    (h₃₂ : WeakLe M₃ M₂) (h₂₁ : WeakLe M₂ M₁) : WeakLe M₃ M₁ := by
  rw [weakLe_def] at h₃₂ h₂₁ ⊢
  rcases h₃₂ with ⟨τ₂, hτ₂⟩; rcases h₂₁ with ⟨τ₁, hτ₁⟩
  rw [isWeakIso_def] at hτ₁ hτ₂
  exact ⟨τ₁.trans τ₂, (isWeakIso_def _ _ _).mpr fun X ↦ (hτ₂ (τ₁ X)).trans (hτ₁ X)⟩

/-- Any $q$-matroid equivalence induces a weak isomorphism. -/
theorem weakLe_of_isEquiv {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    WeakLe M₂ M₁ := by
  rcases h with ⟨e⟩
  exact (weakLe_def _ _).mpr ⟨linearEquivSubmoduleOrderIso e.toLinearEquiv,
    (isWeakIso_def _ _ _).mpr fun X ↦ (e.map_rk X).le⟩

/-- Invariance of `WeakLe` under $q$-matroid isomorphism on the left. -/
theorem weakLe_of_isEquiv_left {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {M₃ : QMatroid F E₃}
    (heq : M₁.IsEquiv M₂) (hle : WeakLe M₁ M₃) : WeakLe M₂ M₃ :=
  weakLe_trans (weakLe_of_isEquiv heq) hle

/-- Invariance of `WeakLe` under $q$-matroid isomorphism on the right. -/
theorem weakLe_of_isEquiv_right {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {M₃ : QMatroid F E₃}
    (hle : WeakLe M₁ M₂) (heq : M₂.IsEquiv M₃) : WeakLe M₁ M₃ :=
  weakLe_trans hle (weakLe_of_isEquiv heq.symm)

end WeakOrderBasic

section CyclicClosureAndWeakMaps

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma finrank_sup_map_mkQ_add_finrank_inf (X Z : Submodule F E) :
    Module.finrank F ↥((X ⊔ Z).map Z.mkQ) + Module.finrank F ↥(X ⊓ Z) = Module.finrank F X := by
  let f : ↥(X ⊔ Z) →ₗ[F] E ⧸ Z := Z.mkQ.comp (X ⊔ Z).subtype
  have hrange : LinearMap.range f = (X ⊔ Z).map Z.mkQ := by
    ext q; simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hker : (LinearMap.ker f).map (X ⊔ Z).subtype = Z := by
    ext x; simp only [f, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Subtype.exists]
    exact ⟨fun ⟨_, _, hxZ, hax⟩ ↦ hax ▸ hxZ, fun hxZ ↦ ⟨x, Submodule.mem_sup_right hxZ, hxZ, rfl⟩⟩
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F Z :=
    (Submodule.equivMapOfInjective _ (X ⊔ Z).injective_subtype _).finrank_eq.trans
      (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hdim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq X Z
  omega

/-- Lemma 4.11 (`lem:cyccl_ineq`): replacing `Y` by `M.cyc (M.closure Y)` does not increase
`M.rk Y + dim((X + Y)/Y)`. -/
theorem rk_add_finrank_quot_ge_cyc_closure (M : QMatroid F E) (X Y : Submodule F E) :
    M.rk (M.cyc (M.closure Y)) +
        Module.finrank F ↥((X ⊔ M.cyc (M.closure Y)).map (M.cyc (M.closure Y)).mkQ) ≤
      M.rk Y + Module.finrank F ↥((X ⊔ Y).map Y.mkQ) := by
  have h1 := finrank_sup_map_mkQ_add_finrank_inf X Y
  have h2 := finrank_sup_map_mkQ_add_finrank_inf X (M.closure Y)
  have h3 := finrank_sup_map_mkQ_add_finrank_inf X (M.cyc (M.closure Y))
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq X (M.closure Y)
  have hmod3 := Submodule.finrank_sup_add_finrank_inf_eq X (M.cyc (M.closure Y))
  have hinf_le : Module.finrank F ↥(X ⊓ Y) ≤ Module.finrank F ↥(X ⊓ M.closure Y) :=
    Submodule.finrank_mono (inf_le_inf_left X (M.le_closure Y))
  have hsup_le : Module.finrank F ↥(X ⊔ M.cyc (M.closure Y)) ≤
      Module.finrank F ↥(X ⊔ M.closure Y) :=
    Submodule.finrank_mono (sup_le_sup_left (M.cyc_le (M.closure Y)) X)
  have hcl_rk : M.rk (M.closure Y) = M.rk Y := M.rk_closure Y
  have hcyc_rk := M.rk_add_finrank_cyc (M.closure Y)
  omega

/-- Lemma 4.14 (`lem:cyc_flat_weak_map`): if every cyclic flat of `M₁` is a cyclic flat of `M₂`
with the same rank, then the identity map is a weak isomorphism from `M₁` to `M₂`. -/
theorem id_isWeakIso_of_cyclicFlat_subset {M₁ M₂ : QMatroid F E}
    (hZ : ∀ Z : Submodule F E, M₁.IsCyclicFlat Z → M₂.IsCyclicFlat Z)
    (hrk : ∀ Z : Submodule F E, M₁.IsCyclicFlat Z → M₁.rk Z = M₂.rk Z) :
    IsWeakIso M₁ M₂ (OrderIso.refl _) := by
  rw [isWeakIso_def]
  intro X
  obtain ⟨Z, hZ₁, hEq⟩ := M₁.exists_isCyclicFlat_rk_eq X
  rw [OrderIso.refl_apply, hEq, hrk Z hZ₁, M₂.rk_eq_sInf_isCyclicFlat X]
  exact Nat.sInf_le ⟨Z, hZ Z hZ₁, rfl⟩

end CyclicClosureAndWeakMaps

section MaximalityFreeProduct

variable {F : Type*} [DivisionRing F]

/-- Two-factor maximality (Theorem 4.12 for `k = 2`): any linear splitting
`e : (A × (E ⧸ A)) ≃ₗ[F] E` respecting the inclusion of `A` and projection onto `E ⧸ A`
induces a weak isomorphism from `(M | A) □ (M / A)` to `M`. -/
theorem freeProduct_restrict_contract_weakIso {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) (A : Submodule F E)
    (e : (A × (E ⧸ A)) ≃ₗ[F] E)
    (he_inl : ∀ a : A, e (a, 0) = a.1)
    (he_mkQ : ∀ p : A × (E ⧸ A), A.mkQ (e p) = p.2) :
    IsWeakIso (freeProduct (M.restrict A) (M.contract A)) M
      (linearEquivSubmoduleOrderIso e) := by
  rw [isWeakIso_def]
  intro X
  set W : Submodule F E := X.map e.toLinearMap
  have hfst : (fstInfInl X).map A.subtype = W ⊓ A := by
    ext x
    simp only [Submodule.mem_map, Submodule.subtype_apply, mem_fstInfInl_iff, Submodule.mem_inf,
      W, LinearEquiv.coe_coe]
    refine ⟨fun ⟨a, haX, hax⟩ ↦ hax ▸ ⟨⟨(a, 0), haX, he_inl a⟩, a.2⟩,
      fun ⟨⟨p, hpX, hpx⟩, hxA⟩ ↦ ?_⟩
    have hp : p = (⟨x, hxA⟩, 0) := e.injective (by rw [hpx, he_inl])
    subst hp; exact ⟨⟨x, hxA⟩, hpX, rfl⟩
  have hsnd_comap : (sndProj X).comap A.mkQ = W ⊔ A := by
    ext x
    simp only [Submodule.mem_comap, mem_sndProj_iff, W, Submodule.mem_sup, Submodule.mem_map,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨a, haX⟩
      have hdiff : x - e (a, A.mkQ x) ∈ A := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, he_mkQ, sub_self]
      exact ⟨e (a, A.mkQ x), ⟨(a, A.mkQ x), haX, rfl⟩, x - e (a, A.mkQ x), hdiff, by abel⟩
    · rintro ⟨_, ⟨⟨a, q⟩, haqX, rfl⟩, b, hbA, rfl⟩
      have hq : A.mkQ (e (a, q) + b) = q := by
        rw [map_add, he_mkQ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr hbA,
          add_zero]
      rw [hq]; exact ⟨a, haqX⟩
  have hsnd_eq : sndProj X = W.map A.mkQ := by
    ext q
    simp only [mem_sndProj_iff, Submodule.mem_map, W, LinearEquiv.coe_coe]
    exact ⟨fun ⟨a, haX⟩ ↦ ⟨e (a, q), ⟨(a, q), haX, rfl⟩, he_mkQ (a, q)⟩,
      fun ⟨_, ⟨⟨a, r⟩, harX, rfl⟩, hrq⟩ ↦ by rw [he_mkQ] at hrq; subst hrq; exact ⟨a, harX⟩⟩
  have hdim_snd :
      Module.finrank F (sndProj X) + Module.finrank F ↥(W ⊓ A) = Module.finrank F W := by
    let f : W →ₗ[F] E ⧸ A := A.mkQ.comp W.subtype
    have hrange : LinearMap.range f = sndProj X := by
      rw [hsnd_eq]; ext q
      simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_map, Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    have hker : (LinearMap.ker f).map W.subtype = W ⊓ A := by
      ext x
      simp only [f, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_inf, Subtype.exists]
      exact ⟨fun ⟨a, haW, haA, hax⟩ ↦ hax ▸ ⟨haW, haA⟩, fun ⟨hxW, hxA⟩ ↦ ⟨x, hxW, hxA, rfl⟩⟩
    have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F ↥(W ⊓ A) :=
      (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.trans
        (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
    have hdim := LinearMap.finrank_range_add_finrank_ker f
    rwa [hrange, hker_dim] at hdim
  rw [linearEquivSubmoduleOrderIso_apply, freeProduct_rk_eq_min]
  change M.rk W ≤ _
  refine le_min ?_ ?_
  · rw [QMatroid.restrict_rk_apply, hfst]
    have hsub := M.rk_sub_le_rk_sup_add_finrank (inf_le_left : W ⊓ A ≤ W)
    omega
  · rw [QMatroid.rank_def, QMatroid.restrict_rk_apply, Submodule.map_top, Submodule.range_subtype,
      QMatroid.contract_rk_apply, hsnd_comap]
    have hA_le : M.rk A ≤ M.rk (W ⊔ A) := M.rk_mono le_sup_right
    have hW_le : M.rk W ≤ M.rk (W ⊔ A) := M.rk_mono le_sup_left
    omega

private lemma exists_split_linearEquiv {E : Type*} [AddCommGroup E] [Module F E]
    (A : Submodule F E) :
    ∃ e : (A × (E ⧸ A)) ≃ₗ[F] E,
      (∀ a : A, e (a, 0) = a.1) ∧ (∀ p : A × (E ⧸ A), A.mkQ (e p) = p.2) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl A
  let fK : K →ₗ[F] E ⧸ A := A.mkQ.comp K.subtype
  have hfK_bij : Function.Bijective fK := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨k, hkK⟩ hk
      have hk0 : k ∈ A ⊓ K := ⟨(Submodule.Quotient.mk_eq_zero A).mp hk, hkK⟩
      rw [hK.inf_eq_bot, Submodule.mem_bot] at hk0
      exact Subtype.ext hk0
    · intro q
      rcases Submodule.Quotient.mk_surjective A q with ⟨x, rfl⟩
      have hx : x ∈ A ⊔ K := by rw [hK.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨a, haA, k, hkK, rfl⟩
      refine ⟨⟨k, hkK⟩, ?_⟩
      change A.mkQ k = A.mkQ (a + k)
      simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr haA, zero_add]
  let eK : (E ⧸ A) ≃ₗ[F] K := (LinearEquiv.ofBijective fK hfK_bij).symm
  have heK_mkQ : ∀ q : E ⧸ A, A.mkQ (eK q).1 = q := fun q ↦
    (LinearEquiv.ofBijective fK hfK_bij).apply_symm_apply q
  let eFun : (A × (E ⧸ A)) →ₗ[F] E := A.subtype.coprod (K.subtype.comp eK.toLinearMap)
  have heFun_bij : Function.Bijective eFun := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨a, q⟩ hp
      have hsum : a.1 + (eK q).1 = 0 := hp
      have hq0 : q = 0 := by
        have h := congrArg A.mkQ hsum
        rw [map_add, map_zero, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr a.2,
          zero_add, heK_mkQ] at h
        exact h
      subst hq0
      exact Prod.ext (Subtype.ext (by simpa using hsum)) rfl
    · intro x
      have hx : x ∈ A ⊔ K := by rw [hK.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨a, haA, k, hkK, rfl⟩
      refine ⟨(⟨a, haA⟩, A.mkQ k), ?_⟩
      have hk_eq : eK (A.mkQ k) = ⟨k, hkK⟩ :=
        (LinearEquiv.ofBijective fK hfK_bij).symm_apply_apply ⟨k, hkK⟩
      change a + (eK (A.mkQ k)).1 = a + k; rw [hk_eq]
  refine ⟨LinearEquiv.ofBijective eFun heFun_bij, fun a ↦ ?_, fun ⟨a, q⟩ ↦ ?_⟩
  · change a.1 + (eK 0).1 = a.1; simp
  · change A.mkQ (a.1 + (eK q).1) = q
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr a.2, zero_add, heK_mkQ]

/-- Two-factor weak ordering bound: `M ⪯ (M | A) □ (M / A)` for every subspace `A`. -/
theorem weakLe_freeProduct_restrict_contract {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) (A : Submodule F E) :
    WeakLe M (freeProduct (M.restrict A) (M.contract A)) := by
  obtain ⟨e, he_inl, he_mkQ⟩ := exists_split_linearEquiv (F := F) A
  exact (weakLe_def _ _).mpr ⟨linearEquivSubmoduleOrderIso e,
    freeProduct_restrict_contract_weakIso M A e he_inl he_mkQ⟩

private lemma freeProduct_isWeakIso_prodCongr {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [FiniteDimensional F E₁']
    [AddCommGroup E₂'] [Module F E₂'] [FiniteDimensional F E₂']
    {M₁ : QMatroid F E₁} {N₁ : QMatroid F E₁'} {M₂ : QMatroid F E₂} {N₂ : QMatroid F E₂'}
    (e₁ : E₁ ≃ₗ[F] E₁') (e₂ : E₂ ≃ₗ[F] E₂')
    (h₁ : IsWeakIso M₁ N₁ (linearEquivSubmoduleOrderIso e₁))
    (h₂ : IsWeakIso M₂ N₂ (linearEquivSubmoduleOrderIso e₂)) :
    IsWeakIso (freeProduct M₁ M₂) (freeProduct N₁ N₂)
      (linearEquivSubmoduleOrderIso (e₁.prodCongr e₂)) := by
  rw [isWeakIso_def] at h₁ h₂ ⊢
  intro X
  have hrank : N₁.rank ≤ M₁.rank := by
    have htop := h₁ ⊤
    rw [linearEquivSubmoduleOrderIso_apply, Submodule.map_top, LinearEquiv.range,
      QMatroid.rk_top, QMatroid.rk_top] at htop
    exact htop
  rw [linearEquivSubmoduleOrderIso_apply, freeProduct_rk_eq_min, freeProduct_rk_eq_min,
    fstInfInl_map_prodCongr, sndProj_map_prodCongr,
    ← (Submodule.equivMapOfInjective _ e₂.injective (sndProj X)).finrank_eq]
  exact min_le_min (Nat.add_le_add_right (h₁ (fstInfInl X)) _)
    (Nat.add_le_add hrank (h₂ (sndProj X)))

/-- Theorem 4.12 (`thm:free_prod_is_maximal`): for any chain `⊥ = V₀ ≤ V₁ ≤ ⋯ ≤ V_k = ⊤` in `E`,
there exists a linear equivalence from the ground space of the $k$-fold free product of the
consecutive minors `M[V_i, V_{i+1}]` to `E` that induces a weak isomorphism to `M`. -/
theorem freeProduct_weakMap_of_chain {k : ℕ} {E : Type u}
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) (V : Fin (k + 1) → Submodule F E)
    (h0 : V 0 = ⊥) (hlast : V (Fin.last k) = ⊤) (hmono : Monotone V) :
    ∃ e : finFreeProductSpace k
        (fun i : Fin k ↦ ↥(V i.succ) ⧸ (V i.castSucc).comap (V i.succ).subtype) ≃ₗ[F] E,
      IsWeakIso (finFreeProduct (fun i : Fin k ↦ minor M (V i.castSucc) (V i.succ))) M
        (linearEquivSubmoduleOrderIso e) := by
  induction k generalizing E with
  | zero =>
      have hbot_top : (⊥ : Submodule F E) = ⊤ := h0.symm.trans hlast
      let e : finFreeProductSpace 0
          (fun i : Fin 0 ↦ ↥(V i.succ) ⧸ (V i.castSucc).comap (V i.succ).subtype) ≃ₗ[F] E :=
        { toFun := fun _ ↦ 0
          invFun := fun _ i ↦ Fin.elim0 i
          map_add' := fun _ _ ↦ (add_zero 0).symm
          map_smul' := fun _ _ ↦ (smul_zero _).symm
          left_inv := fun _ ↦ by ext i; exact Fin.elim0 i
          right_inv := fun x ↦ by
            have hx : x ∈ (⊥ : Submodule F E) := by rw [hbot_top]; trivial
            rw [Submodule.mem_bot] at hx; exact hx.symm }
      refine ⟨e, (isWeakIso_def _ _ _).mpr fun X ↦ ?_⟩
      have hX_bot : X.map e.toLinearMap = ⊥ := by
        ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_bot]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, X.zero_mem, hx.symm⟩⟩
      rw [linearEquivSubmoduleOrderIso_apply, hX_bot, M.rk_bot]; exact Nat.zero_le _
  | succ k ih =>
      set A := V (Fin.last k).castSucc
      set V' : Fin (k + 1) → Submodule F A := fun i ↦ (V i.castSucc).comap A.subtype
      have hV'0 : V' 0 = ⊥ := by
        ext ⟨x, _⟩
        simp only [V', Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot]
        change x ∈ V 0 ↔ (⟨x, _⟩ : A) = 0
        rw [h0, Submodule.mem_bot]
        exact ⟨fun hx ↦ Subtype.ext hx, fun h ↦ congrArg Subtype.val h⟩
      have hV'last : V' (Fin.last k) = ⊤ := by
        ext ⟨x, hxA⟩
        simp only [V', Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_top, iff_true]
        exact hxA
      have hV'mono : Monotone V' := fun _ _ hij ↦
        Submodule.comap_mono (hmono (Fin.castSucc_le_castSucc_iff.mpr hij))
      obtain ⟨eL', hL'⟩ := ih (M.restrict A) V' hV'0 hV'last hV'mono
      have eMinor : ∀ i : Fin k,
          (minor M (V i.castSucc.castSucc) (V i.castSucc.succ)).Equiv
            (minor (M.restrict A) (V' i.castSucc) (V' i.succ)) := fun i ↦
        (minorRestrictEquiv M (hmono (Fin.castSucc_le_succ i.castSucc))
          (hmono (Fin.le_iff_val_le_val.mpr (by simp)))).symm
      let eCongr := finFreeProductCongrEquiv eMinor
      let eL := eCongr.toLinearEquiv.trans eL'
      have hL : IsWeakIso
          (finFreeProduct (fun i : Fin k ↦ minor M (V i.castSucc.castSucc) (V i.castSucc.succ)))
          (M.restrict A) (linearEquivSubmoduleOrderIso eL) := by
        rw [isWeakIso_def] at hL' ⊢
        intro X
        have h1 := hL' (X.map eCongr.toLinearEquiv.toLinearMap)
        rw [linearEquivSubmoduleOrderIso_apply, ← Submodule.map_comp] at h1
        exact h1.trans (eCongr.map_rk X).le
      have hlast_eq : V (Fin.last k).succ = ⊤ := hlast
      let eB_top : ↥(V (Fin.last k).succ) ≃ₗ[F] (⊤ : Submodule F E) :=
        { toFun := fun x ↦ ⟨x.1, trivial⟩
          invFun := fun x ↦ ⟨x.1, hlast_eq.symm ▸ x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eR_cast : (minor M A (V (Fin.last k).succ)).Equiv (minor M A ⊤) :=
        minorEquivOfSubmoduleEquiv eB_top (by
          ext ⟨x, hx⟩
          simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
            LinearEquiv.coe_coe]
          refine ⟨fun ⟨⟨u, _⟩, huA, hux⟩ ↦ ?_,
            fun hxA ↦ ⟨⟨x, hlast_eq.symm ▸ hx⟩, hxA, rfl⟩⟩
          have hEq : u = x := congrArg Subtype.val hux; rwa [← hEq])
          (by rw [hlast_eq]) (fun S ↦ by
            congr 1; ext x
            simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
            constructor
            · rintro ⟨_, ⟨⟨u, hu⟩, huS, rfl⟩, rfl⟩; exact ⟨⟨u, hu⟩, huS, rfl⟩
            · rintro ⟨⟨u, hu⟩, huS, rfl⟩; exact ⟨⟨u, trivial⟩, ⟨⟨u, hu⟩, huS, rfl⟩, rfl⟩)
      let eR := eR_cast.trans (minorTopEquivContract M A)
      have hR : IsWeakIso (minor M A (V (Fin.last k).succ)) (M.contract A)
          (linearEquivSubmoduleOrderIso eR.toLinearEquiv) :=
        (isWeakIso_def _ _ _).mpr fun U ↦ (eR.map_rk U).le
      obtain ⟨eSplit, he_inl, he_mkQ⟩ := exists_split_linearEquiv (F := F) A
      have hSplit := (isWeakIso_def _ _ _).mp
        (freeProduct_restrict_contract_weakIso M A eSplit he_inl he_mkQ)
      have hProd := (isWeakIso_def _ _ _).mp
        (freeProduct_isWeakIso_prodCongr eL eR.toLinearEquiv hL hR)
      let eFam := finSplitLastEquiv (F := F)
        (fun i : Fin (k + 1) ↦ ↥(V i.succ) ⧸ (V i.castSucc).comap (V i.succ).subtype)
      let eAll := (eFam.trans (eL.prodCongr eR.toLinearEquiv)).trans eSplit
      refine ⟨eAll, (isWeakIso_def _ _ _).mpr fun X ↦ ?_⟩
      have hcomp : X.map eAll.toLinearMap =
          ((X.map eFam.toLinearMap).map (eL.prodCongr eR.toLinearEquiv).toLinearMap).map
            eSplit.toLinearMap := by
        rw [← Submodule.map_comp, ← Submodule.map_comp]; rfl
      rw [linearEquivSubmoduleOrderIso_apply, hcomp]
      have hcomap_rk :
          (finFreeProduct (fun i : Fin (k + 1) ↦ minor M (V i.castSucc) (V i.succ))).rk X =
            (freeProduct
              (finFreeProduct
                (fun i : Fin k ↦ minor M (V i.castSucc.castSucc) (V i.castSucc.succ)))
              (minor M A (V (Fin.last k).succ))).rk (X.map eFam.toLinearMap) := by
        change ((freeProduct _ _).comap eFam).rk X = _
        exact QMatroid.comap_rk_apply _ eFam X
      rw [hcomap_rk]
      exact (hSplit _).trans (hProd (X.map eFam.toLinearMap))

/-- The poset $\mathcal{M}_q(M_0, \dots, M_{k-1})$ of $q$-matroids `M` admitting a strictly
increasing chain `⊥ = V₀ < V₁ < ⋯ < V_k = ⊤` whose consecutive minors are isomorphic to `M_i`
(Definition 4.10). -/
def InPosetMq {k : ℕ} {E_fam : Fin k → Type u}
    [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)]
    [∀ i, FiniteDimensional F (E_fam i)]
    (M_fam : ∀ i : Fin k, QMatroid F (E_fam i))
    {E : Type v} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) : Prop :=
  ∃ V : Fin (k + 1) → Submodule F E,
    V 0 = ⊥ ∧ V (Fin.last k) = ⊤ ∧ StrictMono V ∧
      ∀ i : Fin k, (minor M (V i.castSucc) (V i.succ)).IsEquiv (M_fam i)

theorem inPosetMq_def {k : ℕ} {E_fam : Fin k → Type u}
    [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)]
    [∀ i, FiniteDimensional F (E_fam i)]
    (M_fam : ∀ i : Fin k, QMatroid F (E_fam i))
    {E : Type v} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) :
    InPosetMq M_fam M ↔
      ∃ V : Fin (k + 1) → Submodule F E,
        V 0 = ⊥ ∧ V (Fin.last k) = ⊤ ∧ StrictMono V ∧
          ∀ i : Fin k, (minor M (V i.castSucc) (V i.succ)).IsEquiv (M_fam i) := by rfl

/-- The $k$-fold free product `finFreeProduct M_fam` belongs to $\mathcal{M}_q(M_0, \dots, M_{k-1})$
whenever every factor ground space is nontrivial. -/
theorem finFreeProduct_inPosetMq {k : ℕ} {E_fam : Fin k → Type u}
    [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)]
    [∀ i, FiniteDimensional F (E_fam i)] [∀ i, Nontrivial (E_fam i)]
    (M_fam : ∀ i : Fin k, QMatroid F (E_fam i)) :
    InPosetMq M_fam (finFreeProduct M_fam) :=
  ⟨finFreeProductChain (F := F) E_fam, finFreeProductChain_zero E_fam,
    finFreeProductChain_last E_fam, finFreeProductChain_strictMono E_fam,
    finFreeProduct_minor_chain_isEquiv M_fam⟩

/-- Corollary 4.13 (`cor:maximality_free_prod`): `finFreeProduct M_fam` is maximal in
$\mathcal{M}_q(M_0, \dots, M_{k-1})$ under the weak ordering $\preceq$. -/
theorem weakLe_finFreeProduct_of_inPosetMq {k : ℕ} {E_fam : Fin k → Type u}
    [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)]
    [∀ i, FiniteDimensional F (E_fam i)]
    (M_fam : ∀ i : Fin k, QMatroid F (E_fam i))
    {E : Type v} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {M : QMatroid F E} (hM : InPosetMq M_fam M) :
    WeakLe M (finFreeProduct M_fam) := by
  rcases hM with ⟨V, h0, hlast, hstrict, hminors⟩
  obtain ⟨e, he⟩ := freeProduct_weakMap_of_chain M V h0 hlast hstrict.monotone
  have hchoice : ∀ i : Fin k, (minor M (V i.castSucc) (V i.succ)).Equiv (M_fam i) :=
    fun i ↦ Classical.choice (hminors i)
  have hcongr : (finFreeProduct (fun i : Fin k ↦ minor M (V i.castSucc) (V i.succ))).IsEquiv
      (finFreeProduct M_fam) := ⟨finFreeProductCongrEquiv hchoice⟩
  exact weakLe_of_isEquiv_right ((weakLe_def _ _).mpr ⟨linearEquivSubmoduleOrderIso e, he⟩) hcongr

end MaximalityFreeProduct

/-! ### 5. Example 4.15: The Direct Sum Is Not Minimal in $\mathcal{M}_q(M, N)$ -/

section DirectSumNotMinimal

private lemma orderIso_finrank_le {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (τ : Submodule F E₁ ≃o Submodule F E₂) :
    ∀ n : ℕ, ∀ V : Submodule F E₁, Module.finrank F V = n → n ≤ Module.finrank F (τ V) := by
  intro n
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ n ih =>
      intro V hV
      obtain ⟨W, hWV, hWdim⟩ :=
        Submodule.exists_le_and_finrank_eq V (by omega : n ≤ Module.finrank F V)
      have hWlt : W < V := lt_of_le_of_ne hWV fun h ↦ by subst h; omega
      have hdim_lt := Submodule.finrank_lt_finrank_of_lt (τ.lt_iff_lt.mpr hWlt)
      have hIH := ih W hWdim
      omega

private lemma orderIso_finrank_eq {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (τ : Submodule F E₁ ≃o Submodule F E₂) (V : Submodule F E₁) :
    Module.finrank F (τ V) = Module.finrank F V := by
  have h1 := orderIso_finrank_le τ (Module.finrank F V) V rfl
  have h2 := orderIso_finrank_le τ.symm (Module.finrank F (τ V)) (τ V) rfl
  rw [τ.symm_apply_apply] at h2
  omega

private lemma finrank_comap_mkQ {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V : Submodule F E) (W : Submodule F (E ⧸ V)) :
    Module.finrank F ↥(W.comap V.mkQ) = Module.finrank F W + Module.finrank F V := by
  let g : ↥(W.comap V.mkQ) →ₗ[F] (E ⧸ V) := V.mkQ.comp (W.comap V.mkQ).subtype
  have hrange : LinearMap.range g = W := by
    ext q; simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Subtype.exists]
    refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hq ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective V q with ⟨x, rfl⟩; exact ⟨x, hq, rfl⟩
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

/-- Example 4.15 (`eg:dir_sum_not_minimal`): over any field `F`, with `U = U_{1,2}(F)`,
there exists a $q$-matroid `L` on `(Fin 2 → F) × (Fin 2 → F)` (constructed from a 3-element
partial 2-spread) whose restriction to and contraction by `A = ⊤ × ⊥` are both isomorphic to `U`,
satisfying `L ⪯ U ⊕ U` strictly (`¬ (U ⊕ U ⪯ L)`). -/
theorem directSum_not_minimal_in_Mq (F : Type*) [Field F] :
    let E₂ := Fin 2 → F
    let U := QMatroid.uniform F E₂ 1
    ∃ (L : QMatroid F (E₂ × E₂)) (A : Submodule F (E₂ × E₂)),
      A ≠ ⊥ ∧ A ≠ ⊤ ∧
      (L.restrict A).IsEquiv U ∧
      (L.contract A).IsEquiv U ∧
      WeakLe L (U.directSum U) ∧
      ¬ WeakLe (U.directSum U) L := by
  intro E₂ U
  let V₁ : Submodule F (E₂ × E₂) := (⊤ : Submodule F E₂).prod (⊥ : Submodule F E₂)
  let V₂ : Submodule F (E₂ × E₂) := (⊥ : Submodule F E₂).prod (⊤ : Submodule F E₂)
  let diagMap : E₂ →ₗ[F] E₂ × E₂ := LinearMap.prod LinearMap.id LinearMap.id
  have hdiag_inj : Function.Injective diagMap := fun _ _ h ↦ congrArg Prod.fst h
  let V₃ : Submodule F (E₂ × E₂) := LinearMap.range diagMap
  have hbot_prod : (⊥ : Submodule F E₂).prod (⊥ : Submodule F E₂) = ⊥ := by ext ⟨x, y⟩; simp
  have htop_prod : (⊤ : Submodule F E₂).prod (⊤ : Submodule F E₂) = ⊤ := by ext ⟨x, y⟩; simp
  have hdimE₂ : Module.finrank F E₂ = 2 := Module.finrank_fin_fun F
  have hdimE₄ : Module.finrank F (E₂ × E₂) = 4 := by rw [Module.finrank_prod, hdimE₂]
  have hdimV₁ : Module.finrank F V₁ = 2 := by
    rw [finrank_submodule_prod, finrank_top, finrank_bot, hdimE₂]
  have hdimV₂ : Module.finrank F V₂ = 2 := by
    rw [finrank_submodule_prod, finrank_top, finrank_bot, hdimE₂]
  have hdimV₃ : Module.finrank F V₃ = 2 := by
    rw [← (LinearEquiv.ofInjective diagMap hdiag_inj).finrank_eq, hdimE₂]
  have hinf12 : V₁ ⊓ V₂ = ⊥ := by ext ⟨x, y⟩; simp [V₁, V₂]
  have hinf13 : V₁ ⊓ V₃ = ⊥ := by
    ext ⟨x, y⟩; simp only [V₁, V₃, diagMap, Submodule.mem_inf, Submodule.mem_prod,
      Submodule.mem_top, true_and, Submodule.mem_bot, LinearMap.mem_range]
    refine ⟨fun ⟨hy, a, ha⟩ ↦ ?_, fun h ↦ by cases h; exact ⟨rfl, 0, rfl⟩⟩
    have hEq : (a, a) = (x, y) := ha; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact Prod.ext hy hy
  have hinf23 : V₂ ⊓ V₃ = ⊥ := by
    ext ⟨x, y⟩; simp only [V₂, V₃, diagMap, Submodule.mem_inf, Submodule.mem_prod,
      Submodule.mem_top, and_true, Submodule.mem_bot, LinearMap.mem_range]
    refine ⟨fun ⟨hx, a, ha⟩ ↦ ?_, fun h ↦ by cases h; exact ⟨rfl, 0, rfl⟩⟩
    have hEq : (a, a) = (x, y) := ha; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact Prod.ext hx hx
  let e1 : E₂ := ![1, 0]
  have he1_ne : e1 ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hne12 : V₁ ≠ V₂ := fun h ↦ by
    have hm : (e1, (0 : E₂)) ∈ V₁ := ⟨trivial, rfl⟩; rw [h] at hm; exact he1_ne hm.1
  have hne13 : V₁ ≠ V₃ := fun h ↦ by
    have hm : (e1, (0 : E₂)) ∈ V₁ := ⟨trivial, rfl⟩; rw [h] at hm
    rcases hm with ⟨a, ha⟩; have hEq : (a, a) = (e1, 0) := ha
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩; exact he1_ne (h1.symm.trans h2)
  have hne23 : V₂ ≠ V₃ := fun h ↦ by
    have hm : ((0 : E₂), e1) ∈ V₂ := ⟨rfl, trivial⟩; rw [h] at hm
    rcases hm with ⟨a, ha⟩; have hEq : (a, a) = (0, e1) := ha
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩; exact he1_ne (h2.symm.trans h1)
  let 𝒱 : Set (Submodule F (E₂ × E₂)) := {V₁, V₂, V₃}
  have h𝒱 : QMatroid.IsPartialSpread 2 𝒱 := by
    rw [QMatroid.isPartialSpread_iff]
    refine ⟨fun W hW ↦ by rcases hW with rfl | rfl | rfl; exacts [hdimV₁, hdimV₂, hdimV₃], ?_⟩
    rintro W₁ (rfl | rfl | rfl) W₂ (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · exact hinf12
    · exact hinf13
    · rw [inf_comm]; exact hinf12
    · exact absurd rfl hne
    · exact hinf23
    · rw [inf_comm]; exact hinf13
    · rw [inf_comm]; exact hinf23
    · exact absurd rfl hne
  let L : QMatroid F (E₂ × E₂) := QMatroid.ofPartialTwoSpread hdimE₄ h𝒱
  have hrU : U.rank = 1 := by
    rw [QMatroid.rank_def, QMatroid.uniform_rk_apply, finrank_top, hdimE₂]; rfl
  refine ⟨L, V₁, fun h ↦ by rw [h, finrank_bot] at hdimV₁; omega,
    fun h ↦ by rw [h, finrank_top, hdimE₄] at hdimV₁; omega, ?_, ?_, ?_, ?_⟩
  · let eRes : V₁ ≃ₗ[F] E₂ :=
      { toFun := fun x ↦ x.1.1, invFun := fun a ↦ ⟨(a, 0), trivial, rfl⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨_, b⟩, _, hb⟩ ↦ by
          change b ∈ (⊥ : Submodule F E₂) at hb; rw [Submodule.mem_bot] at hb; subst hb; rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨{ toLinearEquiv := eRes, map_rk' := fun W ↦ ?_ }⟩
    rw [QMatroid.restrict_rk_apply, QMatroid.uniform_rk_apply,
      ← (Submodule.equivMapOfInjective _ eRes.injective W).finrank_eq]
    have hdimW : Module.finrank F ↥(W.map V₁.subtype) = Module.finrank F W :=
      (Submodule.equivMapOfInjective V₁.subtype V₁.injective_subtype W).finrank_eq.symm
    have hle2 : Module.finrank F ↥(W.map V₁.subtype) ≤ Module.finrank F V₁ :=
      Submodule.finrank_mono (Submodule.map_subtype_le V₁ W)
    by_cases h2 : Module.finrank F ↥(W.map V₁.subtype) = 2
    · have hEq : W.map V₁.subtype = V₁ :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_subtype_le V₁ W) (by omega)
      rw [hEq, QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Set.mem_insert V₁ _)]; omega
    · rw [QMatroid.ofPartialTwoSpread_rk_of_finrank_ne_two hdimE₄ h𝒱 h2]; omega
  · let fCon : ((E₂ × E₂) ⧸ V₁) →ₗ[F] E₂ :=
      V₁.liftQ (LinearMap.snd F E₂ E₂) (fun ⟨_, y⟩ h ↦ h.2)
    have hfCon_bij : Function.Bijective fCon := by
      refine ⟨?_, fun y ↦ ⟨Submodule.Quotient.mk (0, y), rfl⟩⟩
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff]
      rintro q ⟨⟨x, y⟩, hy0, rfl⟩
      change y = 0 at hy0; subst hy0
      exact (Submodule.Quotient.mk_eq_zero V₁).mpr ⟨trivial, rfl⟩
    let eCon := LinearEquiv.ofBijective fCon hfCon_bij
    refine ⟨{ toLinearEquiv := eCon, map_rk' := fun W ↦ ?_ }⟩
    rw [QMatroid.contract_rk_apply, QMatroid.uniform_rk_apply,
      ← (Submodule.equivMapOfInjective _ eCon.injective W).finrank_eq,
      QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Set.mem_insert V₁ _)]
    have hdim_comap := finrank_comap_mkQ V₁ W
    have hW_le : Module.finrank F W ≤ 2 := by
      have := Submodule.finrank_le (W.comap V₁.mkQ); omega
    by_cases h0 : Module.finrank F W = 0
    · have hle_comap : V₁ ≤ W.comap V₁.mkQ := fun x hx ↦ by
        change Submodule.Quotient.mk x ∈ W
        rw [(Submodule.Quotient.mk_eq_zero V₁).mpr hx]; exact W.zero_mem
      have hEq : W.comap V₁.mkQ = V₁ :=
        (Submodule.eq_of_le_of_finrank_eq hle_comap (by omega)).symm
      rw [hEq, QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Set.mem_insert V₁ _)]; omega
    · have hne2 : Module.finrank F ↥(W.comap V₁.mkQ) ≠ 2 := by omega
      rw [QMatroid.ofPartialTwoSpread_rk_of_finrank_ne_two hdimE₄ h𝒱 hne2]; omega
  · rw [weakLe_def]
    refine ⟨OrderIso.refl _, id_isWeakIso_of_cyclicFlat_subset ?_ ?_⟩
    · intro Z hZ
      rw [QMatroid.directSum_isCyclicFlat_iff] at hZ
      rcases hZ with ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩
      rw [QMatroid.uniform_isCyclicFlat_iff 1 (by omega) (by rw [hdimE₂]; omega)] at hZ₁ hZ₂
      rw [QMatroid.ofPartialTwoSpread_isCyclicFlat_iff]
      rcases hZ₁ with rfl | rfl <;> rcases hZ₂ with rfl | rfl
      · left; exact hbot_prod
      · right; right; exact Or.inr (Or.inl rfl)
      · right; right; exact Or.inl rfl
      · right; left; exact htop_prod
    · intro Z hZ
      rw [QMatroid.directSum_isCyclicFlat_iff] at hZ
      rcases hZ with ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩
      rw [QMatroid.uniform_isCyclicFlat_iff 1 (by omega) (by rw [hdimE₂]; omega)] at hZ₁ hZ₂
      rw [QMatroid.directSum_rk_prod]
      rcases hZ₁ with rfl | rfl <;> rcases hZ₂ with rfl | rfl
      · rw [hbot_prod, QMatroid.rk_bot, QMatroid.rk_bot]
      · rw [QMatroid.rk_bot, QMatroid.rk_top, zero_add, hrU,
          QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Or.inr (Or.inl rfl))]
      · rw [QMatroid.rk_bot, QMatroid.rk_top, add_zero, hrU,
          QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Or.inl rfl)]
      · rw [htop_prod, QMatroid.rk_top, QMatroid.rk_top, QMatroid.ofPartialTwoSpread_rank]; omega
  · rw [weakLe_def]; rintro ⟨τ, hτ⟩; rw [isWeakIso_def] at hτ
    have hchar : ∀ W : Submodule F (E₂ × E₂), Module.finrank F W = 2 →
        (U.directSum U).rk W ≤ 1 → W = V₁ ∨ W = V₂ := by
      intro W hWdim hWrk
      obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ := U.exists_isCyclicFlat_directSum_rk_eq U W
      rw [QMatroid.uniform_isCyclicFlat_iff 1 (by omega) (by rw [hdimE₂]; omega)] at hZ₁ hZ₂
      rcases hZ₁ with rfl | rfl <;> rcases hZ₂ with rfl | rfl
      · rw [hbot_prod, bot_inf_eq, finrank_bot, QMatroid.rk_bot, hWdim] at hEq; omega
      · rw [QMatroid.rk_bot, QMatroid.rk_top, hrU, hWdim] at hEq
        change (U.directSum U).rk W = 0 + 1 + (2 - Module.finrank F ↥(V₂ ⊓ W)) at hEq
        have := Submodule.finrank_mono (inf_le_right : V₂ ⊓ W ≤ W)
        have hW_eq : V₂ ⊓ W = W := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
        have hV₂_eq : V₂ ⊓ W = V₂ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        exact Or.inr (hW_eq.symm.trans hV₂_eq)
      · rw [QMatroid.rk_bot, QMatroid.rk_top, hrU, hWdim] at hEq
        change (U.directSum U).rk W = 1 + 0 + (2 - Module.finrank F ↥(V₁ ⊓ W)) at hEq
        have := Submodule.finrank_mono (inf_le_right : V₁ ⊓ W ≤ W)
        have hW_eq : V₁ ⊓ W = W := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
        have hV₁_eq : V₁ ⊓ W = V₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        exact Or.inl (hW_eq.symm.trans hV₁_eq)
      · rw [QMatroid.rk_top, hrU] at hEq; omega
    have hτ1 : τ V₁ = V₁ ∨ τ V₁ = V₂ :=
      hchar (τ V₁) (by rw [orderIso_finrank_eq, hdimV₁])
        ((hτ V₁).trans_eq (QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Or.inl rfl)))
    have hτ2 : τ V₂ = V₁ ∨ τ V₂ = V₂ :=
      hchar (τ V₂) (by rw [orderIso_finrank_eq, hdimV₂])
        ((hτ V₂).trans_eq (QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Or.inr (Or.inl rfl))))
    have hτ3 : τ V₃ = V₁ ∨ τ V₃ = V₂ :=
      hchar (τ V₃) (by rw [orderIso_finrank_eq, hdimV₃])
        ((hτ V₃).trans_eq (QMatroid.ofPartialTwoSpread_rk_of_mem hdimE₄ h𝒱 (Or.inr (Or.inr rfl))))
    rcases hτ1 with h1 | h1 <;> rcases hτ2 with h2 | h2 <;> rcases hτ3 with h3 | h3
    · exact hne12 (τ.injective (h1.trans h2.symm))
    · exact hne12 (τ.injective (h1.trans h2.symm))
    · exact hne13 (τ.injective (h1.trans h3.symm))
    · exact hne23 (τ.injective (h2.trans h3.symm))
    · exact hne23 (τ.injective (h2.trans h3.symm))
    · exact hne13 (τ.injective (h1.trans h3.symm))
    · exact hne12 (τ.injective (h1.trans h2.symm))
    · exact hne12 (τ.injective (h1.trans h2.symm))

end DirectSumNotMinimal

end

end

end Papers.arxiv_2412_13025
