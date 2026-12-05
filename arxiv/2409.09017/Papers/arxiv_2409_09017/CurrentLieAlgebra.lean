module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2409_09017.CentralSeries
public import Papers.arxiv_2409_09017.QuadraticNilpotent

/-!
# Invariant Metrics on Current Nilpotent Lie Algebras

This module formalizes Section 3 of R. García-Delgado,
*Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`).

For a non-abelian nilpotent quadratic Lie algebra `𝔤 = H(λ, μ, φ, ad_H^*)` with canonical ideals
`i(𝔤) = H*` and `J(𝔤) = A ⊕ H*`, and a commutative associative unital `𝔽`-algebra `𝒮`, we
define the centroid submodule `centroid 𝔽 L`, prove that every centroid preserves the lower central
series, the upper central series, and the canonical ideal `J(L)` (`centroid_maps_idealJ`), and
show that if the current Lie algebra `𝒮 ⊗[𝔽] 𝔤` admits an invariant metric `B̄` and `H` is
non-abelian, then there exists an `𝔽`-bilinear map `ε : 𝒮 →ₗ[𝔽] 𝒮 →ₗ[𝔽] centroid 𝔽 H`
satisfying (`exists_centroid_bilinMap_of_current_quadratic`, Theorem 3.1):
1. `ε(s, t) = ε(s * t, 1)` for all `s, t ∈ 𝒮`, and
2. if `ε(s, t) = 0` for all `t ∈ 𝒮`, then `s = 0`.

## Main declarations

* `Papers.arxiv_2409_09017.centroid`: centroid submodule
  `{T ∈ End_𝔽(L) | ∀ x y, T ⁅x, y⁆ = ⁅x, T y⁆}`.
* `Papers.arxiv_2409_09017.centroid_maps_idealJ`: invariance of `J(L)` under any centroid.
* `Papers.arxiv_2409_09017.exists_centroid_bilinMap_of_current_quadratic`: Theorem 3.1.

## Source correspondence

* Section 3, `\eqref{new version 1}`–`\eqref{new version 8}`, `\eqref{restriccion centroides}`,
  and Theorem 3.1: `centroid`, `centroid_maps_lowerCentralSeries`,
  `centroid_maps_upperCentralSeries`, `centroid_maps_idealJ`,
  `exists_centroid_bilinMap_of_current_quadratic`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open LieAlgebra LieSubmodule TensorProduct
open Module (Dual)
open scoped TensorProduct

section Centroid

variable (𝔽 L : Type*) [CommRing 𝔽] [LieRing L] [LieAlgebra 𝔽 L]

/-- The centroid `Cent(L) = {T ∈ End_𝔽(L) | ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆}` of a Lie
algebra `L`. -/
def centroid : Submodule 𝔽 (Module.End 𝔽 L) where
  carrier := {T | ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆}
  zero_mem' x y := by simp
  add_mem' {T₁ T₂} h₁ h₂ x y := by simp [h₁ x y, h₂ x y, lie_add]
  smul_mem' c {T} h x y := by simp [h x y, lie_smul]

variable {𝔽 L}

@[simp]
theorem mem_centroid_iff {T : Module.End 𝔽 L} :
    T ∈ centroid 𝔽 L ↔ ∀ x y : L, T ⁅x, y⁆ = ⁅x, T y⁆ := Iff.rfl

theorem centroid_apply_lie_left {T : Module.End 𝔽 L} (hT : T ∈ centroid 𝔽 L) (x y : L) :
    T ⁅x, y⁆ = ⁅T x, y⁆ := by
  rw [← lie_skew x y, map_neg, hT y x, ← lie_skew (T x) y]

theorem centroid_maps_lowerCentralSeries {T : Module.End 𝔽 L} (hT : T ∈ centroid 𝔽 L) :
    ∀ (k : ℕ) (x : L), x ∈ LieModule.lowerCentralSeries 𝔽 L L k →
      T x ∈ LieModule.lowerCentralSeries 𝔽 L L k
  | 0, x, _ => LieSubmodule.mem_top (T x)
  | k + 1, x, hx => by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_span] at hx
    let N : LieIdeal 𝔽 L :=
      { carrier := {y | T y ∈ LieModule.lowerCentralSeries 𝔽 L L (k + 1)}
        zero_mem' := by
          change T 0 ∈ LieModule.lowerCentralSeries 𝔽 L L (k + 1)
          rw [map_zero]
          exact zero_mem _
        add_mem' := fun {a b} ha hb ↦ by
          change T (a + b) ∈ LieModule.lowerCentralSeries 𝔽 L L (k + 1)
          rw [map_add]
          exact add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          change T (c • a) ∈ LieModule.lowerCentralSeries 𝔽 L L (k + 1)
          rw [map_smul]
          exact Submodule.smul_mem _ c ha
        lie_mem := fun {y z} hz ↦ by
          change T ⁅y, z⁆ ∈ LieModule.lowerCentralSeries 𝔽 L L (k + 1)
          rw [hT y z, LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y)
            (LieModule.antitone_lowerCentralSeries 𝔽 L L (Nat.le_succ k) hz) }
    have hle : LieSubmodule.lieSpan 𝔽 L
        {z | ∃ (y : ↥(⊤ : LieIdeal 𝔽 L)) (w : ↥(LieModule.lowerCentralSeries 𝔽 L L k)),
          ⁅(y : L), (w : L)⁆ = z} ≤ N := by
      rw [LieSubmodule.lieSpan_le]
      rintro _ ⟨y, w, rfl⟩
      change T ⁅(y : L), (w : L)⁆ ∈ LieModule.lowerCentralSeries 𝔽 L L (k + 1)
      rw [hT (y : L) (w : L), LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (y : L))
        (centroid_maps_lowerCentralSeries hT k (w : L) w.2)
    exact hle hx

theorem centroid_maps_upperCentralSeries {T : Module.End 𝔽 L} (hT : T ∈ centroid 𝔽 L) :
    ∀ (k : ℕ) (x : L), x ∈ upperCentralSeries 𝔽 L k →
      T x ∈ upperCentralSeries 𝔽 L k
  | 0, x, hx => by
    rw [upperCentralSeries_zero, LieSubmodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | k + 1, x, hx => by
    rw [mem_upperCentralSeries_succ_iff] at hx ⊢
    intro y
    rw [← hT y x]
    exact centroid_maps_upperCentralSeries hT k ⁅y, x⁆ (hx y)

/-- Every centroid `T ∈ Cent(L)` leaves the canonical ideal `J(L)` invariant. -/
theorem centroid_maps_idealJ {T : Module.End 𝔽 L} (hT : T ∈ centroid 𝔽 L)
    {x : L} (hx : x ∈ idealJ 𝔽 L) :
    T x ∈ idealJ 𝔽 L := by
  rw [mem_idealJ_iff] at hx ⊢
  intro k
  have hk := hx k
  rw [LieSubmodule.mem_sup] at hk ⊢
  obtain ⟨z, hz, w, hw, rfl⟩ := hk
  exact ⟨T z, centroid_maps_upperCentralSeries hT k z hz,
    T w, centroid_maps_lowerCentralSeries hT k w hw, (map_add T z w).symm⟩

end Centroid

section CurrentTheorem

variable {𝔽 H A S : Type*} [Field 𝔽]
  [LieRing H] [LieAlgebra 𝔽 H]
  [AddCommGroup A] [Module 𝔽 A]
  [CommRing S] [Algebra 𝔽 S]

private lemma finiteDimensional_abelianExt
    [FiniteDimensional 𝔽 H] [FiniteDimensional 𝔽 A] :
    FiniteDimensional 𝔽 (AbelianExt H A (Dual 𝔽 H)) := by
  let e : AbelianExt H A (Dual 𝔽 H) ≃ₗ[𝔽] (H × A × Dual 𝔽 H) :=
    { toFun := fun p ↦ (p.h, p.a, p.i)
      invFun := fun q ↦ ⟨q.1, q.2.1, q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.symm.finiteDimensional

private lemma tensor_left_eq_zero_of_ne_zero {s : S} (hs : s ≠ 0) {w : A}
    (hsw : (s ⊗ₜ[𝔽] w : S ⊗[𝔽] A) = 0) : w = 0 := by
  have hex : ∃ f : Dual 𝔽 S, f s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs ((Module.forall_dual_apply_eq_zero_iff 𝔽 s).mp hall)
  obtain ⟨f, hfs⟩ := hex
  let ψ : S ⊗[𝔽] A →ₗ[𝔽] A := (TensorProduct.lid 𝔽 A).toLinearMap.comp (f.rTensor A)
  have h0 : ψ (s ⊗ₜ[𝔽] w) = 0 := by rw [hsw, map_zero]
  simp only [ψ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul] at h0
  exact (smul_eq_zero.mp h0).resolve_left hfs

private noncomputable def currentGammaEnd
    {G : Type*} [AddCommGroup G] [Module 𝔽 G] [FiniteDimensional 𝔽 G]
    (B : LinearMap.BilinForm 𝔽 G) (hB_nd : B.Nondegenerate)
    (Bbar : LinearMap.BilinForm 𝔽 (S ⊗[𝔽] G)) (s t : S) : Module.End 𝔽 G where
  toFun X := (B.toDual hB_nd).symm
    { toFun := fun Y ↦ Bbar (s ⊗ₜ[𝔽] X) (t ⊗ₜ[𝔽] Y)
      map_add' := fun Y₁ Y₂ ↦ by simp only [TensorProduct.tmul_add, map_add]
      map_smul' := fun r Y ↦ by
        simp only [TensorProduct.tmul_smul, map_smul, smul_eq_mul, RingHom.id_apply] }
  map_add' X₁ X₂ := by
    apply (B.toDual hB_nd).injective
    ext Y
    simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply, LinearMap.coe_mk,
      AddHom.coe_mk, TensorProduct.tmul_add]
  map_smul' r X := by
    apply (B.toDual hB_nd).injective
    ext Y
    simp only [LinearEquiv.apply_symm_apply, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, TensorProduct.tmul_smul, smul_eq_mul, RingHom.id_apply]

private lemma currentGammaEnd_spec
    {G : Type*} [AddCommGroup G] [Module 𝔽 G] [FiniteDimensional 𝔽 G]
    (B : LinearMap.BilinForm 𝔽 G) (hB_nd : B.Nondegenerate)
    (Bbar : LinearMap.BilinForm 𝔽 (S ⊗[𝔽] G)) (s t : S) (X Y : G) :
    B (currentGammaEnd B hB_nd Bbar s t X) Y = Bbar (s ⊗ₜ[𝔽] X) (t ⊗ₜ[𝔽] Y) :=
  congrArg (fun f : Dual 𝔽 G ↦ f Y) ((B.toDual hB_nd).apply_symm_apply _)

private lemma toDual_currentGammaEnd
    {G : Type*} [AddCommGroup G] [Module 𝔽 G] [FiniteDimensional 𝔽 G]
    (B : LinearMap.BilinForm 𝔽 G) (hB_nd : B.Nondegenerate)
    (Bbar : LinearMap.BilinForm 𝔽 (S ⊗[𝔽] G)) (s t : S) (X Y : G) :
    ((B.toDual hB_nd) ((currentGammaEnd B hB_nd Bbar s t) X)) Y = Bbar (s ⊗ₜ[𝔽] X) (t ⊗ₜ[𝔽] Y) :=
  congrArg (fun f : Dual 𝔽 G ↦ f Y) ((B.toDual hB_nd).apply_symm_apply _)

private noncomputable def currentGammaMid
    {G : Type*} [AddCommGroup G] [Module 𝔽 G] [FiniteDimensional 𝔽 G]
    (B : LinearMap.BilinForm 𝔽 G) (hB_nd : B.Nondegenerate)
    (Bbar : LinearMap.BilinForm 𝔽 (S ⊗[𝔽] G)) (s : S) : S →ₗ[𝔽] Module.End 𝔽 G where
  toFun := currentGammaEnd B hB_nd Bbar s
  map_add' t₁ t₂ := LinearMap.ext fun X ↦ by
    apply (B.toDual hB_nd).injective
    ext Y
    rw [toDual_currentGammaEnd, LinearMap.add_apply, map_add, LinearMap.add_apply,
      toDual_currentGammaEnd, toDual_currentGammaEnd, TensorProduct.add_tmul, map_add]
  map_smul' r t := LinearMap.ext fun X ↦ by
    apply (B.toDual hB_nd).injective
    ext Y
    rw [toDual_currentGammaEnd, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      toDual_currentGammaEnd, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      map_smul, RingHom.id_apply]

private noncomputable def currentGamma
    {G : Type*} [AddCommGroup G] [Module 𝔽 G] [FiniteDimensional 𝔽 G]
    (B : LinearMap.BilinForm 𝔽 G) (hB_nd : B.Nondegenerate)
    (Bbar : LinearMap.BilinForm 𝔽 (S ⊗[𝔽] G)) : S →ₗ[𝔽] S →ₗ[𝔽] Module.End 𝔽 G where
  toFun := currentGammaMid B hB_nd Bbar
  map_add' s₁ s₂ := LinearMap.ext fun t ↦ LinearMap.ext fun X ↦ by
    apply (B.toDual hB_nd).injective
    ext Y
    change ((B.toDual hB_nd) (currentGammaEnd B hB_nd Bbar (s₁ + s₂) t X)) Y =
      ((B.toDual hB_nd) (currentGammaEnd B hB_nd Bbar s₁ t X +
        currentGammaEnd B hB_nd Bbar s₂ t X)) Y
    rw [toDual_currentGammaEnd, map_add, LinearMap.add_apply,
      toDual_currentGammaEnd, toDual_currentGammaEnd, TensorProduct.add_tmul, map_add,
      LinearMap.add_apply]
  map_smul' r s := LinearMap.ext fun t ↦ LinearMap.ext fun X ↦ by
    apply (B.toDual hB_nd).injective
    ext Y
    change ((B.toDual hB_nd) (currentGammaEnd B hB_nd Bbar (r • s) t X)) Y =
      ((B.toDual hB_nd) ((RingHom.id 𝔽 r) • currentGammaEnd B hB_nd Bbar s t X)) Y
    rw [toDual_currentGammaEnd, map_smul, LinearMap.smul_apply,
      toDual_currentGammaEnd, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]

/-- **Theorem 3.1**: Let `𝔤 = H(λ, μ, φ, ad_H^*)` be a
finite-dimensional non-abelian nilpotent quadratic Lie algebra with `J(𝔤) = A ⊕ H*`, and let `𝒮`
be a commutative associative unital `𝔽`-algebra. If the current Lie algebra `𝒮 ⊗[𝔽] 𝔤` admits an
invariant metric `B̄` and `H` is non-abelian, then there exists an `𝔽`-bilinear map
`ε : 𝒮 →ₗ[𝔽] 𝒮 →ₗ[𝔽] Cent(H)` such that:
1. `ε(s, t) = ε(s * t, 1)` for all `s, t ∈ 𝒮`, and
2. if `ε(s, t) = 0` for all `t ∈ 𝒮`, then `s = 0`. -/
theorem exists_centroid_bilinMap_of_current_quadratic
    [FiniteDimensional 𝔽 H] [FiniteDimensional 𝔽 A]
    {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu)
    [LieModule.IsNilpotent (AbelianExtLieAlgebra hcoc) (AbelianExtLieAlgebra hcoc)]
    (B_A : LinearMap.BilinForm 𝔽 A) (hBA_nd : B_A.Nondegenerate)
    (hBA_symm : B_A.IsSymm)
    (hB_inv : (extLieBilinForm hcoc B_A).lieInvariant (AbelianExtLieAlgebra hcoc))
    (hJ : ∀ p : AbelianExtLieAlgebra hcoc, p ∈ idealJ 𝔽 (AbelianExtLieAlgebra hcoc) ↔ p.toExt.h = 0)
    (hH_nonab : ¬ IsLieAbelian H)
    (Bbar : LinearMap.BilinForm 𝔽 (S ⊗[𝔽] AbelianExtLieAlgebra hcoc))
    (hBbar_nd : Bbar.Nondegenerate)
    (hBbar_inv : Bbar.lieInvariant (S ⊗[𝔽] AbelianExtLieAlgebra hcoc)) :
    ∃ eps : S →ₗ[𝔽] S →ₗ[𝔽] centroid 𝔽 H,
      (∀ s t : S, eps s t = eps (s * t) 1) ∧
      (∀ s : S, (∀ t : S, eps s t = 0) → s = 0) := by
  let G := AbelianExtLieAlgebra hcoc
  have : FiniteDimensional 𝔽 (AbelianExt H A (Dual 𝔽 H)) := finiteDimensional_abelianExt
  have : FiniteDimensional 𝔽 G :=
    (AbelianExtLieAlgebra.toExtLinearEquiv hcoc).symm.finiteDimensional
  let B : LinearMap.BilinForm 𝔽 G := extLieBilinForm hcoc B_A
  have hB_symm : B.IsSymm := isSymm_extLieBilinForm hcoc hBA_symm
  have hB_nd : B.Nondegenerate := nondegenerate_extLieBilinForm hcoc hBA_nd
  let Gamma := currentGamma B hB_nd Bbar
  have hGamma_spec : ∀ (s t : S) (X Y : G), B (Gamma s t X) Y = Bbar (s ⊗ₜ[𝔽] X) (t ⊗ₜ[𝔽] Y) :=
    currentGammaEnd_spec B hB_nd Bbar
  have hLcal_inv : ∀ (s t : S) (X Y Z : G),
      Bbar (s ⊗ₜ[𝔽] ⁅X, Y⁆) (t ⊗ₜ[𝔽] Z) = -Bbar (s ⊗ₜ[𝔽] Y) (t ⊗ₜ[𝔽] ⁅X, Z⁆) := by
    intro s t X Y Z
    have h1 : (s ⊗ₜ[𝔽] ⁅X, Y⁆ : S ⊗[𝔽] G) = ⁅(1 : S) ⊗ₜ[𝔽] X, s ⊗ₜ[𝔽] Y⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    have h2 : (t ⊗ₜ[𝔽] ⁅X, Z⁆ : S ⊗[𝔽] G) = ⁅(1 : S) ⊗ₜ[𝔽] X, t ⊗ₜ[𝔽] Z⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    rw [h1, h2, hBbar_inv]
  have hLcal_mul : ∀ (s t : S) (X Y Z : G),
      Bbar (s ⊗ₜ[𝔽] ⁅X, Y⁆) (t ⊗ₜ[𝔽] Z) = Bbar ((s * t) ⊗ₜ[𝔽] ⁅X, Y⁆) ((1 : S) ⊗ₜ[𝔽] Z) := by
    intro s t X Y Z
    have h1 : (s ⊗ₜ[𝔽] ⁅X, Y⁆ : S ⊗[𝔽] G) = ⁅s ⊗ₜ[𝔽] X, (1 : S) ⊗ₜ[𝔽] Y⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    have h2 : ((s * t) ⊗ₜ[𝔽] ⁅X, Z⁆ : S ⊗[𝔽] G) = ⁅s ⊗ₜ[𝔽] X, t ⊗ₜ[𝔽] Z⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    have h3 : ((s * t) ⊗ₜ[𝔽] ⁅X, Z⁆ : S ⊗[𝔽] G) = ⁅(s * t) ⊗ₜ[𝔽] X, (1 : S) ⊗ₜ[𝔽] Z⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    have h4 : ((s * t) ⊗ₜ[𝔽] ⁅X, Y⁆ : S ⊗[𝔽] G) = ⁅(s * t) ⊗ₜ[𝔽] X, (1 : S) ⊗ₜ[𝔽] Y⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    calc Bbar (s ⊗ₜ[𝔽] ⁅X, Y⁆) (t ⊗ₜ[𝔽] Z)
        = Bbar ⁅s ⊗ₜ[𝔽] X, (1 : S) ⊗ₜ[𝔽] Y⁆ (t ⊗ₜ[𝔽] Z) := by rw [h1]
      _ = -Bbar ((1 : S) ⊗ₜ[𝔽] Y) ⁅s ⊗ₜ[𝔽] X, t ⊗ₜ[𝔽] Z⁆ := hBbar_inv _ _ _
      _ = -Bbar ((1 : S) ⊗ₜ[𝔽] Y) ((s * t) ⊗ₜ[𝔽] ⁅X, Z⁆) := by rw [← h2]
      _ = -Bbar ((1 : S) ⊗ₜ[𝔽] Y) ⁅(s * t) ⊗ₜ[𝔽] X, (1 : S) ⊗ₜ[𝔽] Z⁆ := by rw [h3]
      _ = Bbar ⁅(s * t) ⊗ₜ[𝔽] X, (1 : S) ⊗ₜ[𝔽] Y⁆ ((1 : S) ⊗ₜ[𝔽] Z) := (hBbar_inv _ _ _).symm
      _ = Bbar ((s * t) ⊗ₜ[𝔽] ⁅X, Y⁆) ((1 : S) ⊗ₜ[𝔽] Z) := by rw [← h4]
  have hGamma_cent : ∀ s t : S, Gamma s t ∈ centroid 𝔽 G := by
    intro s t X Y
    apply sub_eq_zero.mp
    apply hB_nd.1
    intro Z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    have hsym1 : B ⁅X, Gamma s t Y⁆ Z = -B (Gamma s t Y) ⁅X, Z⁆ := hB_inv X (Gamma s t Y) Z
    rw [hGamma_spec s t ⁅X, Y⁆ Z, hLcal_inv s t X Y Z, hsym1, hGamma_spec s t Y ⁅X, Z⁆]
  have hGamma_mul : ∀ (s t : S) (X Y : G), Gamma s t ⁅X, Y⁆ = Gamma (s * t) 1 ⁅X, Y⁆ := by
    intro s t X Y
    apply sub_eq_zero.mp
    apply hB_nd.1
    intro Z
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
      hGamma_spec s t ⁅X, Y⁆ Z, hGamma_spec (s * t) 1 ⁅X, Y⁆ Z]
    exact hLcal_mul s t X Y Z
  let epsEnd : S →ₗ[𝔽] S →ₗ[𝔽] Module.End 𝔽 H :=
    { toFun := fun s ↦
        { toFun := fun t ↦
            { toFun := fun x ↦ (Gamma s t ⟨⟨x, 0, 0⟩⟩).toExt.h
              map_add' := fun x₁ x₂ ↦ by
                have hsum : (⟨⟨x₁ + x₂, 0, 0⟩⟩ : G) = ⟨⟨x₁, 0, 0⟩⟩ + ⟨⟨x₂, 0, 0⟩⟩ := by
                  apply AbelianExtLieAlgebra.ext
                  apply AbelianExt.ext <;> simp
                rw [hsum, map_add, AbelianExtLieAlgebra.add_toExt, AbelianExt.add_h]
              map_smul' := fun r x ↦ by
                have hsm : (⟨⟨r • x, 0, 0⟩⟩ : G) = r • (⟨⟨x, 0, 0⟩⟩ : G) := by
                  apply AbelianExtLieAlgebra.ext
                  apply AbelianExt.ext <;> simp
                rw [hsm, map_smul, AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h,
                  RingHom.id_apply] }
          map_add' := fun t₁ t₂ ↦ LinearMap.ext fun x ↦ by
            change (Gamma s (t₁ + t₂) ⟨⟨x, 0, 0⟩⟩).toExt.h =
              (Gamma s t₁ ⟨⟨x, 0, 0⟩⟩).toExt.h + (Gamma s t₂ ⟨⟨x, 0, 0⟩⟩).toExt.h
            rw [map_add (Gamma s) t₁ t₂, LinearMap.add_apply,
              AbelianExtLieAlgebra.add_toExt, AbelianExt.add_h]
          map_smul' := fun r t ↦ LinearMap.ext fun x ↦ by
            change (Gamma s (r • t) ⟨⟨x, 0, 0⟩⟩).toExt.h =
              r • (Gamma s t ⟨⟨x, 0, 0⟩⟩).toExt.h
            rw [map_smul (Gamma s) r t, LinearMap.smul_apply,
              AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h] }
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun t ↦ LinearMap.ext fun x ↦ by
        change (Gamma (s₁ + s₂) t ⟨⟨x, 0, 0⟩⟩).toExt.h =
          (Gamma s₁ t ⟨⟨x, 0, 0⟩⟩).toExt.h + (Gamma s₂ t ⟨⟨x, 0, 0⟩⟩).toExt.h
        rw [map_add Gamma s₁ s₂, LinearMap.add_apply, LinearMap.add_apply,
          AbelianExtLieAlgebra.add_toExt, AbelianExt.add_h]
      map_smul' := fun r s ↦ LinearMap.ext fun t ↦ LinearMap.ext fun x ↦ by
        change (Gamma (r • s) t ⟨⟨x, 0, 0⟩⟩).toExt.h =
          r • (Gamma s t ⟨⟨x, 0, 0⟩⟩).toExt.h
        rw [map_smul Gamma r s, LinearMap.smul_apply, LinearMap.smul_apply,
          AbelianExtLieAlgebra.smul_toExt, AbelianExt.smul_h] }
  have heps_cent : ∀ s t : S, epsEnd s t ∈ centroid 𝔽 H := by
    intro s t x y
    let X : G := ⟨⟨x, 0, 0⟩⟩
    let Y : G := ⟨⟨y, 0, 0⟩⟩
    let D : G := ⟨⟨⁅x, y⁆, 0, 0⟩⟩ - ⁅X, Y⁆
    have hD_mem : D ∈ idealJ 𝔽 G := by
      rw [hJ]
      change ⁅x, y⁆ - ⁅x, y⁆ = 0
      exact sub_self _
    have hGD : (Gamma s t D).toExt.h = 0 :=
      (hJ (Gamma s t D)).mp (centroid_maps_idealJ (hGamma_cent s t) hD_mem)
    have heq : (⟨⟨⁅x, y⁆, 0, 0⟩⟩ : G) = ⁅X, Y⁆ + D := by simp [D]
    have h1 : (Gamma s t ⟨⟨⁅x, y⁆, 0, 0⟩⟩).toExt.h = (Gamma s t ⁅X, Y⁆).toExt.h := by
      rw [heq, map_add, AbelianExtLieAlgebra.add_toExt, AbelianExt.add_h, hGD, add_zero]
    change (Gamma s t ⟨⟨⁅x, y⁆, 0, 0⟩⟩).toExt.h = ⁅x, (Gamma s t Y).toExt.h⁆
    rw [h1, hGamma_cent s t X Y, AbelianExtLieAlgebra.bracket_toExt, extBracket_h]
  let eps : S →ₗ[𝔽] S →ₗ[𝔽] centroid 𝔽 H :=
    { toFun := fun s ↦
        { toFun := fun t ↦ ⟨epsEnd s t, heps_cent s t⟩
          map_add' := fun t₁ t₂ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
            change epsEnd s (t₁ + t₂) x = epsEnd s t₁ x + epsEnd s t₂ x
            rw [map_add (epsEnd s), LinearMap.add_apply])
          map_smul' := fun r t ↦ Subtype.ext (LinearMap.ext fun x ↦ by
            change epsEnd s (r • t) x = r • epsEnd s t x
            rw [map_smul (epsEnd s), LinearMap.smul_apply]) }
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun t ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change epsEnd (s₁ + s₂) t x = epsEnd s₁ t x + epsEnd s₂ t x
        rw [map_add epsEnd, LinearMap.add_apply, LinearMap.add_apply])
      map_smul' := fun r s ↦ LinearMap.ext fun t ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change epsEnd (r • s) t x = r • epsEnd s t x
        rw [map_smul epsEnd, LinearMap.smul_apply, LinearMap.smul_apply]) }
  refine ⟨eps, ?_, ?_⟩
  · intro s t
    ext x
    change epsEnd s t x = epsEnd (s * t) 1 x
    let W : G := Gamma s t ⟨⟨x, 0, 0⟩⟩ - Gamma (s * t) 1 ⟨⟨x, 0, 0⟩⟩
    have hW_cen : ∀ Z' : G, ⁅W, Z'⁆ = 0 := by
      intro Z'
      rw [sub_lie, ← centroid_apply_lie_left (hGamma_cent s t),
        ← centroid_apply_lie_left (hGamma_cent (s * t) 1), hGamma_mul s t, sub_self]
    have hW_J : W ∈ idealJ 𝔽 G := by
      rw [mem_idealJ_iff]
      intro k
      rcases k with _ | k
      · simp [LieModule.lowerCentralSeries_zero]
      · refine LieSubmodule.mem_sup_left ?_
        rw [mem_upperCentralSeries_succ_iff]
        intro Z'
        rw [← lie_skew Z' W, hW_cen Z', neg_zero]
        exact zero_mem _
    have hWh : W.toExt.h = 0 := (hJ W).mp hW_J
    have h1' : W.toExt.h = epsEnd s t x - epsEnd (s * t) 1 x := rfl
    rw [h1'] at hWh
    exact sub_eq_zero.mp hWh
  · intro s' hs'
    by_contra hs'_ne
    have hact_zero : ∀ (x : H) (U : G), U.toExt.h = 0 → ⁅(⟨⟨x, 0, 0⟩⟩ : G), U⁆ = 0 := by
      intro x U hUh
      let X₀ : G := ⟨⟨x, 0, 0⟩⟩
      have htens : (s' ⊗ₜ[𝔽] ⁅X₀, U⁆ : S ⊗[𝔽] G) = 0 := by
        apply hBbar_nd.1
        intro Wbar
        induction Wbar using TensorProduct.inductionOn with
        | add W₁ W₂ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
        | tmul t Y =>
          rw [← hGamma_spec s' t ⁅X₀, U⁆ Y, centroid_apply_lie_left (hGamma_cent s' t) X₀ U]
          have hGX_J : Gamma s' t X₀ ∈ idealJ 𝔽 G := by
            rw [hJ]
            exact congrArg (fun T : centroid 𝔽 H ↦ T.1 x) (hs' t)
          have hU_J : U ∈ idealJ 𝔽 G := (hJ U).mpr hUh
          have hJ_ab : IsLieAbelian (idealJ 𝔽 G) := isLieAbelian_idealJ
          have hbr0 : ⁅Gamma s' t X₀, U⁆ = 0 :=
            congrArg Subtype.val
              (hJ_ab.trivial ⟨Gamma s' t X₀, hGX_J⟩ ⟨U, hU_J⟩)
          rw [hbr0, map_zero, LinearMap.zero_apply]
      exact tensor_left_eq_zero_of_ne_zero hs'_ne htens
    refine hH_nonab { trivial := fun x y ↦ ?_ }
    apply (Module.forall_dual_apply_eq_zero_iff 𝔽 ⁅x, y⁆).mp
    intro α
    have h0 := hact_zero x ⟨⟨0, 0, α⟩⟩ rfl
    have hi := congrArg (fun p : G ↦ p.toExt.i y) h0
    change (⁅(⟨⟨x, 0, 0⟩⟩ : AbelianExtLieAlgebra hcoc),
      (⟨⟨0, 0, α⟩⟩ : AbelianExtLieAlgebra hcoc)⁆).toExt.i y = (0 : Dual 𝔽 H) y at hi
    simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, map_zero, LinearMap.zero_apply,
      sub_zero, add_zero, lie_zero, zero_add, Module.Dual.lie_apply] at hi
    exact neg_eq_zero.mp hi

end CurrentTheorem

end Papers.arxiv_2409_09017
