module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Bernardo Leite da Cunha,
   Samuel A. Lopes, "A classification of nilpotent compatible Lie algebras", arXiv:2406.04036v2,
   https://arxiv.org/abs/2406.04036, DOI: https://doi.org/10.1007/s12215-024-01126-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Papers.arxiv_2406_04036.CohomologyOrbits
public import Papers.arxiv_2406_04036.Dim3Classification
public import Papers.arxiv_2406_04036.LowDimModels
public import Papers.arxiv_2406_04036.SkjelbredSund

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extensions of `NCL₃,₁`: Single `Aut(NCL₃,₁)`-Orbit and `NCL₄,₅`

This module formalizes the extensions of `NCL₃,₁` in Section 4.4 of Manuel Ladra, Bernardo Leite
da Cunha, and Samuel A. Lopes, *A classification of nilpotent compatible Lie algebras*
(`arXiv:2406.04036v2`), over standard Lean axioms (for an arbitrary field `K`):

* **Basis cocycles and Example 4.4 (`ncl3_1_gamma₁`..`ncl3_1_gamma₆`, `ncl3_1_ex4_4_aut₁`,
  `ncl3_1_ex4_4_aut₂`, `ncl3_1_ex4_4_aut₁_actAut`, `ncl3_1_ex4_4_aut₂_actAut`)**: explicit
  `2`-cocycle basis `{γ₁, …, γ₆}` for `Z²(NCL₃,₁, K)` and the two explicit `Aut(NCL₃,₁)`
  orbit-reduction automorphisms of Example 4.4 sending `γ₁ + β' γ₅ ↦ γ₁ + γ₅` and
  `γ₁ + γ₅ ↦ γ₁ + δ γ₆`.
* **Single isomorphism class `NCL₄,₅` (`ncl3_1_admissible_ext_iso_ncl4_5`)**: every admissible
  `2`-cocycle `ω ∈ Z²(NCL₃,₁, K)` yields a central extension isomorphic to `NCL₄,₅`
  (`[e₁, e₂]₁ = e₃`, `[e₀, e₂]₂ = e₃`).
* **Single `Aut(NCL₃,₁)`-orbit in `T₁(NCL₃,₁)` (`ncl3_1_admissibleGrassmannian_single_orbit`)**:
  any two `1`-dimensional admissible subspaces `W₁, W₂ ∈ T₁(NCL₃,₁)` lie in the same
  `Aut(NCL₃,₁)`-orbit, confirming that `NCL₄,₅` is the unique isomorphism class arising from
  `T₁(NCL₃,₁)`.
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section Ncl31Orbits

universe u

private theorem ncl3_1_eval₁ {K : Type u} [Field K] (ω : CompatibleTwoCocycle K (ncl3_1 K) K)
    (x y : ncl3_1 K) :
    ω.val₁ x y =
      ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  let e₀ : ncl3_1 K := ⟨vec3 1 0 0⟩
  let e₁ : ncl3_1 K := ⟨vec3 0 1 0⟩
  let e₂ : ncl3_1 K := ⟨vec3 0 0 1⟩
  have hcoord : ∀ z : ncl3_1 K, z = z.val 0 • e₀ + z.val 1 • e₁ + z.val 2 • e₂ := fun z ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hs01 : ω.val₁ e₁ e₀ = -ω.val₁ e₀ e₁ := ω.val₁_skew _ _
  have hs02 : ω.val₁ e₂ e₀ = -ω.val₁ e₀ e₂ := ω.val₁_skew _ _
  have hs12 : ω.val₁ e₂ e₁ = -ω.val₁ e₁ e₂ := ω.val₁_skew _ _
  rw [hcoord x, hcoord y]
  simp only [CompatibleTwoCocycle.val₁_add_left, CompatibleTwoCocycle.val₁_add_right,
    CompatibleTwoCocycle.val₁_smul_left, CompatibleTwoCocycle.val₁_smul_right,
    CompatibleTwoCocycle.val₁_self, hs01, hs02, hs12,
    CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
    e₀, e₁, e₂, vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

private theorem ncl3_1_eval₂ {K : Type u} [Field K] (ω : CompatibleTwoCocycle K (ncl3_1 K) K)
    (x y : ncl3_1 K) :
    ω.val₂ x y =
      ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  let e₀ : ncl3_1 K := ⟨vec3 1 0 0⟩
  let e₁ : ncl3_1 K := ⟨vec3 0 1 0⟩
  let e₂ : ncl3_1 K := ⟨vec3 0 0 1⟩
  have hcoord : ∀ z : ncl3_1 K, z = z.val 0 • e₀ + z.val 1 • e₁ + z.val 2 • e₂ := fun z ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hs01 : ω.val₂ e₁ e₀ = -ω.val₂ e₀ e₁ := ω.val₂_skew _ _
  have hs02 : ω.val₂ e₂ e₀ = -ω.val₂ e₀ e₂ := ω.val₂_skew _ _
  have hs12 : ω.val₂ e₂ e₁ = -ω.val₂ e₁ e₂ := ω.val₂_skew _ _
  rw [hcoord x, hcoord y]
  simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_add_right,
    CompatibleTwoCocycle.val₂_smul_left, CompatibleTwoCocycle.val₂_smul_right,
    CompatibleTwoCocycle.val₂_self, hs01, hs02, hs12,
    CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
    e₀, e₁, e₂, vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

private theorem ncl3_1_bracket₁_eq_zero {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (⁅x, y⁆₁ : ncl3_1 K) = 0 := by
  ext k; simp only [bracket₁_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
  fin_cases k <;> simp

private theorem ncl3_1_bracket₂_eq_zero {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (⁅x, y⁆₂ : ncl3_1 K) = 0 := by
  ext k; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
  fin_cases k <;> simp

private def ncl3_1_delta23 (K : Type u) [CommRing K] : ncl3_1 K →ₗ[K] ncl3_1 K →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ x.val 1 * y.val 2 - x.val 2 * y.val 1
      map_add' := fun _ _ ↦ by simp only [CoordCompatibleLie.add_val, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' _ _ := by
    ext y; simp only [CoordCompatibleLie.add_val, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]; ring
  map_smul' _ _ := by
    ext y; simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]; ring

private def ncl3_1_delta13 (K : Type u) [CommRing K] : ncl3_1 K →ₗ[K] ncl3_1 K →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ x.val 0 * y.val 2 - x.val 2 * y.val 0
      map_add' := fun _ _ ↦ by simp only [CoordCompatibleLie.add_val, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' _ _ := by
    ext y; simp only [CoordCompatibleLie.add_val, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]; ring
  map_smul' _ _ := by
    ext y; simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]; ring

private def ncl3_1_delta12 (K : Type u) [CommRing K] : ncl3_1 K →ₗ[K] ncl3_1 K →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ x.val 0 * y.val 1 - x.val 1 * y.val 0
      map_add' := fun _ _ ↦ by simp only [CoordCompatibleLie.add_val, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' _ _ := by
    ext y; simp only [CoordCompatibleLie.add_val, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]; ring
  map_smul' _ _ := by
    ext y; simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]; ring

/-- Basis `2`-cocycle `γ₁ = (Δ₂₃, 0)` on `ncl3_1 K`. -/
def ncl3_1_gamma₁ (K : Type u) [CommRing K] : CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin (ncl3_1_delta23 K) 0
    (fun x ↦ by change x.val 1 * x.val 2 - x.val 2 * x.val 1 = 0; ring) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₂_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₂_eq_zero])

/-- Basis `2`-cocycle `γ₂ = (Δ₁₃, 0)` on `ncl3_1 K`. -/
def ncl3_1_gamma₂ (K : Type u) [CommRing K] : CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin (ncl3_1_delta13 K) 0
    (fun x ↦ by change x.val 0 * x.val 2 - x.val 2 * x.val 0 = 0; ring) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₂_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₂_eq_zero])

/-- Basis `2`-cocycle `γ₃ = (Δ₁₂, 0)` on `ncl3_1 K`. -/
def ncl3_1_gamma₃ (K : Type u) [CommRing K] : CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin (ncl3_1_delta12 K) 0
    (fun x ↦ by change x.val 0 * x.val 1 - x.val 1 * x.val 0 = 0; ring) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₂_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₂_eq_zero])

/-- Basis `2`-cocycle `γ₄ = (0, Δ₂₃)` on `ncl3_1 K`. -/
def ncl3_1_gamma₄ (K : Type u) [CommRing K] : CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin 0 (ncl3_1_delta23 K)
    (fun _ ↦ rfl) (fun x ↦ by change x.val 1 * x.val 2 - x.val 2 * x.val 1 = 0; ring)
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₂_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₂_eq_zero])

/-- Basis `2`-cocycle `γ₅ = (0, Δ₁₃)` on `ncl3_1 K`. -/
def ncl3_1_gamma₅ (K : Type u) [CommRing K] : CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin 0 (ncl3_1_delta13 K)
    (fun _ ↦ rfl) (fun x ↦ by change x.val 0 * x.val 2 - x.val 2 * x.val 0 = 0; ring)
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₂_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₂_eq_zero])

/-- Basis `2`-cocycle `γ₆ = (0, Δ₁₂)` on `ncl3_1 K`. -/
def ncl3_1_gamma₆ (K : Type u) [CommRing K] : CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin 0 (ncl3_1_delta12 K)
    (fun _ ↦ rfl) (fun x ↦ by change x.val 0 * x.val 1 - x.val 1 * x.val 0 = 0; ring)
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₂_eq_zero])
    (fun _ _ _ ↦ by simp [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₂_eq_zero])

@[simp] theorem ncl3_1_gamma₁_val₁ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₁ K).val₁ x y = x.val 1 * y.val 2 - x.val 2 * y.val 1 := by
  dsimp [ncl3_1_gamma₁, ncl3_1_delta23]; rfl
@[simp] theorem ncl3_1_gamma₁_val₂ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₁ K).val₂ x y = 0 := by
  dsimp [ncl3_1_gamma₁]
@[simp] theorem ncl3_1_gamma₂_val₁ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₂ K).val₁ x y = x.val 0 * y.val 2 - x.val 2 * y.val 0 := by
  dsimp [ncl3_1_gamma₂, ncl3_1_delta13]; rfl
@[simp] theorem ncl3_1_gamma₂_val₂ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₂ K).val₂ x y = 0 := by
  dsimp [ncl3_1_gamma₂]
@[simp] theorem ncl3_1_gamma₃_val₁ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₃ K).val₁ x y = x.val 0 * y.val 1 - x.val 1 * y.val 0 := by
  dsimp [ncl3_1_gamma₃, ncl3_1_delta12]; rfl
@[simp] theorem ncl3_1_gamma₃_val₂ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₃ K).val₂ x y = 0 := by
  dsimp [ncl3_1_gamma₃]
@[simp] theorem ncl3_1_gamma₄_val₁ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₄ K).val₁ x y = 0 := by
  dsimp [ncl3_1_gamma₄]
@[simp] theorem ncl3_1_gamma₄_val₂ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₄ K).val₂ x y = x.val 1 * y.val 2 - x.val 2 * y.val 1 := by
  dsimp [ncl3_1_gamma₄, ncl3_1_delta23]; rfl
@[simp] theorem ncl3_1_gamma₅_val₁ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₅ K).val₁ x y = 0 := by
  dsimp [ncl3_1_gamma₅]
@[simp] theorem ncl3_1_gamma₅_val₂ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₅ K).val₂ x y = x.val 0 * y.val 2 - x.val 2 * y.val 0 := by
  dsimp [ncl3_1_gamma₅, ncl3_1_delta13]; rfl
@[simp] theorem ncl3_1_gamma₆_val₁ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₆ K).val₁ x y = 0 := by
  dsimp [ncl3_1_gamma₆]
@[simp] theorem ncl3_1_gamma₆_val₂ {K : Type u} [CommRing K] (x y : ncl3_1 K) :
    (ncl3_1_gamma₆ K).val₂ x y = x.val 0 * y.val 1 - x.val 1 * y.val 0 := by
  dsimp [ncl3_1_gamma₆, ncl3_1_delta12]; rfl

/-- First explicit automorphism `diag(1/β', 1, 1)` of `ncl3_1 K` in Example 4.4 (`β' ≠ 0`). -/
def ncl3_1_ex4_4_aut₁ {K : Type u} [Field K] {β' : K} (hβ' : β' ≠ 0) :
    CompatibleLieEquiv K (ncl3_1 K) (ncl3_1 K) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨vec3 (x.val 0 / β') (x.val 1) (x.val 2)⟩
      invFun := fun y ↦ ⟨vec3 (β' * y.val 0) (y.val 1) (y.val 2)⟩
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp [mul_div_cancel₀ _ hβ']
        · rfl
        · rfl
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp [mul_div_cancel_left₀ _ hβ']
        · rfl
        · rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
  map_bracket₁' _ _ := by rw [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₁_eq_zero, map_zero]
  map_bracket₂' _ _ := by rw [ncl3_1_bracket₂_eq_zero, ncl3_1_bracket₂_eq_zero, map_zero]

@[simp] theorem ncl3_1_ex4_4_aut₁_apply {K : Type u} [Field K] {β' : K} (hβ' : β' ≠ 0)
    (x : ncl3_1 K) :
    ncl3_1_ex4_4_aut₁ hβ' x = ⟨vec3 (x.val 0 / β') (x.val 1) (x.val 2)⟩ := by
  unfold ncl3_1_ex4_4_aut₁; rfl

/-- Second explicit automorphism `[[δ, 0, 0], [0, 0, -1], [0, 1, 0]]` of `ncl3_1 K` in Example 4.4
(`δ ≠ 0`). -/
def ncl3_1_ex4_4_aut₂ {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0) :
    CompatibleLieEquiv K (ncl3_1 K) (ncl3_1 K) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨vec3 (δ * x.val 0) (-x.val 2) (x.val 1)⟩
      invFun := fun y ↦ ⟨vec3 (y.val 0 / δ) (y.val 2) (-y.val 1)⟩
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp [mul_div_cancel_left₀ _ hδ]
        · rfl
        · simp
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp [mul_div_cancel₀ _ hδ]
        · simp
        · rfl
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp; ring
        · simp
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
  map_bracket₁' _ _ := by rw [ncl3_1_bracket₁_eq_zero, ncl3_1_bracket₁_eq_zero, map_zero]
  map_bracket₂' _ _ := by rw [ncl3_1_bracket₂_eq_zero, ncl3_1_bracket₂_eq_zero, map_zero]

@[simp] theorem ncl3_1_ex4_4_aut₂_apply {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0)
    (x : ncl3_1 K) :
    ncl3_1_ex4_4_aut₂ hδ x = ⟨vec3 (δ * x.val 0) (-x.val 2) (x.val 1)⟩ := by
  unfold ncl3_1_ex4_4_aut₂; rfl

/-- **Example 4.4 (first orbit reduction)**: `diag(1/β', 1, 1)` sends `γ₁ + β' γ₅` to `γ₁ + γ₅`
under the right action of `Aut(NCL₃,₁)`. -/
theorem ncl3_1_ex4_4_aut₁_actAut {K : Type u} [Field K] {β' : K} (hβ' : β' ≠ 0) :
    (ncl3_1_gamma₁ K + β' • ncl3_1_gamma₅ K).actAut (ncl3_1_ex4_4_aut₁ hβ') =
      ncl3_1_gamma₁ K + ncl3_1_gamma₅ K := by
  ext x y
  · simp only [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.val₁_add,
      CompatibleTwoCocycle.val₁_smul, ncl3_1_gamma₁_val₁, ncl3_1_gamma₅_val₁,
      smul_zero, add_zero, ncl3_1_ex4_4_aut₁_apply, vec3_one, vec3_two]
  · simp only [CompatibleTwoCocycle.actAut_val₂, CompatibleTwoCocycle.val₂_add,
      CompatibleTwoCocycle.val₂_smul, ncl3_1_gamma₁_val₂, ncl3_1_gamma₅_val₂, zero_add,
      smul_eq_mul, ncl3_1_ex4_4_aut₁_apply, vec3_zero, vec3_two]
    field_simp [hβ']

/-- **Example 4.4 (second orbit reduction)**: `[[δ, 0, 0], [0, 0, -1], [0, 1, 0]]` sends `γ₁ + γ₅`
to `γ₁ + δ γ₆` under the right action of `Aut(NCL₃,₁)` (note `ncla-article-v2.tex:1171` prints
`δ'` as a minor typographical variant of the matrix parameter `δ` at line 1165). -/
theorem ncl3_1_ex4_4_aut₂_actAut {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0) :
    (ncl3_1_gamma₁ K + ncl3_1_gamma₅ K).actAut (ncl3_1_ex4_4_aut₂ hδ) =
      ncl3_1_gamma₁ K + δ • ncl3_1_gamma₆ K := by
  ext x y
  · simp only [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.val₁_add,
      CompatibleTwoCocycle.val₁_smul, ncl3_1_gamma₁_val₁, ncl3_1_gamma₅_val₁,
      ncl3_1_gamma₆_val₁, smul_zero, add_zero, ncl3_1_ex4_4_aut₂_apply, vec3_one, vec3_two]
    ring
  · simp only [CompatibleTwoCocycle.actAut_val₂, CompatibleTwoCocycle.val₂_add,
      CompatibleTwoCocycle.val₂_smul, ncl3_1_gamma₁_val₂, ncl3_1_gamma₅_val₂,
      ncl3_1_gamma₆_val₂, zero_add, smul_eq_mul, ncl3_1_ex4_4_aut₂_apply, vec3_zero, vec3_two]
    ring

/-- **Section 4.4 (extensions of `NCL₃,₁`)**: every admissible `1`-dimensional central extension
of `NCL₃,₁` over any field `K` is isomorphic to `ncl4_5 K`. -/
theorem ncl3_1_admissible_ext_iso_ncl4_5 {K : Type u} [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_1 K) K) (hω : ω.IsAdmissible) :
    Nonempty (CompatibleLieEquiv K (CompatibleCentralExtension K (ncl3_1 K) K ω) (ncl4_5 K)) := by
  have hli := (ncl3_1_admissible_iff_linearIndependent ω).mp hω
  let a₁ := ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩
  let b₁ := ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩
  let c₁ := ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩
  let a₂ := ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩
  let b₂ := ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩
  let c₂ := ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩
  let k₁ : ncl3_1 K := ⟨vec3 a₁ (-b₁) c₁⟩
  let k₂ : ncl3_1 K := ⟨vec3 a₂ (-b₂) c₂⟩
  have hk₁_ker : ∀ y : ncl3_1 K, ω.val₁ k₁ y = 0 := fun y ↦ by
    rw [ncl3_1_eval₁]; dsimp only [k₁, a₁, b₁, c₁]; simp; ring
  have hk₂_ker : ∀ y : ncl3_1 K, ω.val₂ k₂ y = 0 := fun y ↦ by
    rw [ncl3_1_eval₂]; dsimp only [k₂, a₂, b₂, c₂]; simp; ring
  have hk₁_ne : k₁ ≠ 0 := by
    intro h0
    have hv1 : vec3 a₁ b₁ c₁ = 0 := by
      ext i; fin_cases i
      · exact congr_arg (fun z ↦ z.val 0) h0
      · exact neg_eq_zero.mp (congr_arg (fun z ↦ z.val 1) h0)
      · exact congr_arg (fun z ↦ z.val 2) h0
    dsimp only [a₁, b₁, c₁] at hv1
    have hzero : (1 : K) = 0 := by
      simpa using Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [hv1]) 0
    exact one_ne_zero hzero
  have hk₂_ne : k₂ ≠ 0 := by
    intro h0
    have hv2 : vec3 a₂ b₂ c₂ = 0 := by
      ext i; fin_cases i
      · exact congr_arg (fun z ↦ z.val 0) h0
      · exact neg_eq_zero.mp (congr_arg (fun z ↦ z.val 1) h0)
      · exact congr_arg (fun z ↦ z.val 2) h0
    dsimp only [a₂, b₂, c₂] at hv2
    have hzero : (1 : K) = 0 := by
      simpa using Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [hv2]) 1
    exact one_ne_zero hzero
  have hk₁_not_ker₂ : ∃ y : ncl3_1 K, ω.val₂ k₁ y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hk₁_ann : k₁ ∈ ω.annihilator :=
      (CompatibleTwoCocycle.mem_annihilator_iff ω).mpr ⟨hk₁_ker, hall⟩
    have hZtop : (center K (ncl3_1 K)).toSubmodule = ⊤ := by
      ext x; simp only [mem_center_iff, Submodule.mem_top, iff_true]
      exact ⟨fun _ ↦ by ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp,
        fun _ ↦ by ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp⟩
    have hk₁_bot : k₁ ∈ (center K (ncl3_1 K)).toSubmodule ⊓ ω.annihilator :=
      ⟨by rw [hZtop]; trivial, hk₁_ann⟩
    rw [(isAdmissible_iff_center_inf_annihilator_eq_bot ω).mp hω, Submodule.mem_bot] at hk₁_bot
    exact hk₁_ne hk₁_bot
  rcases hk₁_not_ker₂ with ⟨y₂, hy₂⟩
  let f₀ : ncl3_1 K := k₁
  let f₂ : ncl3_1 K := (ω.val₂ k₁ y₂)⁻¹ • y₂
  have hf₂_val₂ : ω.val₂ f₀ f₂ = 1 := by
    dsimp only [f₀, f₂]; rw [ω.val₂_smul_right, smul_eq_mul, inv_mul_cancel₀ hy₂]
  have hf₀₂_val₁ : ω.val₁ f₀ f₂ = 0 := hk₁_ker f₂
  have hf₀_k₂_val₁ : ω.val₁ f₀ k₂ = 0 := hk₁_ker k₂
  have hf₀_k₂_val₂ : ω.val₂ f₀ k₂ = 0 := by
    rw [ω.val₂_skew, hk₂_ker f₀, neg_zero]
  have hk₂_f₂_val₂ : ω.val₂ k₂ f₂ = 0 := hk₂_ker f₂
  let r : K := ω.val₁ k₂ f₂
  have hz_r : ∀ z : ncl3_1 K, ω.val₂ z 0 = 0 := fun z ↦ ω.val₂_zero_right z
  have hz_l : ∀ z : ncl3_1 K, ω.val₂ 0 z = 0 := fun z ↦ ω.val₂_zero_left z
  have hr : r ≠ 0 := by
    intro hr0
    dsimp only [r] at hr0
    have hspan : ∀ w : ncl3_1 K, ∃ s₀ s₁ s₂ : K, w = s₀ • f₀ + s₁ • k₂ + s₂ • f₂ := by
      have hind : LinearIndependent K ![f₀, k₂, f₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg0 : g 0 • f₀ + g 1 • k₂ + g 2 • f₂ = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hg
        have hg2 : g 2 = 0 := by
          have hv := congr_arg (ω.val₂ f₀) hg0
          simp only [CompatibleTwoCocycle.val₂_add_right, CompatibleTwoCocycle.val₂_smul_right,
            CompatibleTwoCocycle.val₂_self, hf₀_k₂_val₂, hf₂_val₂, hz_r, smul_eq_mul,
            mul_zero, mul_one, zero_add] at hv
          exact hv
        have hg01 : g 0 • f₀ + g 1 • k₂ = 0 := by simpa [hg2] using hg0
        have hg0_eq : g 0 = 0 := by
          have hv := congr_arg (fun z ↦ ω.val₂ z f₂) hg01
          simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_smul_left,
            hf₂_val₂, hk₂_f₂_val₂, hz_l, smul_eq_mul, mul_one, mul_zero, add_zero] at hv
          exact hv
        have hg1 : g 1 = 0 := by
          have h1 : g 1 • k₂ = 0 := by simpa [hg0_eq] using hg01
          exact (smul_eq_zero.mp h1).resolve_right hk₂_ne
        intro i; fin_cases i <;> assumption
      have htop : Submodule.span K (Set.range ![f₀, k₂, f₂]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hind, Fintype.card_fin, CoordCompatibleLie.finrank_eq]
      intro w
      have hw : w ∈ Submodule.span K (Set.range ![f₀, k₂, f₂]) := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
      rw [Finsupp.sum_fintype c (fun i a ↦ a • ![f₀, k₂, f₂] i) (fun _ ↦ zero_smul K _)] at hc
      refine ⟨c 0, c 1, c 2, ?_⟩
      simpa [Fin.sum_univ_three, add_assoc] using hc.symm
    have hk₂_ker₁ : ∀ w : ncl3_1 K, ω.val₁ k₂ w = 0 := fun w ↦ by
      rcases hspan w with ⟨s₀, s₁, s₂, rfl⟩
      have hs : ω.val₁ k₂ f₀ = 0 := by rw [ω.val₁_skew, hf₀_k₂_val₁, neg_zero]
      simp [hs, hr0]
    have hk₂_ann : k₂ ∈ ω.annihilator :=
      (CompatibleTwoCocycle.mem_annihilator_iff ω).mpr ⟨hk₂_ker₁, hk₂_ker⟩
    have hZtop : (center K (ncl3_1 K)).toSubmodule = ⊤ := by
      ext x; simp only [mem_center_iff, Submodule.mem_top, iff_true]
      exact ⟨fun _ ↦ by ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp,
        fun _ ↦ by ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp⟩
    have hk₂_bot : k₂ ∈ (center K (ncl3_1 K)).toSubmodule ⊓ ω.annihilator :=
      ⟨by rw [hZtop]; trivial, hk₂_ann⟩
    rw [(isAdmissible_iff_center_inf_annihilator_eq_bot ω).mp hω, Submodule.mem_bot] at hk₂_bot
    exact hk₂_ne hk₂_bot
  let f₁ : ncl3_1 K := r⁻¹ • k₂
  have hf₁_val₁ : ω.val₁ f₁ f₂ = 1 := by
    dsimp only [f₁]; rw [ω.val₁_smul_left, smul_eq_mul]; exact inv_mul_cancel₀ hr
  have hf₀₁_val₁ : ω.val₁ f₀ f₁ = 0 := hk₁_ker f₁
  have hf₀₁_val₂ : ω.val₂ f₀ f₁ = 0 := by
    rw [ω.val₂_skew, ω.val₂_smul_left, hk₂_ker f₀, smul_zero, neg_zero]
  have hf₁₂_val₂ : ω.val₂ f₁ f₂ = 0 := by
    rw [ω.val₂_smul_left, hk₂_ker f₂, smul_zero]
  let g : ncl4_5 K →ₗ[K] CompatibleCentralExtension K (ncl3_1 K) K ω :=
    { toFun := fun q ↦ ⟨q.val 0 • f₀ + q.val 1 • f₁ + q.val 2 • f₂, q.val 3⟩
      map_add' := fun x y ↦ by
        refine CompatibleCentralExtension.ext ?_ rfl
        rw [CompatibleCentralExtension.add_base]
        simp only [CoordCompatibleLie.add_val, Pi.add_apply, add_smul]
        abel
      map_smul' := fun s x ↦ by
        refine CompatibleCentralExtension.ext ?_ rfl
        rw [CompatibleCentralExtension.smul_base]
        simp only [CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        module }
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hbase : q.val 0 • f₀ + q.val 1 • f₁ + q.val 2 • f₂ = 0 :=
      congr_arg CompatibleCentralExtension.base hq
    have hfib : q.val 3 = 0 := congr_arg CompatibleCentralExtension.fiber hq
    have h2 : q.val 2 = 0 := by
      have hv := congr_arg (ω.val₂ f₀) hbase
      simp only [CompatibleTwoCocycle.val₂_add_right, CompatibleTwoCocycle.val₂_smul_right,
        CompatibleTwoCocycle.val₂_self, hf₀₁_val₂, hf₂_val₂, hz_r, smul_eq_mul,
        mul_zero, mul_one, zero_add] at hv
      exact hv
    have h01 : q.val 0 • f₀ + q.val 1 • f₁ = 0 := by simpa [h2] using hbase
    have h0 : q.val 0 = 0 := by
      have hv := congr_arg (fun z ↦ ω.val₂ z f₂) h01
      simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_smul_left,
        hf₂_val₂, hf₁₂_val₂, hz_l, smul_eq_mul, mul_one, mul_zero, add_zero] at hv
      exact hv
    have h1 : q.val 1 = 0 := by
      have hf1_ne : f₁ ≠ 0 := smul_ne_zero (inv_ne_zero hr) hk₂_ne
      have hh : q.val 1 • f₁ = 0 := by simpa [h0] using h01
      exact (smul_eq_zero.mp hh).resolve_right hf1_ne
    ext i; fin_cases i <;> assumption
  have : FiniteDimensional K (CompatibleCentralExtension K (ncl3_1 K) K ω) :=
    (CompatibleCentralExtension.linearEquiv ω).symm.finiteDimensional
  have hfin : Module.finrank K (ncl4_5 K) =
      Module.finrank K (CompatibleCentralExtension K (ncl3_1 K) K ω) := by
    rw [CoordCompatibleLie.finrank_eq, (CompatibleCentralExtension.linearEquiv ω).finrank_eq,
      Module.finrank_prod, CoordCompatibleLie.finrank_eq, Module.finrank_self]
  let eLin : ncl4_5 K ≃ₗ[K] CompatibleCentralExtension K (ncl3_1 K) K ω :=
    LinearEquiv.ofBijective g
      ⟨hg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hg_inj⟩
  have hf₂₀_val₁ : ω.val₁ f₂ f₀ = 0 := by rw [ω.val₁_skew, hf₀₂_val₁, neg_zero]
  have hf₁₀_val₁ : ω.val₁ f₁ f₀ = 0 := by rw [ω.val₁_skew, hf₀₁_val₁, neg_zero]
  have hf₂₁_val₁ : ω.val₁ f₂ f₁ = -1 := by rw [ω.val₁_skew, hf₁_val₁]
  have hf₂₀_val₂ : ω.val₂ f₂ f₀ = -1 := by rw [ω.val₂_skew, hf₂_val₂]
  have hf₁₀_val₂ : ω.val₂ f₁ f₀ = 0 := by rw [ω.val₂_skew, hf₀₁_val₂, neg_zero]
  have hf₂₁_val₂ : ω.val₂ f₂ f₁ = 0 := by rw [ω.val₂_skew, hf₁₂_val₂, neg_zero]
  let Φ : CompatibleLieEquiv K (ncl4_5 K) (CompatibleCentralExtension K (ncl3_1 K) K ω) :=
    { toLinearEquiv := eLin
      map_bracket₁' := fun x y ↦ by
        refine CompatibleCentralExtension.ext ?_ ?_
        · change (g ⁅x, y⁆₁).base = ⁅(g x).base, (g y).base⁆₁
          ext i
          simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, bracket₁_coord3Param_val,
            g, LinearMap.coe_mk, AddHom.coe_mk]
          fin_cases i <;> simp
        · change (⁅x, y⁆₁ : ncl4_5 K).val 3 = ω.val₁ (g x).base (g y).base
          simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_three, g,
            LinearMap.coe_mk, AddHom.coe_mk, CompatibleTwoCocycle.val₁_add_left,
            CompatibleTwoCocycle.val₁_add_right, CompatibleTwoCocycle.val₁_smul_left,
            CompatibleTwoCocycle.val₁_smul_right, CompatibleTwoCocycle.val₁_self,
            hf₀₁_val₁, hf₀₂_val₁, hf₁₀_val₁, hf₁_val₁, hf₂₀_val₁, hf₂₁_val₁, smul_eq_mul]
          ring
      map_bracket₂' := fun x y ↦ by
        refine CompatibleCentralExtension.ext ?_ ?_
        · change (g ⁅x, y⁆₂).base = ⁅(g x).base, (g y).base⁆₂
          ext i
          simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, bracket₂_coord3Param_val,
            g, LinearMap.coe_mk, AddHom.coe_mk]
          fin_cases i <;> simp
        · change (⁅x, y⁆₂ : ncl4_5 K).val 3 = ω.val₂ (g x).base (g y).base
          simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_three, g,
            LinearMap.coe_mk, AddHom.coe_mk, CompatibleTwoCocycle.val₂_add_left,
            CompatibleTwoCocycle.val₂_add_right, CompatibleTwoCocycle.val₂_smul_left,
            CompatibleTwoCocycle.val₂_smul_right, CompatibleTwoCocycle.val₂_self,
            hf₀₁_val₂, hf₂_val₂, hf₁₀_val₂, hf₁₂_val₂, hf₂₀_val₂, hf₂₁_val₂, smul_eq_mul]
          ring }
  exact ⟨Φ.symm⟩

private theorem ncl3_1_not_hasCentralComponent_helper {K : Type u} [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_1 K) (Fin 1 → K)) (hadm : ω.IsAdmissible) :
    LinearIndependent K
      (fun i : Fin 1 ↦
        secondCohomologyMk K (ncl3_1 K) K (cocycleComponent (Pi.basisFun K (Fin 1)) ω i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  have hZtop : (center K (ncl3_1 K)).toSubmodule = ⊤ := by
    ext x; simp only [mem_center_iff, Submodule.mem_top, iff_true]
    exact ⟨fun _ ↦ by ext k; simp only [bracket₁_coord3Param_val]; fin_cases k <;> simp,
      fun _ ↦ by ext k; simp only [bracket₂_coord3Param_val]; fin_cases k <;> simp⟩
  let ω₀ := cocycleComponent (Pi.basisFun K (Fin 1)) ω 0
  have hadm₀ : ω₀.IsAdmissible := by
    rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, top_inf_eq]
    rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, top_inf_eq] at hadm
    rw [eq_bot_iff]
    intro x hx
    have hxann : x ∈ ω.annihilator := by
      rw [CompatibleTwoCocycle.mem_annihilator_iff]
      rw [CompatibleTwoCocycle.mem_annihilator_iff] at hx
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · ext j; fin_cases j
        have h1 := hx.1 y
        simpa [ω₀, cocycleComponent_val₁] using h1
      · ext j; fin_cases j
        have h2 := hx.2 y
        simpa [ω₀, cocycleComponent_val₂] using h2
    exact (Submodule.mem_bot K).mp (hadm ▸ hxann)
  have hmk0 : secondCohomologyMk K (ncl3_1 K) K ω₀ ≠ 0 := by
    intro hz
    obtain ⟨ψ, hψ⟩ := (secondCohomologyMk_eq_iff (R := K) (L := ncl3_1 K) (V := K)).mp
      (hz.trans (map_zero _).symm)
    have h0 : ω₀ = 0 := by
      have hsub : ω₀ = d₁₂Compatible K (ncl3_1 K) K ψ := by
        simpa using hψ.symm
      rw [hsub]
      ext x y <;> simp only [d₁₂Compatible_val₁, d₁₂Compatible_val₂]
      · have hbr : (⁅x, y⁆₁ : ncl3_1 K) = 0 := by
          ext k; simp only [bracket₁_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
          fin_cases k <;> simp
        rw [hbr, map_zero]; rfl
      · have hbr2 : (⁅x, y⁆₂ : ncl3_1 K) = 0 := by
          ext k; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
          fin_cases k <;> simp
        rw [hbr2, map_zero]; rfl
    have hann : ω₀.annihilator = ⊤ := by
      ext x; rw [CompatibleTwoCocycle.mem_annihilator_iff, h0]; simp
    have hbot : (⊤ : Submodule K (ncl3_1 K)) = ⊥ := by
      have := (isAdmissible_iff_center_inf_annihilator_eq_bot ω₀).mp hadm₀
      rwa [hZtop, hann, top_inf_eq] at this
    exact one_ne_zero (congr_arg (fun z : ncl3_1 K ↦ z.val 0)
      ((Submodule.mem_bot K).mp (hbot ▸ (trivial : (⟨vec3 1 0 0⟩ : ncl3_1 K) ∈ ⊤))))
  have hg0 : g 0 • secondCohomologyMk K (ncl3_1 K) K ω₀ = 0 := by
    simpa [ω₀] using hg
  exact (smul_eq_zero.mp hg0).resolve_right hmk0

/-- **Section 4.4 (`T₁(NCL₃,₁)` single `Aut(NCL₃,₁)`-orbit)**: any two points in
`admissibleGrassmannian K (ncl3_1 K) 1` lie in the same `Aut(NCL₃,₁)`-orbit. -/
theorem ncl3_1_admissibleGrassmannian_single_orbit {K : Type u} [Field K]
    (W₁ W₂ : admissibleGrassmannian K (ncl3_1 K) 1) :
    ∃ φ : CompatibleLieEquiv K (ncl3_1 K) (ncl3_1 K), grassmannianActAut φ W₁.1 = W₂.1 := by
  have h1 := W₁.2
  have h2 := W₂.2
  rw [mem_admissibleGrassmannian_iff] at h1 h2
  rcases h1 with ⟨ω₁_fun, hspan₁, hadm₁⟩
  rcases h2 with ⟨ω₂_fun, hspan₂, hadm₂⟩
  let b := Pi.basisFun K (Fin 1)
  have hZtop : (center K (ncl3_1 K)).toSubmodule = ⊤ := by
    ext x; simp only [mem_center_iff, Submodule.mem_top, iff_true]
    exact ⟨fun _ ↦ by ext k; simp only [bracket₁_coord3Param_val]; fin_cases k <;> simp,
      fun _ ↦ by ext k; simp only [bracket₂_coord3Param_val]; fin_cases k <;> simp⟩
  have hadm_0 : (ω₁_fun 0).IsAdmissible := by
    rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, top_inf_eq]
    rw [hZtop, inf_top_eq] at hadm₁
    have him : ⨅ i : Fin 1, (ω₁_fun i).annihilator = (ω₁_fun 0).annihilator :=
      le_antisymm (iInf_le _ 0) (le_iInf fun i ↦ by fin_cases i; exact le_rfl)
    rwa [← him]
  have hadm_2 : (ω₂_fun 0).IsAdmissible := by
    rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, top_inf_eq]
    rw [hZtop, inf_top_eq] at hadm₂
    have him : ⨅ i : Fin 1, (ω₂_fun i).annihilator = (ω₂_fun 0).annihilator :=
      le_antisymm (iInf_le _ 0) (le_iInf fun i ↦ by fin_cases i; exact le_rfl)
    rwa [← him]
  let e1 : K ≃ₗ[K] (Fin 1 → K) := (LinearEquiv.funUnique (Fin 1) K K).symm
  let ω₁' := cocycleTransport CompatibleLieEquiv.refl e1 (ω₁_fun 0)
  let ω₂' := cocycleTransport CompatibleLieEquiv.refl e1 (ω₂_fun 0)
  have hadm₁' : ω₁'.IsAdmissible := cocycleTransport_isAdmissible CompatibleLieEquiv.refl e1 hadm_0
  have hadm₂' : ω₂'.IsAdmissible := cocycleTransport_isAdmissible CompatibleLieEquiv.refl e1 hadm_2
  obtain ⟨Φ₁⟩ := ncl3_1_admissible_ext_iso_ncl4_5 (ω₁_fun 0) hadm_0
  obtain ⟨Φ₂⟩ := ncl3_1_admissible_ext_iso_ncl4_5 (ω₂_fun 0) hadm_2
  let Φ : CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_1 K) (Fin 1 → K) ω₁')
      (CompatibleCentralExtension K (ncl3_1 K) (Fin 1 → K) ω₂') :=
    ((centralExtensionTransportEquiv CompatibleLieEquiv.refl e1 (ω₁_fun 0)).symm.trans Φ₁).trans
      (Φ₂.symm.trans (centralExtensionTransportEquiv CompatibleLieEquiv.refl e1 (ω₂_fun 0)))
  have hli1 := ncl3_1_not_hasCentralComponent_helper ω₁' hadm₁'
  have hli2 := ncl3_1_not_hasCentralComponent_helper ω₂' hadm₂'
  have hnc1 : ¬ HasCentralComponent K (CompatibleCentralExtension K (ncl3_1 K) (Fin 1 → K) ω₁') :=
    (not_hasCentralComponent_iff_linearIndependent b hadm₁').mpr hli1
  have hnc2 : ¬ HasCentralComponent K (CompatibleCentralExtension K (ncl3_1 K) (Fin 1 → K) ω₂') :=
    (not_hasCentralComponent_iff_linearIndependent b hadm₂').mpr hli2
  obtain ⟨φ, hφ⟩ := (centralExtension_iso_iff_grassmannian b hadm₁' hadm₂' hnc1 hnc2).mp ⟨Φ⟩
  have hrefl : ∀ z : ncl3_1 K, (CompatibleLieEquiv.refl (R := K)).symm z = z := fun z ↦ by
    have h := (CompatibleLieEquiv.refl (R := K) (L := ncl3_1 K)).symm_apply_apply z
    rwa [CompatibleLieEquiv.refl_apply] at h
  have hW1_eq : W₁.1 = grassmannianOfLinearIndependent
      ((not_hasCentralComponent_iff_linearIndependent b hadm₁').mp hnc1) := by
    apply Grassmannian.ext
    rw [hspan₁, grassmannianOfLinearIndependent_submodule]
    congr 1; ext c
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      refine ⟨0, congr_arg (secondCohomologyMk K (ncl3_1 K) K) ?_⟩
      ext x y <;> simp [b, ω₁', e1, hrefl, cocycleComponent_val₁, cocycleComponent_val₂]
    · rintro ⟨i, rfl⟩; fin_cases i
      refine ⟨0, congr_arg (secondCohomologyMk K (ncl3_1 K) K) ?_⟩
      ext x y <;> simp [b, ω₁', e1, hrefl, cocycleComponent_val₁, cocycleComponent_val₂]
  have hW2_eq : W₂.1 = grassmannianOfLinearIndependent
      ((not_hasCentralComponent_iff_linearIndependent b hadm₂').mp hnc2) := by
    apply Grassmannian.ext
    rw [hspan₂, grassmannianOfLinearIndependent_submodule]
    congr 1; ext c
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      refine ⟨0, congr_arg (secondCohomologyMk K (ncl3_1 K) K) ?_⟩
      ext x y <;> simp [b, ω₂', e1, hrefl, cocycleComponent_val₁, cocycleComponent_val₂]
    · rintro ⟨i, rfl⟩; fin_cases i
      refine ⟨0, congr_arg (secondCohomologyMk K (ncl3_1 K) K) ?_⟩
      ext x y <;> simp [b, ω₂', e1, hrefl, cocycleComponent_val₁, cocycleComponent_val₂]
  have hW : W₁.1 = grassmannianActAut φ W₂.1 := by rw [hW1_eq, hW2_eq, hφ]
  refine ⟨φ.symm, ?_⟩
  rw [hW, ← grassmannianActAut_trans]
  have hcomp : φ.symm.trans φ = CompatibleLieEquiv.refl := DFunLike.ext _ _ fun x ↦ by simp
  rw [hcomp, grassmannianActAut_refl]

end Ncl31Orbits

end Papers.arxiv_2406_04036
