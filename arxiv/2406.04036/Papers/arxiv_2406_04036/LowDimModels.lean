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
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Nilpotent Compatible Lie Algebra Models (`n ≤ 4`)

This file formalizes explicit coordinate models on `Fin n → K` (`n = 1, 2, 3, 4`) for all 27
nilpotent compatible Lie algebra families in Section 4 of `arXiv:2406.04036v2` (including the two
repaired extensions `ncl4_20` and `ncl4_21`) over standard Lean axioms:

* **Canonical coordinate carrier**: `CoordCompatibleLie K n b₁ b₂` wraps `Fin n → K` with
  `AddCommGroup`, `Module K`, `FiniteDimensional K`, `Module.finrank = n`, and constructors
  `mkCoordCompatibleLieRing` and `mkCoordCompatibleLie` verifying alternativity, Jacobi, and
  mixed Jacobi identities.
* **All 27 nilpotent families up to dimension 4**: `ncl1`, `ncl2`, `ncl3_1`..`ncl3_4`, and
  `ncl4_1`..`ncl4_21` (including `ncl4_20` with `[e₀, e₁] = e₂`, `{e₀, e₁} = e₃`, `dim Z = 2`,
  and `ncl4_21^α` with `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₁} = α e₂ + e₃`,
  `{e₁, e₂} = α e₃`, `dim Z = 1`).
* **Nilpotency & exact center dimensions**: proofs of `CompatibleLieAlgebra.IsNilpotent K` and
  exact `Module.finrank K (CompatibleLieAlgebra.center K _)` for all 27 models.
* **Parameter isomorphism criteria (`ncl4_9`, `ncl4_14`, `ncl4_19`)**: explicit diagonal
  isomorphisms `ncl4_9 K β ≃ ncl4_9 K β'`, `ncl4_14 K β ≃ ncl4_14 K β'`, and
  `ncl4_19 K α β ≃ ncl4_19 K α' β' ↔ α = α'` for all nonzero `β, β'` over any field `K`
  (together with the rational counterexample `ncl4_9 ℚ 1 ≃ ncl4_9 ℚ 2` showing why the `GL₁(K)`
  scaling factor removes the cube-root necessity claimed in Section 4.4–4.5).
* **Section 4.6 skew-isomorphism pairings**: explicit `CompatibleLieSkewEquiv` witnesses for
  every self skew-isomorphic algebra and every skew-isomorphic pair up to dimension 4.
-/

public section

universe u

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

/-! ### Canonical Coordinate Carrier and Bilinear Builders -/

/-- Coordinate carrier `Fin n → K` equipped with a pair of `K`-bilinear brackets `b₁, b₂` for
constructing explicit finite-dimensional compatible Lie algebras. -/
@[ext]
structure CoordCompatibleLie (K : Type u) [CommRing K] (n : ℕ)
    (b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) where
  /-- The underlying coordinate vector in `Fin n → K`. -/
  val : Fin n → K

namespace CoordCompatibleLie

variable {K : Type u} [CommRing K] {n : ℕ}
  {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}

instance : AddCommGroup (CoordCompatibleLie K n b₁ b₂) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  nsmul_zero _ := by ext i; exact zero_nsmul _
  nsmul_succ _ _ := by ext i; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext i; exact zero_zsmul _
  zsmul_succ' m x := by ext i; exact SubNegMonoid.zsmul_succ' m (x.val i)
  zsmul_neg' m x := by ext i; exact SubNegMonoid.zsmul_neg' m (x.val i)
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext i; exact add_comm _ _

instance : Module K (CoordCompatibleLie K n b₁ b₂) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by ext i; exact one_smul K _
  mul_smul r s _ := by ext i; exact mul_smul r s _
  smul_zero r := by ext i; exact smul_zero r
  smul_add r _ _ := by ext i; exact smul_add r _ _
  add_smul r s _ := by ext i; exact add_smul r s _
  zero_smul _ := by ext i; exact zero_smul K _

@[simp] theorem zero_val : (0 : CoordCompatibleLie K n b₁ b₂).val = 0 := rfl
@[simp] theorem add_val (x y : CoordCompatibleLie K n b₁ b₂) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : CoordCompatibleLie K n b₁ b₂) : (-x).val = -x.val := rfl
@[simp] theorem smul_val (r : K) (x : CoordCompatibleLie K n b₁ b₂) :
    (r • x).val = r • x.val := rfl

variable (K n b₁ b₂)

/-- The canonical `K`-linear equivalence between `CoordCompatibleLie K n b₁ b₂` and
`Fin n → K`. -/
@[expose]
def linearEquiv : CoordCompatibleLie K n b₁ b₂ ≃ₗ[K] (Fin n → K) where
  toFun := CoordCompatibleLie.val
  invFun := CoordCompatibleLie.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (x : CoordCompatibleLie K n b₁ b₂) :
    linearEquiv K n b₁ b₂ x = x.val := rfl
@[simp] theorem linearEquiv_symm_apply (v : Fin n → K) :
    (linearEquiv K n b₁ b₂).symm v = ⟨v⟩ := rfl

instance instFiniteDimensional {F : Type u} [Field F]
    {b₁ b₂ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)} :
    FiniteDimensional F (CoordCompatibleLie F n b₁ b₂) :=
  LinearEquiv.finiteDimensional (linearEquiv F n b₁ b₂).symm

theorem finrank_eq {F : Type u} [Field F]
    (b₁ b₂ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) :
    Module.finrank F (CoordCompatibleLie F n b₁ b₂) = n := by
  rw [(linearEquiv F n b₁ b₂).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end CoordCompatibleLie

/-- Lift a `K`-bilinear bracket on `Fin n → K` to `CoordCompatibleLie K n b₁ b₂`. -/
@[expose]
def liftCoordBilin {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    (b : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) :
    CoordCompatibleLie K n b₁ b₂ →ₗ[K] CoordCompatibleLie K n b₁ b₂ →ₗ[K]
      CoordCompatibleLie K n b₁ b₂ where
  toFun x :=
    { toFun := fun y ↦ ⟨b x.val y.val⟩
      map_add' := fun y₁ y₂ ↦ by ext i; exact congr_fun (map_add (b x.val) y₁.val y₂.val) i
      map_smul' := fun r y ↦ by ext i; exact congr_fun (map_smul (b x.val) r y.val) i }
  map_add' x₁ x₂ := by
    ext y i; exact congr_fun (LinearMap.congr_fun (map_add b x₁.val x₂.val) y.val) i
  map_smul' r x := by
    ext y i; exact congr_fun (LinearMap.congr_fun (map_smul b r x.val) y.val) i

/-- Construct a `CompatibleLieRing` on `CoordCompatibleLie K n b₁ b₂` from two alternating
`K`-bilinear Lie brackets whose sum satisfies the Jacobi identity. -/
@[expose, instance_reducible]
def mkCoordCompatibleLieRing {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    (hself₁ : ∀ x, b₁ x x = 0)
    (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0)
    (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z))
    (hleib₁₂ : ∀ x y z, (b₁ + b₂) x ((b₁ + b₂) y z) =
      (b₁ + b₂) ((b₁ + b₂) x y) z + (b₁ + b₂) y ((b₁ + b₂) x z)) :
    CompatibleLieRing (CoordCompatibleLie K n b₁ b₂) where
  bracket₁ :=
    { toFun := fun x ↦ (liftCoordBilin b₁ x).toAddMonoidHom
      map_add' := fun x y ↦ by
        ext z i; exact congr_fun (congr_arg CoordCompatibleLie.val
          (LinearMap.congr_fun (map_add (liftCoordBilin b₁) x y) z)) i
      map_zero' := by
        ext z i; exact congr_fun (congr_arg CoordCompatibleLie.val
          (LinearMap.congr_fun (map_zero (liftCoordBilin (b₁ := b₁) (b₂ := b₂) b₁)) z)) i }
  bracket₂ :=
    { toFun := fun x ↦ (liftCoordBilin b₂ x).toAddMonoidHom
      map_add' := fun x y ↦ by
        ext z i; exact congr_fun (congr_arg CoordCompatibleLie.val
          (LinearMap.congr_fun (map_add (liftCoordBilin b₂) x y) z)) i
      map_zero' := by
        ext z i; exact congr_fun (congr_arg CoordCompatibleLie.val
          (LinearMap.congr_fun (map_zero (liftCoordBilin (b₁ := b₁) (b₂ := b₂) b₂)) z)) i }
  bracket₁_self x := by ext i; exact congr_fun (hself₁ x.val) i
  leibniz₁ x y z := by ext i; exact congr_fun (hleib₁ x.val y.val z.val) i
  bracket₂_self x := by ext i; exact congr_fun (hself₂ x.val) i
  leibniz₂ x y z := by ext i; exact congr_fun (hleib₂ x.val y.val z.val) i
  mixed_jacobi x y z := by
    ext i
    have hskew₁ : ∀ u v, b₁ u v = -b₁ v u := fun u v ↦ by
      have h := hself₁ (u + v)
      simp only [map_add, LinearMap.add_apply, hself₁, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hskew₂ : ∀ u v, b₂ u v = -b₂ v u := fun u v ↦ by
      have h := hself₂ (u + v)
      simp only [map_add, LinearMap.add_apply, hself₂, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have ha := hleib₁₂ x.val y.val z.val
    simp only [LinearMap.add_apply, map_add] at ha
    rw [hleib₁ x.val y.val z.val, hleib₂ x.val y.val z.val] at ha
    have ha2 : (b₁ (b₁ x.val y.val) z.val + b₂ (b₂ x.val y.val) z.val +
          b₁ y.val (b₁ x.val z.val) + b₂ y.val (b₂ x.val z.val)) +
        (b₁ x.val (b₂ y.val z.val) + b₂ x.val (b₁ y.val z.val)) =
        (b₁ (b₁ x.val y.val) z.val + b₂ (b₂ x.val y.val) z.val +
          b₁ y.val (b₁ x.val z.val) + b₂ y.val (b₂ x.val z.val)) +
        (b₁ (b₂ x.val y.val) z.val + b₂ (b₁ x.val y.val) z.val +
          b₁ y.val (b₂ x.val z.val) + b₂ y.val (b₁ x.val z.val)) := by
      calc
        _ = (b₁ (b₁ x.val y.val) z.val + b₁ y.val (b₁ x.val z.val)) + b₂ x.val (b₁ y.val z.val) +
              (b₁ x.val (b₂ y.val z.val) +
                (b₂ (b₂ x.val y.val) z.val + b₂ y.val (b₂ x.val z.val))) := by abel
        _ = b₁ (b₁ x.val y.val) z.val + b₂ (b₁ x.val y.val) z.val +
              (b₁ (b₂ x.val y.val) z.val + b₂ (b₂ x.val y.val) z.val) +
              (b₁ y.val (b₁ x.val z.val) + b₂ y.val (b₁ x.val z.val) +
                (b₁ y.val (b₂ x.val z.val) + b₂ y.val (b₂ x.val z.val))) := ha
        _ = _ := by abel
    have hcancel := add_left_cancel ha2
    have hm' : b₂ x.val (b₁ y.val z.val) + b₁ x.val (b₂ y.val z.val) =
        b₂ (b₁ x.val y.val) z.val + b₂ y.val (b₁ x.val z.val) +
          b₁ (b₂ x.val y.val) z.val + b₁ y.val (b₂ x.val z.val) := by
      calc
        _ = b₁ x.val (b₂ y.val z.val) + b₂ x.val (b₁ y.val z.val) := add_comm _ _
        _ = b₁ (b₂ x.val y.val) z.val + b₂ (b₁ x.val y.val) z.val +
              b₁ y.val (b₂ x.val z.val) + b₂ y.val (b₁ x.val z.val) := hcancel
        _ = _ := by abel
    have e1 : b₂ (b₁ y.val z.val) x.val = -b₂ x.val (b₁ y.val z.val) := hskew₂ _ _
    have e2 : b₁ (b₂ y.val z.val) x.val = -b₁ x.val (b₂ y.val z.val) := hskew₁ _ _
    have e3 : b₂ (b₁ z.val x.val) y.val = b₂ y.val (b₁ x.val z.val) := by
      rw [hskew₁ z.val x.val, map_neg, LinearMap.neg_apply, hskew₂ (b₁ x.val z.val) y.val, neg_neg]
    have e4 : b₁ (b₂ z.val x.val) y.val = b₁ y.val (b₂ x.val z.val) := by
      rw [hskew₂ z.val x.val, map_neg, LinearMap.neg_apply, hskew₁ (b₂ x.val z.val) y.val, neg_neg]
    change (b₂ (b₁ x.val y.val) z.val + b₂ (b₁ y.val z.val) x.val + b₂ (b₁ z.val x.val) y.val +
      b₁ (b₂ x.val y.val) z.val + b₁ (b₂ y.val z.val) x.val + b₁ (b₂ z.val x.val) y.val) i = 0
    rw [e1, e2, e3, e4]
    have hsum : b₂ (b₁ x.val y.val) z.val + -b₂ x.val (b₁ y.val z.val) +
        b₂ y.val (b₁ x.val z.val) + b₁ (b₂ x.val y.val) z.val + -b₁ x.val (b₂ y.val z.val) +
        b₁ y.val (b₂ x.val z.val) = 0 := by
      calc
        _ = (b₂ (b₁ x.val y.val) z.val + b₂ y.val (b₁ x.val z.val) +
              b₁ (b₂ x.val y.val) z.val + b₁ y.val (b₂ x.val z.val)) -
              (b₂ x.val (b₁ y.val z.val) + b₁ x.val (b₂ y.val z.val)) := by abel
        _ = 0 := sub_eq_zero.mpr hm'.symm
    exact congr_fun hsum i

@[simp]
theorem mkCoordCompatibleLieRing_bracket₁_val {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    {hself₁ hleib₁ hself₂ hleib₂ hleib₁₂} (x y : CoordCompatibleLie K n b₁ b₂) :
    (@CompatibleLieRing.bracket₁ _ _
      (mkCoordCompatibleLieRing hself₁ hleib₁ hself₂ hleib₂ hleib₁₂) x y).val =
      b₁ x.val y.val := rfl

@[simp]
theorem mkCoordCompatibleLieRing_bracket₂_val {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    {hself₁ hleib₁ hself₂ hleib₂ hleib₁₂} (x y : CoordCompatibleLie K n b₁ b₂) :
    (@CompatibleLieRing.bracket₂ _ _
      (mkCoordCompatibleLieRing hself₁ hleib₁ hself₂ hleib₂ hleib₁₂) x y).val =
      b₂ x.val y.val := rfl

/-- Construct a `CompatibleLieAlgebra` on `CoordCompatibleLie K n b₁ b₂` from two alternating
`K`-bilinear Lie brackets whose sum satisfies the Jacobi identity. -/
theorem mkCoordCompatibleLie {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    (hself₁ : ∀ x, b₁ x x = 0)
    (hleib₁ : ∀ x y z, b₁ x (b₁ y z) = b₁ (b₁ x y) z + b₁ y (b₁ x z))
    (hself₂ : ∀ x, b₂ x x = 0)
    (hleib₂ : ∀ x y z, b₂ x (b₂ y z) = b₂ (b₂ x y) z + b₂ y (b₂ x z))
    (hleib₁₂ : ∀ x y z, (b₁ + b₂) x ((b₁ + b₂) y z) =
      (b₁ + b₂) ((b₁ + b₂) x y) z + (b₁ + b₂) y ((b₁ + b₂) x z)) :
    @CompatibleLieAlgebra K (CoordCompatibleLie K n b₁ b₂) _ _ _
      (mkCoordCompatibleLieRing hself₁ hleib₁ hself₂ hleib₂ hleib₁₂) :=
  @CompatibleLieAlgebra.mk K (CoordCompatibleLie K n b₁ b₂) _ _ _
    (mkCoordCompatibleLieRing hself₁ hleib₁ hself₂ hleib₂ hleib₁₂)
    (fun r x y ↦ by ext i; exact congr_fun (congr_arg CoordCompatibleLie.val
      (map_smul (liftCoordBilin (b₁ := b₁) (b₂ := b₂) b₁ x) r y)) i)
    (fun r x y ↦ by ext i; exact congr_fun (congr_arg CoordCompatibleLie.val
      (map_smul (liftCoordBilin (b₁ := b₁) (b₂ := b₂) b₂ x) r y)) i)

/-- Construct a vector in `Fin 1 → K`. -/
@[expose] def vec1 {K : Type u} (a : K) : Fin 1 → K | 0 => a
/-- Construct a vector in `Fin 2 → K`. -/
@[expose] def vec2 {K : Type u} (a b : K) : Fin 2 → K | 0 => a | 1 => b
/-- Construct a vector in `Fin 3 → K`. -/
@[expose] def vec3 {K : Type u} (a b c : K) : Fin 3 → K | 0 => a | 1 => b | 2 => c
/-- Construct a vector in `Fin 4 → K`. -/
@[expose] def vec4 {K : Type u} (a b c d : K) : Fin 4 → K
  | 0 => a | 1 => b | 2 => c | 3 => d

@[simp] theorem vec1_zero {K : Type u} (a : K) : vec1 a 0 = a := rfl
@[simp] theorem vec2_zero {K : Type u} (a b : K) : vec2 a b 0 = a := rfl
@[simp] theorem vec2_one {K : Type u} (a b : K) : vec2 a b 1 = b := rfl
@[simp] theorem vec3_zero {K : Type u} (a b c : K) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_one {K : Type u} (a b c : K) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_two {K : Type u} (a b c : K) : vec3 a b c 2 = c := rfl
@[simp] theorem vec4_zero {K : Type u} (a b c d : K) : vec4 a b c d 0 = a := rfl
@[simp] theorem vec4_one {K : Type u} (a b c d : K) : vec4 a b c d 1 = b := rfl
@[simp] theorem vec4_two {K : Type u} (a b c d : K) : vec4 a b c d 2 = c := rfl
@[simp] theorem vec4_three {K : Type u} (a b c d : K) : vec4 a b c d 3 = d := rfl

/-- Parameterized `K`-bilinear bracket `[e₀, e₁] = c • e₂` on `Fin 3 → K`. -/
@[expose]
def mkBilin3Param (K : Type u) [CommRing K] (c : K) :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun u :=
    { toFun := fun v ↦ vec3 0 0 (c * (u 0 * v 1 - u 1 * v 0))
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext v i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext v i; fin_cases i <;> simp; ring

@[simp]
theorem mkBilin3Param_apply {K : Type u} [CommRing K] (c : K) (u v : Fin 3 → K) :
    mkBilin3Param K c u v = vec3 0 0 (c * (u 0 * v 1 - u 1 * v 0)) := rfl

theorem mkBilin3Param_self {K : Type u} [CommRing K] (c : K) (x : Fin 3 → K) :
    mkBilin3Param K c x x = 0 := by
  ext i; fin_cases i <;> simp [mkBilin3Param]; ring

theorem mkBilin3Param_leibniz {K : Type u} [CommRing K] (c : K) (x y z : Fin 3 → K) :
    mkBilin3Param K c x (mkBilin3Param K c y z) =
      mkBilin3Param K c (mkBilin3Param K c x y) z +
        mkBilin3Param K c y (mkBilin3Param K c x z) := by
  ext i; fin_cases i <;> simp [mkBilin3Param]

theorem mkBilin3Param_add {K : Type u} [CommRing K] (c₁ c₂ : K) :
    mkBilin3Param K c₁ + mkBilin3Param K c₂ = mkBilin3Param K (c₁ + c₂) := by
  ext u v i; fin_cases i <;> simp [mkBilin3Param]; ring

/-- Parameterized `K`-bilinear bracket `[e₀, e₁] = c • e₂ + d₃ • e₃`, `[e₁, e₂] = d₁ • e₃`,
`[e₀, e₂] = d₂ • e₃` on `Fin 4 → K`, covering all 21 four-dimensional families. -/
@[expose]
def mkBilin4Param (K : Type u) [CommRing K] (c d₁ d₂ d₃ : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun u :=
    { toFun := fun v ↦
        vec4 0 0 (c * (u 0 * v 1 - u 1 * v 0))
          (d₁ * (u 1 * v 2 - u 2 * v 1) + d₂ * (u 0 * v 2 - u 2 * v 0) +
            d₃ * (u 0 * v 1 - u 1 * v 0))
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext v i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext v i; fin_cases i <;> simp <;> ring

@[simp]
theorem mkBilin4Param_apply {K : Type u} [CommRing K] (c d₁ d₂ d₃ : K) (u v : Fin 4 → K) :
    mkBilin4Param K c d₁ d₂ d₃ u v =
      vec4 0 0 (c * (u 0 * v 1 - u 1 * v 0))
        (d₁ * (u 1 * v 2 - u 2 * v 1) + d₂ * (u 0 * v 2 - u 2 * v 0) +
          d₃ * (u 0 * v 1 - u 1 * v 0)) := rfl

theorem mkBilin4Param_self {K : Type u} [CommRing K] (c d₁ d₂ d₃ : K) (x : Fin 4 → K) :
    mkBilin4Param K c d₁ d₂ d₃ x x = 0 := by
  ext i; fin_cases i <;> simp [mkBilin4Param] <;> ring

theorem mkBilin4Param_leibniz {K : Type u} [CommRing K] (c d₁ d₂ d₃ : K) (x y z : Fin 4 → K) :
    mkBilin4Param K c d₁ d₂ d₃ x (mkBilin4Param K c d₁ d₂ d₃ y z) =
      mkBilin4Param K c d₁ d₂ d₃ (mkBilin4Param K c d₁ d₂ d₃ x y) z +
        mkBilin4Param K c d₁ d₂ d₃ y (mkBilin4Param K c d₁ d₂ d₃ x z) := by
  ext i; fin_cases i <;> simp [mkBilin4Param]; ring

theorem mkBilin4Param_add {K : Type u} [CommRing K] (c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    mkBilin4Param K c d₁ d₂ d₃ + mkBilin4Param K c' d'₁ d'₂ d'₃ =
      mkBilin4Param K (c + c') (d₁ + d'₁) (d₂ + d'₂) (d₃ + d'₃) := by
  ext u v i; fin_cases i <;> simp [mkBilin4Param] <;> ring

/-! ### All 27 Nilpotent Compatible Lie Algebra Models (`n = 1, 2, 3, 4`) -/

/-- `NCL₁`: 1-dimensional abelian compatible Lie algebra. -/
abbrev ncl1 (K : Type u) [CommRing K] : Type u := CoordCompatibleLie K 1 0 0
@[instance_reducible]
instance instCompatibleLieRing_ncl1 (K : Type u) [CommRing K] : CompatibleLieRing (ncl1 K) :=
  mkCoordCompatibleLieRing (fun _ ↦ rfl) (fun _ _ _ ↦ by simp) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
@[simp] theorem bracket₁_ncl1 {K : Type u} [CommRing K] (x y : ncl1 K) :
    (⁅x, y⁆₁ : ncl1 K) = 0 := by
  ext i; exact mkCoordCompatibleLieRing_bracket₁_val x y ▸ rfl
@[simp] theorem bracket₂_ncl1 {K : Type u} [CommRing K] (x y : ncl1 K) :
    (⁅x, y⁆₂ : ncl1 K) = 0 := by
  ext i; exact mkCoordCompatibleLieRing_bracket₂_val x y ▸ rfl
instance instCompatibleLieAlgebra_ncl1 (K : Type u) [CommRing K] :
    CompatibleLieAlgebra K (ncl1 K) :=
  mkCoordCompatibleLie (fun _ ↦ rfl) (fun _ _ _ ↦ by simp) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- `NCL₂`: 2-dimensional abelian compatible Lie algebra. -/
abbrev ncl2 (K : Type u) [CommRing K] : Type u := CoordCompatibleLie K 2 0 0
@[instance_reducible]
instance instCompatibleLieRing_ncl2 (K : Type u) [CommRing K] : CompatibleLieRing (ncl2 K) :=
  mkCoordCompatibleLieRing (fun _ ↦ rfl) (fun _ _ _ ↦ by simp) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
@[simp] theorem bracket₁_ncl2 {K : Type u} [CommRing K] (x y : ncl2 K) :
    (⁅x, y⁆₁ : ncl2 K) = 0 := by
  ext i; exact mkCoordCompatibleLieRing_bracket₁_val x y ▸ rfl
@[simp] theorem bracket₂_ncl2 {K : Type u} [CommRing K] (x y : ncl2 K) :
    (⁅x, y⁆₂ : ncl2 K) = 0 := by
  ext i; exact mkCoordCompatibleLieRing_bracket₂_val x y ▸ rfl
instance instCompatibleLieAlgebra_ncl2 (K : Type u) [CommRing K] :
    CompatibleLieAlgebra K (ncl2 K) :=
  mkCoordCompatibleLie (fun _ ↦ rfl) (fun _ _ _ ↦ by simp) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- `NCL₃,₁`: 3-dimensional abelian compatible Lie algebra. -/
abbrev ncl3_1 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 3 (mkBilin3Param K 0) (mkBilin3Param K 0)
/-- `NCL₃,₂`: 3-dimensional nilpotent compatible Lie algebra with `[e₀, e₁] = e₂`. -/
abbrev ncl3_2 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 3 (mkBilin3Param K 1) (mkBilin3Param K 0)
/-- `NCL₃,₃`: 3-dimensional nilpotent compatible Lie algebra with `{e₀, e₁} = e₂`. -/
abbrev ncl3_3 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 3 (mkBilin3Param K 0) (mkBilin3Param K 1)
/-- `NCL₃,₄^α`: `[e₀, e₁] = e₂` and `{e₀, e₁} = α • e₂` (`α ≠ 0`). -/
abbrev ncl3_4 (K : Type u) [CommRing K] (α : K) : Type u :=
  CoordCompatibleLie K 3 (mkBilin3Param K 1) (mkBilin3Param K α)

@[instance_reducible]
instance instCompatibleLieRing_coord3Param (K : Type u) [CommRing K] (c₁ c₂ : K) :
    CompatibleLieRing (CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)) :=
  mkCoordCompatibleLieRing (mkBilin3Param_self c₁) (mkBilin3Param_leibniz c₁)
    (mkBilin3Param_self c₂) (mkBilin3Param_leibniz c₂)
    (fun x y z ↦ by rw [mkBilin3Param_add]; exact mkBilin3Param_leibniz (c₁ + c₂) x y z)
@[simp] theorem bracket₁_coord3Param_val {K : Type u} [CommRing K] {c₁ c₂ : K}
    (x y : CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)) :
    (⁅x, y⁆₁ : CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)).val =
      mkBilin3Param K c₁ x.val y.val :=
  mkCoordCompatibleLieRing_bracket₁_val x y
@[simp] theorem bracket₂_coord3Param_val {K : Type u} [CommRing K] {c₁ c₂ : K}
    (x y : CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)) :
    (⁅x, y⁆₂ : CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)).val =
      mkBilin3Param K c₂ x.val y.val :=
  mkCoordCompatibleLieRing_bracket₂_val x y
instance instCompatibleLieAlgebra_coord3Param (K : Type u) [CommRing K] (c₁ c₂ : K) :
    CompatibleLieAlgebra K (CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)) :=
  mkCoordCompatibleLie (mkBilin3Param_self c₁) (mkBilin3Param_leibniz c₁)
    (mkBilin3Param_self c₂) (mkBilin3Param_leibniz c₂)
    (fun x y z ↦ by rw [mkBilin3Param_add]; exact mkBilin3Param_leibniz (c₁ + c₂) x y z)

/-- `NCL₄,₁`: 4-dimensional abelian compatible Lie algebra. -/
abbrev ncl4_1 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 0 0 0) (mkBilin4Param K 0 0 0 0)
/-- `NCL₄,₂`: `[e₀, e₁] = e₂` (`dim Z = 2`). -/
abbrev ncl4_2 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 0 0 0) (mkBilin4Param K 0 0 0 0)
/-- `NCL₄,₃`: `{e₀, e₁} = e₂` (`dim Z = 2`). -/
abbrev ncl4_3 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 0 0 0) (mkBilin4Param K 1 0 0 0)
/-- `NCL₄,₄^α`: `[e₀, e₁] = e₂`, `{e₀, e₁} = α • e₂` (`α ≠ 0`, `dim Z = 2`). -/
abbrev ncl4_4 (K : Type u) [CommRing K] (α : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 0 0 0) (mkBilin4Param K α 0 0 0)
/-- `NCL₄,₅`: `[e₁, e₂] = e₃`, `{e₀, e₂} = e₃` (`dim Z = 1`). -/
abbrev ncl4_5 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 1 0 0) (mkBilin4Param K 0 0 1 0)
/-- `NCL₄,₆`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃` (`dim Z = 1`). -/
abbrev ncl4_6 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K 0 0 0 0)
/-- `NCL₄,₇`: `[e₀, e₁] = e₂`, `{e₁, e₂} = e₃` (`dim Z = 1`). -/
abbrev ncl4_7 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 0 0 0) (mkBilin4Param K 0 1 0 0)
/-- `NCL₄,₈^β`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₁, e₂} = β • e₃` (`β ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_8 (K : Type u) [CommRing K] (β : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K 0 β 0 0)
/-- `NCL₄,₉^β`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₂} = β • e₃` (`β ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_9 (K : Type u) [CommRing K] (β : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K 0 0 β 0)
/-- `NCL₄,₁₀`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₁} = e₃` (`dim Z = 1`). -/
abbrev ncl4_10 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K 0 0 0 1)
/-- `NCL₄,₁₁`: `{e₀, e₁} = e₂`, `{e₁, e₂} = e₃` (`dim Z = 1`). -/
abbrev ncl4_11 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 0 0 0) (mkBilin4Param K 1 1 0 0)
/-- `NCL₄,₁₂`: `{e₀, e₁} = e₂`, `[e₁, e₂] = e₃` (`dim Z = 1`). -/
abbrev ncl4_12 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 1 0 0) (mkBilin4Param K 1 0 0 0)
/-- `NCL₄,₁₃^β`: `{e₀, e₁} = e₂`, `{e₁, e₂} = e₃`, `[e₁, e₂] = β • e₃` (`β ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_13 (K : Type u) [CommRing K] (β : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 β 0 0) (mkBilin4Param K 1 1 0 0)
/-- `NCL₄,₁₄^β`: `{e₀, e₁} = e₂`, `{e₁, e₂} = e₃`, `[e₀, e₂] = β • e₃` (`β ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_14 (K : Type u) [CommRing K] (β : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 0 β 0) (mkBilin4Param K 1 1 0 0)
/-- `NCL₄,₁₅`: `{e₀, e₁} = e₂`, `{e₁, e₂} = e₃`, `[e₀, e₁] = e₃` (`dim Z = 1`). -/
abbrev ncl4_15 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 0 0 0 1) (mkBilin4Param K 1 1 0 0)
/-- `NCL₄,₁₆^α`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₁} = α • e₂` (`α ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_16 (K : Type u) [CommRing K] (α : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K α 0 0 0)
/-- `NCL₄,₁₇^α`: `[e₀, e₁] = e₂`, `{e₀, e₁} = α • e₂`, `{e₁, e₂} = e₃` (`α ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_17 (K : Type u) [CommRing K] (α : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 0 0 0) (mkBilin4Param K α 1 0 0)
/-- `NCL₄,₁₈^{α,β}`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₁} = α • e₂`,
`{e₁, e₂} = β • e₃` (`α, β ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_18 (K : Type u) [CommRing K] (α β : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K α β 0 0)
/-- `NCL₄,₁₉^{α,β}`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₁} = α • e₂`,
`{e₀, e₂} = β • e₃` (`α, β ≠ 0`, `dim Z = 1`). -/
abbrev ncl4_19 (K : Type u) [CommRing K] (α β : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K α 0 β 0)
/-- `NCL₄,₂₀`: `[e₀, e₁] = e₂` and `{e₀, e₁} = e₃` (`dim Z = 2`, no central components). -/
abbrev ncl4_20 (K : Type u) [CommRing K] : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 0 0 0) (mkBilin4Param K 0 0 0 1)
/-- `NCL₄,₂₁^α`: `[e₀, e₁] = e₂`, `[e₁, e₂] = e₃`, `{e₀, e₁} = α • e₂ + e₃`,
`{e₁, e₂} = α • e₃` (`α ≠ 0`, `dim Z = 1`, omitted `NCL₃,₄^α` extension from `α' = α`). -/
abbrev ncl4_21 (K : Type u) [CommRing K] (α : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K α α 0 1)

@[instance_reducible]
instance instCompatibleLieRing_coord4Param (K : Type u) [CommRing K]
    (c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    CompatibleLieRing
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) :=
  mkCoordCompatibleLieRing (mkBilin4Param_self c d₁ d₂ d₃) (mkBilin4Param_leibniz c d₁ d₂ d₃)
    (mkBilin4Param_self c' d'₁ d'₂ d'₃) (mkBilin4Param_leibniz c' d'₁ d'₂ d'₃)
    (fun x y z ↦ by rw [mkBilin4Param_add]; exact mkBilin4Param_leibniz _ _ _ _ x y z)
@[simp] theorem bracket₁_coord4Param_val {K : Type u} [CommRing K] {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K}
    (x y : CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃)
      (mkBilin4Param K c' d'₁ d'₂ d'₃)) :
    (⁅x, y⁆₁ : CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃)
      (mkBilin4Param K c' d'₁ d'₂ d'₃)).val = mkBilin4Param K c d₁ d₂ d₃ x.val y.val :=
  mkCoordCompatibleLieRing_bracket₁_val x y
@[simp] theorem bracket₂_coord4Param_val {K : Type u} [CommRing K] {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K}
    (x y : CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃)
      (mkBilin4Param K c' d'₁ d'₂ d'₃)) :
    (⁅x, y⁆₂ : CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃)
      (mkBilin4Param K c' d'₁ d'₂ d'₃)).val = mkBilin4Param K c' d'₁ d'₂ d'₃ x.val y.val :=
  mkCoordCompatibleLieRing_bracket₂_val x y
instance instCompatibleLieAlgebra_coord4Param (K : Type u) [CommRing K]
    (c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    CompatibleLieAlgebra K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) :=
  mkCoordCompatibleLie (mkBilin4Param_self c d₁ d₂ d₃) (mkBilin4Param_leibniz c d₁ d₂ d₃)
    (mkBilin4Param_self c' d'₁ d'₂ d'₃) (mkBilin4Param_leibniz c' d'₁ d'₂ d'₃)
    (fun x y z ↦ by rw [mkBilin4Param_add]; exact mkBilin4Param_leibniz _ _ _ _ x y z)

/-! ### Nilpotency and Exact Center Dimensions for All 27 Models -/

private theorem isNilpotent_coord3Param (K : Type u) [CommRing K] (c₁ c₂ : K) :
    IsNilpotent K (CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)) := by
  rw [isNilpotent_iff_nested_brackets]; refine ⟨2, fun b xs x ↦ ?_⟩
  change (if b 0 then ⁅xs 0, if b 1 then ⁅xs 1, x⁆₁ else ⁅xs 1, x⁆₂⁆₁
    else ⁅xs 0, if b 1 then ⁅xs 1, x⁆₁ else ⁅xs 1, x⁆₂⁆₂) = 0
  split_ifs <;> ext i <;>
    simp only [bracket₁_coord3Param_val, bracket₂_coord3Param_val, CoordCompatibleLie.zero_val,
      Pi.zero_apply] <;>
    fin_cases i <;> simp [mkBilin3Param]

private theorem isNilpotent_coord4Param (K : Type u) [CommRing K]
    (c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    IsNilpotent K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) := by
  rw [isNilpotent_iff_nested_brackets]; refine ⟨3, fun b xs x ↦ ?_⟩
  change (if b 0 then
      ⁅xs 0, if b 1 then ⁅xs 1, if b 2 then ⁅xs 2, x⁆₁ else ⁅xs 2, x⁆₂⁆₁
        else ⁅xs 1, if b 2 then ⁅xs 2, x⁆₁ else ⁅xs 2, x⁆₂⁆₂⁆₁
    else
      ⁅xs 0, if b 1 then ⁅xs 1, if b 2 then ⁅xs 2, x⁆₁ else ⁅xs 2, x⁆₂⁆₁
        else ⁅xs 1, if b 2 then ⁅xs 2, x⁆₁ else ⁅xs 2, x⁆₂⁆₂⁆₂) = 0
  split_ifs <;> ext i <;>
    simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val, CoordCompatibleLie.zero_val,
      Pi.zero_apply] <;>
    fin_cases i <;> simp [mkBilin4Param]

private abbrev N3 := isNilpotent_coord3Param
private abbrev N4 := isNilpotent_coord4Param

theorem ncl1_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl1 K) := by
  rw [isNilpotent_iff_nested_brackets]; refine ⟨1, fun b xs x ↦ ?_⟩
  change (if b 0 then ⁅xs 0, x⁆₁ else ⁅xs 0, x⁆₂) = 0
  split_ifs <;> simp
theorem ncl2_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl2 K) := by
  rw [isNilpotent_iff_nested_brackets]; refine ⟨1, fun b xs x ↦ ?_⟩
  change (if b 0 then ⁅xs 0, x⁆₁ else ⁅xs 0, x⁆₂) = 0
  split_ifs <;> simp
theorem ncl3_1_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl3_1 K) := N3 K 0 0
theorem ncl3_2_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl3_2 K) := N3 K 1 0
theorem ncl3_3_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl3_3 K) := N3 K 0 1
theorem ncl3_4_isNilpotent (K : Type u) [CommRing K] (α : K) : IsNilpotent K (ncl3_4 K α) :=
  N3 K 1 α
theorem ncl4_1_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_1 K) :=
  N4 K 0 0 0 0 0 0 0 0
theorem ncl4_2_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_2 K) :=
  N4 K 1 0 0 0 0 0 0 0
theorem ncl4_3_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_3 K) :=
  N4 K 0 0 0 0 1 0 0 0
theorem ncl4_4_isNilpotent (K : Type u) [CommRing K] (α : K) : IsNilpotent K (ncl4_4 K α) :=
  N4 K 1 0 0 0 α 0 0 0
theorem ncl4_5_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_5 K) :=
  N4 K 0 1 0 0 0 0 1 0
theorem ncl4_6_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_6 K) :=
  N4 K 1 1 0 0 0 0 0 0
theorem ncl4_7_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_7 K) :=
  N4 K 1 0 0 0 0 1 0 0
theorem ncl4_8_isNilpotent (K : Type u) [CommRing K] (β : K) : IsNilpotent K (ncl4_8 K β) :=
  N4 K 1 1 0 0 0 β 0 0
theorem ncl4_9_isNilpotent (K : Type u) [CommRing K] (β : K) : IsNilpotent K (ncl4_9 K β) :=
  N4 K 1 1 0 0 0 0 β 0
theorem ncl4_10_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_10 K) :=
  N4 K 1 1 0 0 0 0 0 1
theorem ncl4_11_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_11 K) :=
  N4 K 0 0 0 0 1 1 0 0
theorem ncl4_12_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_12 K) :=
  N4 K 0 1 0 0 1 0 0 0
theorem ncl4_13_isNilpotent (K : Type u) [CommRing K] (β : K) : IsNilpotent K (ncl4_13 K β) :=
  N4 K 0 β 0 0 1 1 0 0
theorem ncl4_14_isNilpotent (K : Type u) [CommRing K] (β : K) : IsNilpotent K (ncl4_14 K β) :=
  N4 K 0 0 β 0 1 1 0 0
theorem ncl4_15_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_15 K) :=
  N4 K 0 0 0 1 1 1 0 0
theorem ncl4_16_isNilpotent (K : Type u) [CommRing K] (α : K) : IsNilpotent K (ncl4_16 K α) :=
  N4 K 1 1 0 0 α 0 0 0
theorem ncl4_17_isNilpotent (K : Type u) [CommRing K] (α : K) : IsNilpotent K (ncl4_17 K α) :=
  N4 K 1 0 0 0 α 1 0 0
theorem ncl4_18_isNilpotent (K : Type u) [CommRing K] (α β : K) :
    IsNilpotent K (ncl4_18 K α β) := N4 K 1 1 0 0 α β 0 0
theorem ncl4_19_isNilpotent (K : Type u) [CommRing K] (α β : K) :
    IsNilpotent K (ncl4_19 K α β) := N4 K 1 1 0 0 α 0 β 0
theorem ncl4_20_isNilpotent (K : Type u) [CommRing K] : IsNilpotent K (ncl4_20 K) :=
  N4 K 1 0 0 0 0 0 0 1
theorem ncl4_21_isNilpotent (K : Type u) [CommRing K] (α : K) : IsNilpotent K (ncl4_21 K α) :=
  N4 K 1 1 0 0 α α 0 1

private theorem finrank_coord3_last1 (K : Type u) [Field K]
    {b₁ b₂ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)}
    (S : Submodule K (CoordCompatibleLie K 3 b₁ b₂))
    (hS : ∀ x, x ∈ S ↔ x.val 0 = 0 ∧ x.val 1 = 0) : Module.finrank K S = 1 :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ x.1.val 2, invFun := fun a ↦ ⟨⟨vec3 0 0 a⟩, (hS _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x ↦ by
        ext i; rcases (hS x.1).mp x.2 with ⟨h0, h1⟩
        fin_cases i; · exact h0.symm
        · exact h1.symm
        · rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    |>.trans (Module.finrank_self K)

private theorem finrank_coord4_last2 (K : Type u) [Field K]
    {b₁ b₂ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (S : Submodule K (CoordCompatibleLie K 4 b₁ b₂))
    (hS : ∀ x, x ∈ S ↔ x.val 0 = 0 ∧ x.val 1 = 0) : Module.finrank K S = 2 :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ vec2 (x.1.val 2) (x.1.val 3)
      invFun := fun v ↦ ⟨⟨vec4 0 0 (v 0) (v 1)⟩, (hS _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x ↦ by
        ext i; rcases (hS x.1).mp x.2 with ⟨h0, h1⟩
        fin_cases i; · exact h0.symm
        · exact h1.symm
        · rfl
        · rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl } |>.trans (by simp)

private theorem finrank_coord4_last1 (K : Type u) [Field K]
    {b₁ b₂ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (S : Submodule K (CoordCompatibleLie K 4 b₁ b₂))
    (hS : ∀ x, x ∈ S ↔ x.val 0 = 0 ∧ x.val 1 = 0 ∧ x.val 2 = 0) : Module.finrank K S = 1 :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ x.1.val 3, invFun := fun a ↦ ⟨⟨vec4 0 0 0 a⟩, (hS _).mpr ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun x ↦ by
        ext i; rcases (hS x.1).mp x.2 with ⟨h0, h1, h2⟩
        fin_cases i; · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    |>.trans (Module.finrank_self K)

private theorem mem_center_coord3 (K : Type u) [CommRing K] (c₁ c₂ : K) (h12 : c₁ = 1 ∨ c₂ = 1)
    (x : CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂)) :
    x ∈ (center K _).toSubmodule ↔ x.val 0 = 0 ∧ x.val 1 = 0 := by
  rw [mem_center_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · rcases h12 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec3 0 1 0⟩)
        simp only [bracket₁_coord3Param_val] at h; simpa [mkBilin3Param] using h
      · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec3 1 0 0⟩)
        simp only [bracket₁_coord3Param_val] at h; simpa [mkBilin3Param] using h
    · refine ⟨?_, ?_⟩
      · have h := congr_arg (fun z ↦ z.val 2) (h2 ⟨vec3 0 1 0⟩)
        simp only [bracket₂_coord3Param_val] at h; simpa [mkBilin3Param] using h
      · have h := congr_arg (fun z ↦ z.val 2) (h2 ⟨vec3 1 0 0⟩)
        simp only [bracket₂_coord3Param_val] at h; simpa [mkBilin3Param] using h
  · ext i; simp only [bracket₁_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin3Param, h0, h1]
  · ext i; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin3Param, h0, h1]

private theorem mem_center_coord4_two (K : Type u) [CommRing K] (c₁ c₂ d₂ : K)
    (h12 : c₁ = 1 ∨ c₂ = 1)
    (x : CoordCompatibleLie K 4 (mkBilin4Param K c₁ 0 0 0) (mkBilin4Param K c₂ 0 0 d₂)) :
    x ∈ (center K _).toSubmodule ↔ x.val 0 = 0 ∧ x.val 1 = 0 := by
  rw [mem_center_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · rcases h12 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec4 0 1 0 0⟩)
        simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
      · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec4 1 0 0 0⟩)
        simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
    · refine ⟨?_, ?_⟩
      · have h := congr_arg (fun z ↦ z.val 2) (h2 ⟨vec4 0 1 0 0⟩)
        simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param] using h
      · have h := congr_arg (fun z ↦ z.val 2) (h2 ⟨vec4 1 0 0 0⟩)
        simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param] using h
  · ext i; simp only [bracket₁_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin4Param, h0, h1]
  · ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin4Param, h0, h1]

private theorem finrank_center_step3 (K : Type u) [Field K]
    (c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) (hc : c = 1 ∨ c' = 1) (hd : d₁ = 1 ∨ d'₁ = 1) :
    Module.finrank K (center K (CoordCompatibleLie K 4
      (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃))).toSubmodule = 1 := by
  refine finrank_coord4_last1 K _ fun x ↦ ?_
  rw [mem_center_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · have h01 : x.val 0 = 0 ∧ x.val 1 = 0 := by
      rcases hc with rfl | rfl
      · refine ⟨?_, ?_⟩
        · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec4 0 1 0 0⟩)
          simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
        · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec4 1 0 0 0⟩)
          simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
      · refine ⟨?_, ?_⟩
        · have h := congr_arg (fun z ↦ z.val 2) (h2 ⟨vec4 0 1 0 0⟩)
          simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param] using h
        · have h := congr_arg (fun z ↦ z.val 2) (h2 ⟨vec4 1 0 0 0⟩)
          simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param] using h
    refine ⟨h01.1, h01.2, ?_⟩
    rcases hd with rfl | rfl
    · have h := congr_arg (fun z ↦ z.val 3) (h1 ⟨vec4 0 1 0 0⟩)
      simp only [bracket₁_coord4Param_val] at h
      simpa [mkBilin4Param, h01.1, h01.2] using h
    · have h := congr_arg (fun z ↦ z.val 3) (h2 ⟨vec4 0 1 0 0⟩)
      simp only [bracket₂_coord4Param_val] at h
      simpa [mkBilin4Param, h01.1, h01.2] using h
  · ext i; simp only [bracket₁_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin4Param, h0, h1, h2]
  · ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin4Param, h0, h1, h2]

theorem finrank_center_ncl1 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl1 K)).toSubmodule = 1 := by
  have htop : (center K (ncl1 K)).toSubmodule = ⊤ := by
    ext x; simp [mem_center_iff]
  rw [htop, finrank_top, CoordCompatibleLie.finrank_eq]
theorem finrank_center_ncl2 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl2 K)).toSubmodule = 2 := by
  have htop : (center K (ncl2 K)).toSubmodule = ⊤ := by
    ext x; simp [mem_center_iff]
  rw [htop, finrank_top, CoordCompatibleLie.finrank_eq]
theorem finrank_center_ncl3_1 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl3_1 K)).toSubmodule = 3 := by
  have htop : (center K (ncl3_1 K)).toSubmodule = ⊤ := by
    ext x
    simp only [mem_center_iff, Submodule.mem_top, iff_true]
    exact ⟨fun _ ↦ by ext i; fin_cases i <;> simp [mkBilin3Param],
      fun _ ↦ by ext i; fin_cases i <;> simp [mkBilin3Param]⟩
  rw [htop, finrank_top, CoordCompatibleLie.finrank_eq]
theorem finrank_center_ncl3_2 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl3_2 K)).toSubmodule = 1 :=
  finrank_coord3_last1 K _ (mem_center_coord3 K 1 0 (Or.inl rfl))
theorem finrank_center_ncl3_3 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl3_3 K)).toSubmodule = 1 :=
  finrank_coord3_last1 K _ (mem_center_coord3 K 0 1 (Or.inr rfl))
theorem finrank_center_ncl3_4 (K : Type u) [Field K] (α : K) :
    Module.finrank K (center K (ncl3_4 K α)).toSubmodule = 1 :=
  finrank_coord3_last1 K _ (mem_center_coord3 K 1 α (Or.inl rfl))
theorem finrank_center_ncl4_1 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_1 K)).toSubmodule = 4 := by
  have htop : (center K (ncl4_1 K)).toSubmodule = ⊤ := by
    ext x
    simp only [mem_center_iff, Submodule.mem_top, iff_true]
    exact ⟨fun _ ↦ by ext i; fin_cases i <;> simp [mkBilin4Param],
      fun _ ↦ by ext i; fin_cases i <;> simp [mkBilin4Param]⟩
  rw [htop, finrank_top, CoordCompatibleLie.finrank_eq]
theorem finrank_center_ncl4_2 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_2 K)).toSubmodule = 2 :=
  finrank_coord4_last2 K _ (mem_center_coord4_two K 1 0 0 (Or.inl rfl))
theorem finrank_center_ncl4_3 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_3 K)).toSubmodule = 2 :=
  finrank_coord4_last2 K _ (mem_center_coord4_two K 0 1 0 (Or.inr rfl))
theorem finrank_center_ncl4_4 (K : Type u) [Field K] (α : K) :
    Module.finrank K (center K (ncl4_4 K α)).toSubmodule = 2 :=
  finrank_coord4_last2 K _ (mem_center_coord4_two K 1 α 0 (Or.inl rfl))
theorem finrank_center_ncl4_5 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_5 K)).toSubmodule = 1 := by
  refine finrank_coord4_last1 K _ fun x ↦ ?_
  rw [mem_center_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · have h := congr_arg (fun z ↦ z.val 3) (h2 ⟨vec4 0 0 1 0⟩)
    simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param] using h
  · have h := congr_arg (fun z ↦ z.val 3) (h1 ⟨vec4 0 0 1 0⟩)
    simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
  · have h := congr_arg (fun z ↦ z.val 3) (h1 ⟨vec4 0 1 0 0⟩)
    simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
  · ext i; simp only [bracket₁_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin4Param, h1, h2]
  · ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin4Param, h0, h2]
theorem finrank_center_ncl4_6 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_6 K)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 0 0 0 0 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_7 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_7 K)).toSubmodule = 1 :=
  finrank_center_step3 K 1 0 0 0 0 1 0 0 (Or.inl rfl) (Or.inr rfl)
theorem finrank_center_ncl4_8 (K : Type u) [Field K] (β : K) :
    Module.finrank K (center K (ncl4_8 K β)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 0 β 0 0 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_9 (K : Type u) [Field K] (β : K) :
    Module.finrank K (center K (ncl4_9 K β)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 0 0 β 0 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_10 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_10 K)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 0 0 0 1 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_11 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_11 K)).toSubmodule = 1 :=
  finrank_center_step3 K 0 0 0 0 1 1 0 0 (Or.inr rfl) (Or.inr rfl)
theorem finrank_center_ncl4_12 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_12 K)).toSubmodule = 1 :=
  finrank_center_step3 K 0 1 0 0 1 0 0 0 (Or.inr rfl) (Or.inl rfl)
theorem finrank_center_ncl4_13 (K : Type u) [Field K] (β : K) :
    Module.finrank K (center K (ncl4_13 K β)).toSubmodule = 1 :=
  finrank_center_step3 K 0 β 0 0 1 1 0 0 (Or.inr rfl) (Or.inr rfl)
theorem finrank_center_ncl4_14 (K : Type u) [Field K] (β : K) :
    Module.finrank K (center K (ncl4_14 K β)).toSubmodule = 1 :=
  finrank_center_step3 K 0 0 β 0 1 1 0 0 (Or.inr rfl) (Or.inr rfl)
theorem finrank_center_ncl4_15 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_15 K)).toSubmodule = 1 :=
  finrank_center_step3 K 0 0 0 1 1 1 0 0 (Or.inr rfl) (Or.inr rfl)
theorem finrank_center_ncl4_16 (K : Type u) [Field K] (α : K) :
    Module.finrank K (center K (ncl4_16 K α)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 α 0 0 0 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_17 (K : Type u) [Field K] (α : K) :
    Module.finrank K (center K (ncl4_17 K α)).toSubmodule = 1 :=
  finrank_center_step3 K 1 0 0 0 α 1 0 0 (Or.inl rfl) (Or.inr rfl)
theorem finrank_center_ncl4_18 (K : Type u) [Field K] (α β : K) :
    Module.finrank K (center K (ncl4_18 K α β)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 α β 0 0 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_19 (K : Type u) [Field K] (α β : K) :
    Module.finrank K (center K (ncl4_19 K α β)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 α 0 β 0 (Or.inl rfl) (Or.inl rfl)
theorem finrank_center_ncl4_20 (K : Type u) [Field K] :
    Module.finrank K (center K (ncl4_20 K)).toSubmodule = 2 :=
  finrank_coord4_last2 K _ (mem_center_coord4_two K 1 0 1 (Or.inl rfl))
theorem finrank_center_ncl4_21 (K : Type u) [Field K] (α : K) :
    Module.finrank K (center K (ncl4_21 K α)).toSubmodule = 1 :=
  finrank_center_step3 K 1 1 0 0 α α 0 1 (Or.inl rfl) (Or.inl rfl)

/-! ### Parameter Isomorphism Criteria (`ncl4_9`, `ncl4_14`, `ncl4_19`) -/

private def diagEquiv4 (K : Type u) [Field K]
    {b₁ b₂ b₁' b₂' : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (d₀ d₁ d₂ d₃ : K) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) :
    CoordCompatibleLie K 4 b₁ b₂ ≃ₗ[K] CoordCompatibleLie K 4 b₁' b₂' where
  toFun x := ⟨vec4 (d₀ * x.val 0) (d₁ * x.val 1) (d₂ * x.val 2) (d₃ * x.val 3)⟩
  invFun y := ⟨vec4 (d₀⁻¹ * y.val 0) (d₁⁻¹ * y.val 1) (d₂⁻¹ * y.val 2) (d₃⁻¹ * y.val 3)⟩
  left_inv x := by
    ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hd₀, inv_mul_cancel_left₀ hd₁,
      inv_mul_cancel_left₀ hd₂, inv_mul_cancel_left₀ hd₃]
  right_inv y := by
    ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hd₀, mul_inv_cancel_left₀ hd₁,
      mul_inv_cancel_left₀ hd₂, mul_inv_cancel_left₀ hd₃]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

@[simp]
private theorem diagEquiv4_apply (K : Type u) [Field K]
    {b₁ b₂ b₁' b₂' : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    (d₀ d₁ d₂ d₃ : K) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (x : CoordCompatibleLie K 4 b₁ b₂) :
    (diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ x).val =
      vec4 (d₀ * x.val 0) (d₁ * x.val 1) (d₂ * x.val 2) (d₃ * x.val 3) := rfl

private def mkDiagLieEquiv4 {K : Type u} [Field K]
    {b₁ b₂ b₁' b₂' : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)}
    [CompatibleLieRing (CoordCompatibleLie K 4 b₁ b₂)]
    [CompatibleLieRing (CoordCompatibleLie K 4 b₁' b₂')]
    (d₀ d₁ d₂ d₃ : K) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (h1 : ∀ x y : CoordCompatibleLie K 4 b₁ b₂,
      diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ ⁅x, y⁆₁ =
        ⁅diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ x,
         diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ y⁆₁)
    (h2 : ∀ x y : CoordCompatibleLie K 4 b₁ b₂,
      diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ ⁅x, y⁆₂ =
        ⁅diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ x,
         diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃ y⁆₂) :
    CompatibleLieEquiv K (CoordCompatibleLie K 4 b₁ b₂) (CoordCompatibleLie K 4 b₁' b₂') where
  toLinearEquiv := diagEquiv4 K (b₁' := b₁') (b₂' := b₂') d₀ d₁ d₂ d₃ hd₀ hd₁ hd₂ hd₃
  map_bracket₁' := h1
  map_bracket₂' := h2

/-- Explicit isomorphism `ncl4_9 K β ≃ ncl4_9 K β'` for all nonzero `β, β'` over any field `K`,
given by `diag(1, β'/β, β'/β, (β'/β)²)`. -/
def ncl4_9_equiv {K : Type u} [Field K] {β β' : K} (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    CompatibleLieEquiv K (ncl4_9 K β) (ncl4_9 K β') :=
  let r := β' / β
  have hr : r ≠ 0 := div_ne_zero hβ' hβ
  mkDiagLieEquiv4 1 r r (r ^ 2) one_ne_zero hr hr (pow_ne_zero 2 hr)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param, r] <;> ring)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param, r]; field_simp [hβ])

/-- Explicit isomorphism `ncl4_14 K β ≃ ncl4_14 K β'` for all nonzero `β, β'` over any field `K`,
given by `diag(1, β'/β, β'/β, (β'/β)²)`. -/
def ncl4_14_equiv {K : Type u} [Field K] {β β' : K} (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    CompatibleLieEquiv K (ncl4_14 K β) (ncl4_14 K β') :=
  let r := β' / β
  have hr : r ≠ 0 := div_ne_zero hβ' hβ
  mkDiagLieEquiv4 1 r r (r ^ 2) one_ne_zero hr hr (pow_ne_zero 2 hr)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param, r]; field_simp [hβ])
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param, r] <;> ring)

/-- Explicit isomorphism `ncl4_19 K α β ≃ ncl4_19 K α β'` for all nonzero `β, β'` over any field
`K`, given by `diag(1, β'/β, β'/β, (β'/β)²)`. -/
def ncl4_19_equiv_of_eq {K : Type u} [Field K] {α α' β β' : K}
    (hβ : β ≠ 0) (hβ' : β' ≠ 0) (hα : α = α') :
    CompatibleLieEquiv K (ncl4_19 K α β) (ncl4_19 K α' β') :=
  let r := β' / β
  have hr : r ≠ 0 := div_ne_zero hβ' hβ
  mkDiagLieEquiv4 1 r r (r ^ 2) one_ne_zero hr hr (pow_ne_zero 2 hr)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param, r] <;> ring)
    (fun x y ↦ by
      subst hα
      ext i
      simp only [diagEquiv4_apply, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param, r]
      · ring
      · field_simp [hβ])

/-- Exact isomorphism criterion for `ncl4_19 K α β`: for nonzero `β, β'` over any field `K`,
`ncl4_19 K α β ≃ ncl4_19 K α' β'` if and only if `α = α'`. -/
theorem ncl4_19_iso_iff {K : Type u} [Field K] {α α' β β' : K}
    (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    Nonempty (CompatibleLieEquiv K (ncl4_19 K α β) (ncl4_19 K α' β')) ↔ α = α' := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hα ↦ ⟨ncl4_19_equiv_of_eq hβ hβ' hα⟩⟩
  let e₀ : ncl4_19 K α β := ⟨vec4 1 0 0 0⟩
  let e₁ : ncl4_19 K α β := ⟨vec4 0 1 0 0⟩
  let e₂ : ncl4_19 K α β := ⟨vec4 0 0 1 0⟩
  let e₃ : ncl4_19 K α β := ⟨vec4 0 0 0 1⟩
  have he₂ : e₂ = ⁅e₀, e₁⁆₁ := by
    ext i; simp only [bracket₁_coord4Param_val]; fin_cases i <;> simp [e₀, e₁, e₂, mkBilin4Param]
  have he₃ : e₃ = ⁅e₁, e₂⁆₁ := by
    ext i; simp only [bracket₁_coord4Param_val]; fin_cases i <;> simp [e₁, e₂, e₃, mkBilin4Param]
  have h12_2 : (⁅e₁, e₂⁆₂ : ncl4_19 K α β) = 0 := by
    ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [e₁, e₂, mkBilin4Param]
  have h01_2 : (⁅e₀, e₁⁆₂ : ncl4_19 K α β) = α • e₂ := by
    ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply]
    fin_cases i <;> simp [e₀, e₁, e₂, mkBilin4Param]
  have hφe₂ : φ e₂ = ⁅φ e₀, φ e₁⁆₁ := by rw [he₂, φ.map_bracket₁]
  have hx02 : (φ e₂).val 0 = 0 := by
    have h := congr_arg (fun z ↦ z.val 0) hφe₂
    simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
  have hx12 : (φ e₂).val 1 = 0 := by
    have h := congr_arg (fun z ↦ z.val 1) hφe₂
    simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
  have hx22 : (φ e₂).val 2 = (φ e₀).val 0 * (φ e₁).val 1 - (φ e₀).val 1 * (φ e₁).val 0 := by
    have h := congr_arg (fun z ↦ z.val 2) hφe₂
    simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
  have hφe₃ : φ e₃ = ⁅φ e₁, φ e₂⁆₁ := by rw [he₃, φ.map_bracket₁]
  have hx33 : (φ e₃).val 3 = (φ e₁).val 1 * (φ e₂).val 2 := by
    have h := congr_arg (fun z ↦ z.val 3) hφe₃
    simp only [bracket₁_coord4Param_val] at h
    simpa [mkBilin4Param, hx02, hx12] using h
  have hx22_ne : (φ e₂).val 2 ≠ 0 := by
    intro h0
    have hφ3_zero : φ e₃ = 0 := by
      ext i; fin_cases i
      · have h := congr_arg (fun z ↦ z.val 0) hφe₃
        simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
      · have h := congr_arg (fun z ↦ z.val 1) hφe₃
        simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param] using h
      · have h := congr_arg (fun z ↦ z.val 2) hφe₃
        simp only [bracket₁_coord4Param_val] at h; simpa [mkBilin4Param, hx02, hx12] using h
      · simp [hx33, h0]
    exact one_ne_zero (congr_arg (fun z ↦ z.val 3)
      (φ.toLinearEquiv.injective (hφ3_zero.trans (map_zero φ).symm)))
  have hφ12_2 : (⁅φ e₁, φ e₂⁆₂ : ncl4_19 K α' β') = 0 := by rw [← φ.map_bracket₂, h12_2, map_zero]
  have hx01 : (φ e₁).val 0 = 0 := by
    have hp : β' * ((φ e₁).val 0 * (φ e₂).val 2) = 0 := by
      have h := congr_arg (fun z ↦ z.val 3) hφ12_2
      simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param, hx02] using h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hβ')).resolve_right hx22_ne
  have hx22_eq : (φ e₂).val 2 = (φ e₀).val 0 * (φ e₁).val 1 := by rw [hx22, hx01]; ring
  have hφ01_2 : (⁅φ e₀, φ e₁⁆₂ : ncl4_19 K α' β') = α • φ e₂ := by
    rw [← φ.map_bracket₂, h01_2, map_smul]
  have hα_eq : α' * ((φ e₀).val 0 * (φ e₁).val 1) = α * (φ e₂).val 2 := by
    have h := congr_arg (fun z ↦ z.val 2) hφ01_2
    simp only [bracket₂_coord4Param_val] at h; simpa [mkBilin4Param, hx01] using h
  rw [← hx22_eq] at hα_eq; exact mul_right_cancel₀ hx22_ne hα_eq.symm

/-- Counterexample over `ℚ` to the cube-root necessity condition in Section 4.4–4.5 of
`arXiv:2406.04036v2`: `ncl4_9 ℚ 1 ≃ ncl4_9 ℚ 2` holds, whereas `2 / 1 = 2` has no cube root in
`ℚ`. -/
theorem ncl4_9_rat_no_cube_root_counterexample :
    Nonempty (CompatibleLieEquiv ℚ (ncl4_9 ℚ 1) (ncl4_9 ℚ 2)) ∧
      ¬ ∃ c : ℚ, c ^ 3 = (2 : ℚ) / 1 := by
  refine ⟨⟨ncl4_9_equiv one_ne_zero two_ne_zero⟩, ?_⟩
  rintro ⟨c, hc⟩; rw [div_one] at hc
  have hden_ne : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hnum_cube : (c.num : ℚ) ^ 3 = 2 * (c.den : ℚ) ^ 3 := by
    have h1 : ((c.num : ℚ) / (c.den : ℚ)) ^ 3 = 2 := by rwa [Rat.num_div_den]
    rwa [div_pow, div_eq_iff (pow_ne_zero 3 hden_ne)] at h1
  have hnum_int : c.num ^ 3 = 2 * (c.den : ℤ) ^ 3 := by exact_mod_cast hnum_cube
  have habs : c.num.natAbs ^ 3 = 2 * c.den ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congr_arg Int.natAbs hnum_int
  rcases Nat.Prime.dvd_of_dvd_pow (n := 3) Nat.prime_two ⟨c.den ^ 3, habs⟩ with ⟨k, hk⟩
  have hk3 : 4 * k ^ 3 = c.den ^ 3 := by
    have : 2 * (4 * k ^ 3) = 2 * c.den ^ 3 := by
      calc 2 * (4 * k ^ 3) = (2 * k) ^ 3 := by ring
        _ = c.num.natAbs ^ 3 := by rw [← hk]
        _ = 2 * c.den ^ 3 := habs
    linarith
  have hdvd_den : 2 ∣ c.den :=
    Nat.Prime.dvd_of_dvd_pow (n := 3) Nat.prime_two ⟨2 * k ^ 3, by linarith⟩
  have h21 : 2 ∣ 1 := c.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  norm_num at h21

/-! ### Section 4.6 Skew-Isomorphism Pairings -/

private theorem isSkewIsomorphic_of_equiv {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ b₁' b₂' : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    [CompatibleLieRing (CoordCompatibleLie K n b₁ b₂)]
    [CompatibleLieRing (CoordCompatibleLie K n b₁' b₂')]
    (e : CoordCompatibleLie K n b₁ b₂ ≃ₗ[K] CoordCompatibleLie K n b₁' b₂')
    (h12 : ∀ x y : CoordCompatibleLie K n b₁ b₂, e ⁅x, y⁆₁ = ⁅e x, e y⁆₂)
    (h21 : ∀ x y : CoordCompatibleLie K n b₁ b₂, e ⁅x, y⁆₂ = ⁅e x, e y⁆₁) :
    IsSkewIsomorphic K (CoordCompatibleLie K n b₁ b₂) (CoordCompatibleLie K n b₁' b₂') :=
  (⟨{ toLinearEquiv := e, map_bracket₁₂' := h12, map_bracket₂₁' := h21 }⟩ :
    Nonempty (CompatibleLieSkewEquiv K _ _))

private theorem idSkewIsomorphic {K : Type u} [CommRing K] {n : ℕ}
    {b₁ b₂ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)}
    [CompatibleLieRing (CoordCompatibleLie K n b₁ b₂)]
    [CompatibleLieRing (CoordCompatibleLie K n b₂ b₁)]
    (h12 : ∀ x y : CoordCompatibleLie K n b₁ b₂,
      (⟨(⁅x, y⁆₁ : CoordCompatibleLie K n b₁ b₂).val⟩ : CoordCompatibleLie K n b₂ b₁) =
        ⁅(⟨x.val⟩ : CoordCompatibleLie K n b₂ b₁), ⟨y.val⟩⁆₂)
    (h21 : ∀ x y : CoordCompatibleLie K n b₁ b₂,
      (⟨(⁅x, y⁆₂ : CoordCompatibleLie K n b₁ b₂).val⟩ : CoordCompatibleLie K n b₂ b₁) =
        ⁅(⟨x.val⟩ : CoordCompatibleLie K n b₂ b₁), ⟨y.val⟩⁆₁) :
    IsSkewIsomorphic K (CoordCompatibleLie K n b₁ b₂) (CoordCompatibleLie K n b₂ b₁) :=
  let e : CoordCompatibleLie K n b₁ b₂ ≃ₗ[K] CoordCompatibleLie K n b₂ b₁ :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ by ext i; simp }
  isSkewIsomorphic_of_equiv e h12 h21

private theorem idSkewIsomorphic_coord3 {K : Type u} [CommRing K] (c₁ c₂ : K) :
    IsSkewIsomorphic K
      (CoordCompatibleLie K 3 (mkBilin3Param K c₁) (mkBilin3Param K c₂))
      (CoordCompatibleLie K 3 (mkBilin3Param K c₂) (mkBilin3Param K c₁)) :=
  idSkewIsomorphic
    (fun _ _ ↦ by ext i; simp only [bracket₁_coord3Param_val, bracket₂_coord3Param_val])
    (fun _ _ ↦ by ext i; simp only [bracket₁_coord3Param_val, bracket₂_coord3Param_val])

private theorem idSkewIsomorphic_coord4 {K : Type u} [CommRing K]
    (c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    IsSkewIsomorphic K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃))
      (CoordCompatibleLie K 4 (mkBilin4Param K c' d'₁ d'₂ d'₃) (mkBilin4Param K c d₁ d₂ d₃)) :=
  idSkewIsomorphic
    (fun _ _ ↦ by ext i; simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val])
    (fun _ _ ↦ by ext i; simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val])

/-- `NCL₁` is self skew-isomorphic. -/
theorem ncl1_isSkewIsomorphic_self (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl1 K) (ncl1 K) :=
  idSkewIsomorphic (fun _ _ ↦ by ext i; simp) (fun _ _ ↦ by ext i; simp)
/-- `NCL₂` is self skew-isomorphic. -/
theorem ncl2_isSkewIsomorphic_self (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl2 K) (ncl2 K) :=
  idSkewIsomorphic (fun _ _ ↦ by ext i; simp) (fun _ _ ↦ by ext i; simp)
/-- `NCL₃,₁` is self skew-isomorphic. -/
theorem ncl3_1_isSkewIsomorphic_self (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl3_1 K) (ncl3_1 K) :=
  idSkewIsomorphic_coord3 0 0
/-- `NCL₄,₁` is self skew-isomorphic. -/
theorem ncl4_1_isSkewIsomorphic_self (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_1 K) (ncl4_1 K) :=
  idSkewIsomorphic_coord4 0 0 0 0 0 0 0 0

/-- `NCL₄,₅` is self skew-isomorphic via swapping `e₀` and `e₁`. -/
theorem ncl4_5_isSkewIsomorphic_self (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_5 K) (ncl4_5 K) :=
  let e : ncl4_5 K ≃ₗ[K] ncl4_5 K :=
    { toFun := fun x ↦ ⟨vec4 (x.val 1) (x.val 0) (x.val 2) (x.val 3)⟩
      invFun := fun x ↦ ⟨vec4 (x.val 1) (x.val 0) (x.val 2) (x.val 3)⟩
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have he : ∀ v : ncl4_5 K, (e v).val = vec4 (v.val 1) (v.val 0) (v.val 2) (v.val 3) :=
    fun _ ↦ rfl
  isSkewIsomorphic_of_equiv e
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param])
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param])

/-- `NCL₄,₂₀` is self skew-isomorphic via swapping `e₂` and `e₃`. -/
theorem ncl4_20_isSkewIsomorphic_self (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_20 K) (ncl4_20 K) :=
  let e : ncl4_20 K ≃ₗ[K] ncl4_20 K :=
    { toFun := fun x ↦ ⟨vec4 (x.val 0) (x.val 1) (x.val 3) (x.val 2)⟩
      invFun := fun x ↦ ⟨vec4 (x.val 0) (x.val 1) (x.val 3) (x.val 2)⟩
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have he : ∀ v : ncl4_20 K, (e v).val = vec4 (v.val 0) (v.val 1) (v.val 3) (v.val 2) :=
    fun _ ↦ rfl
  isSkewIsomorphic_of_equiv e
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param])
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param])

/-- `NCL₃,₂ ~_s NCL₃,₃`. -/
theorem ncl3_2_isSkewIsomorphic_ncl3_3 (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl3_2 K) (ncl3_3 K) :=
  idSkewIsomorphic_coord3 1 0

/-- `NCL₃,₄^α ~_s NCL₃,₄^{α⁻¹}` for `α ≠ 0`. -/
theorem ncl3_4_isSkewIsomorphic_inv {K : Type u} [Field K] {α : K} (hα : α ≠ 0) :
    IsSkewIsomorphic K (ncl3_4 K α) (ncl3_4 K α⁻¹) :=
  let e : ncl3_4 K α ≃ₗ[K] ncl3_4 K α⁻¹ :=
    { toFun := fun x ↦ ⟨vec3 (x.val 0) (α * x.val 1) (x.val 2)⟩
      invFun := fun y ↦ ⟨vec3 (y.val 0) (α⁻¹ * y.val 1) (y.val 2)⟩
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hα]
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hα]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring }
  have he : ∀ v : ncl3_4 K α, (e v).val = vec3 (v.val 0) (α * v.val 1) (v.val 2) :=
    fun _ ↦ rfl
  isSkewIsomorphic_of_equiv e
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord3Param_val, bracket₂_coord3Param_val]
      fin_cases i <;> simp [mkBilin3Param]; field_simp [hα])
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord3Param_val, bracket₂_coord3Param_val]
      fin_cases i <;> simp [mkBilin3Param]; ring)

/-- `NCL₄,₂ ~_s NCL₄,₃`. -/
theorem ncl4_2_isSkewIsomorphic_ncl4_3 (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_2 K) (ncl4_3 K) :=
  idSkewIsomorphic_coord4 1 0 0 0 0 0 0 0

/-- `NCL₄,₄^α ~_s NCL₄,₄^{α⁻¹}` for `α ≠ 0`. -/
theorem ncl4_4_isSkewIsomorphic_inv {K : Type u} [Field K] {α : K} (hα : α ≠ 0) :
    IsSkewIsomorphic K (ncl4_4 K α) (ncl4_4 K α⁻¹) :=
  isSkewIsomorphic_of_equiv
    (diagEquiv4 K 1 α 1 1 one_ne_zero hα one_ne_zero one_ne_zero)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]; field_simp [hα])
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]; ring)

/-- `NCL₄,₆ ~_s NCL₄,₁₁`. -/
theorem ncl4_6_isSkewIsomorphic_ncl4_11 (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_6 K) (ncl4_11 K) :=
  idSkewIsomorphic_coord4 1 1 0 0 0 0 0 0
/-- `NCL₄,₇ ~_s NCL₄,₁₂`. -/
theorem ncl4_7_isSkewIsomorphic_ncl4_12 (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_7 K) (ncl4_12 K) :=
  idSkewIsomorphic_coord4 1 0 0 0 0 1 0 0
/-- `NCL₄,₈^β ~_s NCL₄,₁₃^β`. -/
theorem ncl4_8_isSkewIsomorphic_ncl4_13 (K : Type u) [CommRing K] (β : K) :
    IsSkewIsomorphic K (ncl4_8 K β) (ncl4_13 K β) :=
  idSkewIsomorphic_coord4 1 1 0 0 0 β 0 0
/-- `NCL₄,₉^β ~_s NCL₄,₁₄^β`. -/
theorem ncl4_9_isSkewIsomorphic_ncl4_14 (K : Type u) [CommRing K] (β : K) :
    IsSkewIsomorphic K (ncl4_9 K β) (ncl4_14 K β) :=
  idSkewIsomorphic_coord4 1 1 0 0 0 0 β 0
/-- `NCL₄,₁₀ ~_s NCL₄,₁₅`. -/
theorem ncl4_10_isSkewIsomorphic_ncl4_15 (K : Type u) [CommRing K] :
    IsSkewIsomorphic K (ncl4_10 K) (ncl4_15 K) :=
  idSkewIsomorphic_coord4 1 1 0 0 0 0 0 1

/-- `NCL₄,₁₆^α ~_s NCL₄,₁₇^{α⁻¹}` for `α ≠ 0`. -/
theorem ncl4_16_isSkewIsomorphic_ncl4_17_inv {K : Type u} [Field K] {α : K} (hα : α ≠ 0) :
    IsSkewIsomorphic K (ncl4_16 K α) (ncl4_17 K α⁻¹) :=
  isSkewIsomorphic_of_equiv
    (diagEquiv4 K α 1 1 1 hα one_ne_zero one_ne_zero one_ne_zero)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]; field_simp [hα])
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]; ring)

/-- `NCL₄,₁₈^{α,β} ~_s NCL₄,₁₈^{α⁻¹,β⁻¹}` for `α, β ≠ 0`. -/
theorem ncl4_18_isSkewIsomorphic_inv {K : Type u} [Field K] {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSkewIsomorphic K (ncl4_18 K α β) (ncl4_18 K α⁻¹ β⁻¹) :=
  isSkewIsomorphic_of_equiv
    (diagEquiv4 K α β β β hα hβ hβ hβ)
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]
      · field_simp [hα]
      · field_simp [hβ])
    (fun x y ↦ by
      ext i
      simp only [diagEquiv4_apply, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param] <;> ring)

/-- `NCL₄,₁₉^{α,β} ~_s NCL₄,₁₉^{α⁻¹,β/α}` for `α, β ≠ 0`. -/
theorem ncl4_19_isSkewIsomorphic_inv_div {K : Type u} [Field K] {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSkewIsomorphic K (ncl4_19 K α β) (ncl4_19 K α⁻¹ (β / α)) :=
  have hb2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hb3 : β ^ 3 ≠ 0 := pow_ne_zero 3 hβ
  let e : ncl4_19 K α β ≃ₗ[K] ncl4_19 K α⁻¹ (β / α) :=
    { toFun := fun x ↦
        ⟨vec4 (α * x.val 1) (β ^ 2 * x.val 0) (-(β ^ 2 * x.val 2)) (-(β ^ 3 * x.val 3))⟩
      invFun := fun y ↦
        ⟨vec4 ((β ^ 2)⁻¹ * y.val 1) (α⁻¹ * y.val 0)
          (-((β ^ 2)⁻¹ * y.val 2)) (-((β ^ 3)⁻¹ * y.val 3))⟩
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hα, inv_mul_cancel_left₀ hb2,
          inv_mul_cancel_left₀ hb3]
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hα, mul_inv_cancel_left₀ hb2,
          mul_inv_cancel_left₀ hb3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have he : ∀ v : ncl4_19 K α β, (e v).val =
      vec4 (α * v.val 1) (β ^ 2 * v.val 0) (-(β ^ 2 * v.val 2)) (-(β ^ 3 * v.val 3)) :=
    fun _ ↦ rfl
  isSkewIsomorphic_of_equiv e
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]
      · field_simp [hα]; ring
      · field_simp [hα]; ring)
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param] <;> ring)

/-- `NCL₄,₁₉^{α,β} ~_s NCL₄,₁₉^{α⁻¹,1}` for `α, β ≠ 0` (matching the normalized single-parameter
notation in Section 4.6 of `arXiv:2406.04036v2`). -/
theorem ncl4_19_isSkewIsomorphic_inv_one {K : Type u} [Field K] {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSkewIsomorphic K (ncl4_19 K α β) (ncl4_19 K α⁻¹ 1) := by
  obtain ⟨f⟩ := ncl4_19_isSkewIsomorphic_inv_div hα hβ
  let g := ncl4_19_equiv_of_eq (div_ne_zero hβ hα) one_ne_zero (rfl : α⁻¹ = α⁻¹)
  exact ⟨{
    toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
    map_bracket₁₂' := fun x y ↦ by
      change g (f ⁅x, y⁆₁) = ⁅g (f x), g (f y)⁆₂; rw [f.map_bracket₁₂, g.map_bracket₂]
    map_bracket₂₁' := fun x y ↦ by
      change g (f ⁅x, y⁆₂) = ⁅g (f x), g (f y)⁆₁; rw [f.map_bracket₂₁, g.map_bracket₁] }⟩

/-- `NCL₄,₂₁^α ~_s NCL₄,₂₁^{α⁻¹}` for `α ≠ 0`. -/
theorem ncl4_21_isSkewIsomorphic_inv {K : Type u} [Field K] {α : K} (hα : α ≠ 0) :
    IsSkewIsomorphic K (ncl4_21 K α) (ncl4_21 K α⁻¹) :=
  have ha2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have ha3 : α ^ 3 ≠ 0 := pow_ne_zero 3 hα
  have ha4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα
  let e : ncl4_21 K α ≃ₗ[K] ncl4_21 K α⁻¹ :=
    { toFun := fun x ↦
        ⟨vec4 (x.val 0) (-(α ^ 3 * x.val 1)) (-(α ^ 2 * x.val 2))
          (-(α ^ 3 * x.val 2) + α ^ 4 * x.val 3)⟩
      invFun := fun y ↦
        ⟨vec4 (y.val 0) (-((α ^ 3)⁻¹ * y.val 1)) (-((α ^ 2)⁻¹ * y.val 2))
          (-((α ^ 3)⁻¹ * y.val 2) + (α ^ 4)⁻¹ * y.val 3)⟩
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp
        · simp [inv_mul_cancel_left₀ ha3]
        · simp [inv_mul_cancel_left₀ ha2]
        · simp; field_simp [hα]; ring
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp
        · simp [mul_inv_cancel_left₀ ha3]
        · simp [mul_inv_cancel_left₀ ha2]
        · simp; field_simp [hα]; ring
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have he : ∀ v : ncl4_21 K α, (e v).val =
      vec4 (v.val 0) (-(α ^ 3 * v.val 1)) (-(α ^ 2 * v.val 2))
        (-(α ^ 3 * v.val 2) + α ^ 4 * v.val 3) :=
    fun _ ↦ rfl
  isSkewIsomorphic_of_equiv e
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param]
      · field_simp [hα]; ring
      · field_simp [hα]; ring)
    (fun x y ↦ by
      ext i
      simp only [he, bracket₁_coord4Param_val, bracket₂_coord4Param_val]
      fin_cases i <;> simp [mkBilin4Param] <;> ring)

end Papers.arxiv_2406_04036
