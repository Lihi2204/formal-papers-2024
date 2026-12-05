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

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Examples and Non-Examples of Compatible Lie Algebras

This file formalizes the illustrative examples and counterexamples of compatible Lie algebras
over standard Lean axioms:

* **Scalar-multiple compatible Lie algebra**: for any Lie algebra `g` over `R` and `c : R`,
  the pair `([·, ·], c • [·, ·])` forms a compatible Lie algebra whose first Lie algebra is
  isomorphic to `g`.
* **Heisenberg–`sl₂` compatible pair**: a 3-dimensional compatible Lie algebra over a field `K`
  whose first Lie algebra is the 3-dimensional Heisenberg Lie algebra (nilpotent of class 2) and
  whose second Lie algebra satisfies the `sl₂(K)` bracket relations.
* **Incompatible Lie brackets**: two explicit `K`-bilinear Lie brackets on `K³` (corresponding
  to `g₂ ⊕ K z` and `sl₂(K)`) that individually satisfy alternativity and the Jacobi identity
  but fail the mixed Jacobi identity whenever `(2 : K) ≠ 0`.
* **Non-isomorphic Heisenberg pairs & nilpotency**: two 3-dimensional compatible Lie algebras
  `h₁` and `h₂` over `K` whose four component Lie algebras are pairwise isomorphic to the
  3-dimensional Heisenberg Lie algebra (and hence all nilpotent), yet `dim Z(h₁) = 1` while
  `Z(h₂) = 0`, showing `h₁ ≇ h₂` as compatible Lie algebras and `h₂` is not nilpotent as a
  compatible Lie algebra.
-/

public section

universe u v

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

/-! ### 3-Dimensional Coordinate Bracket Builders -/

/-- Construct a vector in `Fin 3 → K` from three coordinates. -/
@[expose]
def exVec3 {K : Type u} (a b c : K) : Fin 3 → K
  | 0 => a
  | 1 => b
  | 2 => c

@[simp]
theorem exVec3_zero {K : Type u} (a b c : K) : exVec3 a b c 0 = a := rfl

@[simp]
theorem exVec3_one {K : Type u} (a b c : K) : exVec3 a b c 1 = b := rfl

@[simp]
theorem exVec3_two {K : Type u} (a b c : K) : exVec3 a b c 2 = c := rfl

/-- Package a `K`-bilinear operation on `Fin 3 → K` as a `K`-bilinear map. -/
@[expose]
def mkBilin3 (K : Type u) [CommRing K]
    (f : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K))
    (hadd₁ : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v)
    (hsmul₁ : ∀ (r : K) u v, f (r • u) v = r • f u v)
    (hadd₂ : ∀ u v₁ v₂, f u (v₁ + v₂) = f u v₁ + f u v₂)
    (hsmul₂ : ∀ (r : K) u v, f u (r • v) = r • f u v) :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun u :=
    { toFun := fun v ↦ f u v
      map_add' := fun v₁ v₂ ↦ hadd₂ u v₁ v₂
      map_smul' := fun r v ↦ hsmul₂ r u v }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ hadd₁ u₁ u₂ v
  map_smul' r u := LinearMap.ext fun v ↦ hsmul₁ r u v

@[simp]
theorem mkBilin3_apply {K : Type u} [CommRing K]
    (f : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K))
    (hadd₁ : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v)
    (hsmul₁ : ∀ (r : K) u v, f (r • u) v = r • f u v)
    (hadd₂ : ∀ u v₁ v₂, f u (v₁ + v₂) = f u v₁ + f u v₂)
    (hsmul₂ : ∀ (r : K) u v, f u (r • v) = r • f u v)
    (u v : Fin 3 → K) :
    mkBilin3 K f hadd₁ hsmul₁ hadd₂ hsmul₂ u v = f u v :=
  rfl

/-- Coordinate formula for the 3-dimensional Heisenberg Lie bracket `[x, y] = z`. -/
@[expose]
def heisenbergFn {K : Type u} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  exVec3 0 0 (u 0 * v 1 - u 1 * v 0)

/-- Coordinate formula for the `sl₂(K)` Lie bracket `{x, y} = z, {x, z} = 2x, {y, z} = -2y`. -/
@[expose]
def sl2Fn {K : Type u} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  exVec3 (2 * (u 0 * v 2 - u 2 * v 0)) (-2 * (u 1 * v 2 - u 2 * v 1)) (u 0 * v 1 - u 1 * v 0)

/-- Coordinate formula for `[x, y] = x` with `z` central (`g₂ ⊕ K z`). -/
@[expose]
def nonEx1Fn {K : Type u} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  exVec3 (u 0 * v 1 - u 1 * v 0) 0 0

/-- Coordinate formula for the rotated 3-dimensional Heisenberg bracket `{x, z} = y`. -/
@[expose]
def heisenbergAltFn {K : Type u} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  exVec3 0 (u 0 * v 2 - u 2 * v 0) 0

/-- Bilinear 3-dimensional Heisenberg Lie bracket `[x, y] = z`. -/
@[expose]
def heisenbergBilin (K : Type u) [CommRing K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkBilin3 K heisenbergFn
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergFn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergFn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergFn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergFn]; ring)

/-- Bilinear `sl₂(K)` Lie bracket `{x, y} = z, {x, z} = 2x, {y, z} = -2y`. -/
@[expose]
def sl2Bilin (K : Type u) [CommRing K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkBilin3 K sl2Fn
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [sl2Fn] <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [sl2Fn] <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [sl2Fn] <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [sl2Fn] <;> ring)

/-- Bilinear rotated 3-dimensional Heisenberg Lie bracket `{x, z} = y`. -/
@[expose]
def heisenbergAltBilin (K : Type u) [CommRing K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkBilin3 K heisenbergAltFn
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergAltFn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergAltFn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergAltFn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [heisenbergAltFn]; ring)

@[simp]
theorem heisenbergBilin_apply {K : Type u} [CommRing K] (u v : Fin 3 → K) :
    heisenbergBilin K u v = heisenbergFn u v := rfl

@[simp]
theorem sl2Bilin_apply {K : Type u} [CommRing K] (u v : Fin 3 → K) :
    sl2Bilin K u v = sl2Fn u v := rfl

@[simp]
theorem heisenbergAltBilin_apply {K : Type u} [CommRing K] (u v : Fin 3 → K) :
    heisenbergAltBilin K u v = heisenbergAltFn u v := rfl

lemma heisenbergFn_self {K : Type u} [CommRing K] (v : Fin 3 → K) :
    heisenbergFn v v = 0 := by
  ext i; fin_cases i <;> simp [heisenbergFn]; ring

lemma heisenbergFn_leibniz {K : Type u} [CommRing K] (u v w : Fin 3 → K) :
    heisenbergFn u (heisenbergFn v w) =
      heisenbergFn (heisenbergFn u v) w + heisenbergFn v (heisenbergFn u w) := by
  ext i; fin_cases i <;> simp [heisenbergFn]

lemma sl2Fn_self {K : Type u} [CommRing K] (v : Fin 3 → K) :
    sl2Fn v v = 0 := by
  ext i; fin_cases i <;> simp [sl2Fn] <;> ring

lemma sl2Fn_leibniz {K : Type u} [CommRing K] (u v w : Fin 3 → K) :
    sl2Fn u (sl2Fn v w) = sl2Fn (sl2Fn u v) w + sl2Fn v (sl2Fn u w) := by
  ext i; fin_cases i <;> simp [sl2Fn] <;> ring

lemma heisenbergAltFn_self {K : Type u} [CommRing K] (v : Fin 3 → K) :
    heisenbergAltFn v v = 0 := by
  ext i; fin_cases i <;> simp [heisenbergAltFn]; ring

lemma heisenbergAltFn_leibniz {K : Type u} [CommRing K] (u v w : Fin 3 → K) :
    heisenbergAltFn u (heisenbergAltFn v w) =
      heisenbergAltFn (heisenbergAltFn u v) w + heisenbergAltFn v (heisenbergAltFn u w) := by
  ext i; fin_cases i <;> simp [heisenbergAltFn]

private lemma lieRing_isNilpotent_of_equiv {K : Type u} {L₁ L₂ : Type*}
    [CommRing K] [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) [h : LieRing.IsNilpotent L₁] : LieRing.IsNilpotent L₂ :=
  (Equiv.lieModule_isNilpotent_iff (R := K) (L := L₁) (M := L₁) (L₂ := L₂) (M₂ := L₂)
    e e.toLinearEquiv (fun x m ↦ (e.map_lie x m).symm)).mp h

/-! ### Example 2.11: Scalar-Multiple Compatible Lie Algebra -/

/-- Wrapper equipping a Lie algebra `g` over `R` with the compatible pair `([·, ·], c • [·, ·])`. -/
@[ext]
structure ScalarMultipleLie (R : Type u) (g : Type v) (c : R) where
  /-- The underlying element of the Lie algebra. -/
  val : g

namespace ScalarMultipleLie

variable {R : Type u} {g : Type v} {c : R}

instance [AddCommGroup g] : AddCommGroup (ScalarMultipleLie R g c) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance [CommRing R] [AddCommGroup g] [Module R g] : Module R (ScalarMultipleLie R g c) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

@[simp]
theorem add_val [AddCommGroup g] (x y : ScalarMultipleLie R g c) :
    (x + y).val = x.val + y.val := rfl

@[simp]
theorem zero_val [AddCommGroup g] : (0 : ScalarMultipleLie R g c).val = 0 := rfl

@[simp]
theorem smul_val [CommRing R] [AddCommGroup g] [Module R g]
    (r : R) (x : ScalarMultipleLie R g c) : (r • x).val = r • x.val := rfl

instance [CommRing R] [LieRing g] [LieAlgebra R g] :
    CompatibleLieRing (ScalarMultipleLie R g c) where
  bracket₁ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅x.val, y.val⁆⟩
          map_add' := fun y z ↦ by ext; exact lie_add x.val y.val z.val
          map_zero' := by ext; exact lie_zero x.val }
      map_add' := fun x y ↦ by ext z; exact add_lie x.val y.val z.val
      map_zero' := by ext z; exact zero_lie z.val }
  bracket₂ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨c • ⁅x.val, y.val⁆⟩
          map_add' := fun y z ↦ by ext; dsimp; rw [lie_add, smul_add]
          map_zero' := by ext; dsimp; rw [lie_zero, smul_zero] }
      map_add' := fun x y ↦ by ext z; dsimp; rw [add_lie, smul_add]
      map_zero' := by ext z; dsimp; rw [zero_lie, smul_zero] }
  bracket₁_self x := by ext; exact lie_self x.val
  leibniz₁ x y z := by ext; exact leibniz_lie x.val y.val z.val
  bracket₂_self x := by ext; dsimp; rw [lie_self, smul_zero]
  leibniz₂ x y z := by
    ext
    change c • ⁅x.val, c • ⁅y.val, z.val⁆⁆ =
      c • ⁅c • ⁅x.val, y.val⁆, z.val⁆ + c • ⁅y.val, c • ⁅x.val, z.val⁆⁆
    calc
      c • ⁅x.val, c • ⁅y.val, z.val⁆⁆
        = c • (c • ⁅x.val, ⁅y.val, z.val⁆⁆) := by rw [lie_smul]
      _ = c • (c • (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅y.val, ⁅x.val, z.val⁆⁆)) := by
          rw [leibniz_lie]
      _ = c • (c • ⁅⁅x.val, y.val⁆, z.val⁆ + c • ⁅y.val, ⁅x.val, z.val⁆⁆) := by
          rw [smul_add]
      _ = c • ⁅c • ⁅x.val, y.val⁆, z.val⁆ + c • ⁅y.val, c • ⁅x.val, z.val⁆⁆ := by
          rw [smul_add, smul_lie, lie_smul]
  mixed_jacobi x y z := by
    ext
    change c • ⁅⁅x.val, y.val⁆, z.val⁆ + c • ⁅⁅y.val, z.val⁆, x.val⁆ +
      c • ⁅⁅z.val, x.val⁆, y.val⁆ + ⁅c • ⁅x.val, y.val⁆, z.val⁆ +
      ⁅c • ⁅y.val, z.val⁆, x.val⁆ + ⁅c • ⁅z.val, x.val⁆, y.val⁆ = 0
    simp only [smul_lie, ← smul_add]
    have hj : (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆) +
        ⁅⁅z.val, x.val⁆, y.val⁆ = 0 := by
      have h1 := leibniz_lie x.val y.val z.val
      have h2 : ⁅x.val, ⁅y.val, z.val⁆⁆ = -⁅⁅y.val, z.val⁆, x.val⁆ := (lie_skew _ _).symm
      have h3 : ⁅y.val, ⁅x.val, z.val⁆⁆ = ⁅⁅z.val, x.val⁆, y.val⁆ := by
        rw [← lie_skew x.val z.val, lie_neg, ← lie_skew y.val ⁅z.val, x.val⁆, neg_neg]
      rw [h2, h3] at h1
      calc
        (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆) + ⁅⁅z.val, x.val⁆, y.val⁆
          = (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅z.val, x.val⁆, y.val⁆) + ⁅⁅y.val, z.val⁆, x.val⁆ := by
            abel
        _ = -⁅⁅y.val, z.val⁆, x.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆ := by rw [← h1]
        _ = 0 := neg_add_cancel _
    have hsum : ⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆ +
        ⁅⁅z.val, x.val⁆, y.val⁆ + ⁅⁅x.val, y.val⁆, z.val⁆ +
        ⁅⁅y.val, z.val⁆, x.val⁆ + ⁅⁅z.val, x.val⁆, y.val⁆ = 0 := by
      calc
        _ = (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆ + ⁅⁅z.val, x.val⁆, y.val⁆) +
            (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆ + ⁅⁅z.val, x.val⁆, y.val⁆) := by
          abel
        _ = 0 + 0 := by rw [hj]
        _ = 0 := add_zero 0
    rw [hsum, smul_zero]

instance [CommRing R] [LieRing g] [LieAlgebra R g] :
    CompatibleLieAlgebra R (ScalarMultipleLie R g c) where
  lie₁_smul r x y := by ext; exact lie_smul r x.val y.val
  lie₂_smul r x y := by
    ext
    change c • ⁅x.val, r • y.val⁆ = r • (c • ⁅x.val, y.val⁆)
    rw [lie_smul, smul_comm]

@[simp]
theorem bracket₁_val [CommRing R] [LieRing g] [LieAlgebra R g]
    (x y : ScalarMultipleLie R g c) : (⁅x, y⁆₁).val = ⁅x.val, y.val⁆ := rfl

@[simp]
theorem bracket₂_val [CommRing R] [LieRing g] [LieAlgebra R g]
    (x y : ScalarMultipleLie R g c) : (⁅x, y⁆₂).val = c • ⁅x.val, y.val⁆ := rfl

end ScalarMultipleLie

/-- The canonical Lie algebra isomorphism `FirstLie (ScalarMultipleLie R g c) ≃ₗ⁅R⁆ g`. -/
def scalarMultipleFirstLieEquiv (R : Type u) (g : Type v) (c : R)
    [CommRing R] [LieRing g] [LieAlgebra R g] :
    FirstLie (ScalarMultipleLie R g c) ≃ₗ⁅R⁆ g where
  toFun x := x.val.val
  invFun x := ⟨⟨x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-! ### Example 2.12: Heisenberg and `sl₂` Compatible Pair -/

/-- A 3-dimensional vector space over `K` equipped with the 3-dimensional Heisenberg bracket as
first bracket and the `sl₂(K)` bracket as second bracket. -/
@[ext]
structure HeisenbergSl2Example (K : Type u) where
  /-- Coordinates in the standard basis `(x, y, z)`. -/
  val : Fin 3 → K

namespace HeisenbergSl2Example

variable {K : Type u}

instance [Field K] : AddCommGroup (HeisenbergSl2Example K) where
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := HeisenbergSl2Example.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := HeisenbergSl2Example.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _

instance [Field K] : Module K (HeisenbergSl2Example K) where
  smul r u := ⟨r • u.val⟩
  one_smul u := by ext i; exact one_smul K _
  mul_smul r s u := by ext i; exact mul_smul r s _
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r _ _
  add_smul r s u := by ext i; exact add_smul r s _
  zero_smul u := by ext i; exact zero_smul K _

@[simp]
theorem zero_val [Field K] : (0 : HeisenbergSl2Example K).val = 0 := rfl

@[simp]
theorem neg_val [Field K] (u : HeisenbergSl2Example K) : (-u).val = -u.val := rfl

@[simp]
theorem smul_val [Field K] (r : K) (u : HeisenbergSl2Example K) : (r • u).val = r • u.val := rfl

instance [Field K] : CompatibleLieRing (HeisenbergSl2Example K) where
  bracket₁ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨heisenbergBilin K u.val v.val⟩
          map_add' := fun v w ↦
            HeisenbergSl2Example.ext (map_add (heisenbergBilin K u.val) v.val w.val)
          map_zero' := HeisenbergSl2Example.ext (map_zero (heisenbergBilin K u.val)) }
      map_add' := fun u v ↦ by
        ext w i
        exact congr_fun (LinearMap.congr_fun (map_add (heisenbergBilin K) u.val v.val) w.val) i
      map_zero' := by
        ext w i
        change heisenbergFn (0 : Fin 3 → K) w.val i = 0
        fin_cases i <;> simp [heisenbergFn] }
  bracket₂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨sl2Bilin K u.val v.val⟩
          map_add' := fun v w ↦
            HeisenbergSl2Example.ext (map_add (sl2Bilin K u.val) v.val w.val)
          map_zero' := HeisenbergSl2Example.ext (map_zero (sl2Bilin K u.val)) }
      map_add' := fun u v ↦ by
        ext w i
        exact congr_fun (LinearMap.congr_fun (map_add (sl2Bilin K) u.val v.val) w.val) i
      map_zero' := by
        ext w i
        change sl2Fn (0 : Fin 3 → K) w.val i = 0
        fin_cases i <;> simp [sl2Fn] }
  bracket₁_self u := HeisenbergSl2Example.ext (heisenbergFn_self u.val)
  leibniz₁ u v w := HeisenbergSl2Example.ext (heisenbergFn_leibniz u.val v.val w.val)
  bracket₂_self u := HeisenbergSl2Example.ext (sl2Fn_self u.val)
  leibniz₂ u v w := HeisenbergSl2Example.ext (sl2Fn_leibniz u.val v.val w.val)
  mixed_jacobi u v w := by
    ext i
    change (sl2Fn (heisenbergFn u.val v.val) w.val + sl2Fn (heisenbergFn v.val w.val) u.val +
      sl2Fn (heisenbergFn w.val u.val) v.val + heisenbergFn (sl2Fn u.val v.val) w.val +
      heisenbergFn (sl2Fn v.val w.val) u.val + heisenbergFn (sl2Fn w.val u.val) v.val) i = 0
    fin_cases i <;> simp [heisenbergFn, sl2Fn] <;> ring

instance [Field K] : CompatibleLieAlgebra K (HeisenbergSl2Example K) where
  lie₁_smul r u v := HeisenbergSl2Example.ext (map_smul (heisenbergBilin K u.val) r v.val)
  lie₂_smul r u v := HeisenbergSl2Example.ext (map_smul (sl2Bilin K u.val) r v.val)

@[simp]
theorem bracket₁_val [Field K] (u v : HeisenbergSl2Example K) :
    (⁅u, v⁆₁).val = heisenbergFn u.val v.val := rfl

@[simp]
theorem bracket₂_val [Field K] (u v : HeisenbergSl2Example K) :
    (⁅u, v⁆₂).val = sl2Fn u.val v.val := rfl

/-- First basis vector `x` of `HeisenbergSl2Example K`. -/
def x [Field K] : HeisenbergSl2Example K := ⟨exVec3 1 0 0⟩

/-- Second basis vector `y` of `HeisenbergSl2Example K`. -/
def y [Field K] : HeisenbergSl2Example K := ⟨exVec3 0 1 0⟩

/-- Third basis vector `z` of `HeisenbergSl2Example K`. -/
def z [Field K] : HeisenbergSl2Example K := ⟨exVec3 0 0 1⟩

theorem bracket₁_xy [Field K] : (⁅(x : HeisenbergSl2Example K), y⁆₁) = z := by
  ext i; fin_cases i <;> simp [x, y, z, heisenbergFn]

theorem bracket₁_xz [Field K] : (⁅(x : HeisenbergSl2Example K), z⁆₁) = 0 := by
  ext i; fin_cases i <;> simp [x, z, heisenbergFn]

theorem bracket₁_yz [Field K] : (⁅(y : HeisenbergSl2Example K), z⁆₁) = 0 := by
  ext i; fin_cases i <;> simp [y, z, heisenbergFn]

theorem bracket₂_xy [Field K] : (⁅(x : HeisenbergSl2Example K), y⁆₂) = z := by
  ext i; fin_cases i <;> simp [x, y, z, sl2Fn]

theorem bracket₂_xz [Field K] : (⁅(x : HeisenbergSl2Example K), z⁆₂) = (2 : K) • x := by
  ext i; fin_cases i <;> simp [x, z, sl2Fn]

theorem bracket₂_yz [Field K] : (⁅(y : HeisenbergSl2Example K), z⁆₂) = -((2 : K) • y) := by
  ext i; fin_cases i <;> simp [y, z, sl2Fn]

end HeisenbergSl2Example

private def heisenbergSl2FirstCenterIdeal (K : Type u) [Field K] :
    LieIdeal K (FirstLie (HeisenbergSl2Example K)) where
  carrier := {w | w.val.val 0 = 0 ∧ w.val.val 1 = 0}
  add_mem' {u v} hu hv :=
    ⟨by change u.val.val 0 + v.val.val 0 = 0; rw [hu.1, hv.1, add_zero],
     by change u.val.val 1 + v.val.val 1 = 0; rw [hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {u} hu :=
    ⟨by change r * u.val.val 0 = 0; rw [hu.1, mul_zero],
     by change r * u.val.val 1 = 0; rw [hu.2, mul_zero]⟩
  lie_mem _ := ⟨rfl, rfl⟩

private lemma heisenbergSl2_firstLie_lcs_two (K : Type u) [Field K] :
    LieModule.lowerCentralSeries K (FirstLie (HeisenbergSl2Example K))
      (FirstLie (HeisenbergSl2Example K)) 2 = ⊥ := by
  have h1 : LieModule.lowerCentralSeries K (FirstLie (HeisenbergSl2Example K))
      (FirstLie (HeisenbergSl2Example K)) 1 ≤ heisenbergSl2FirstCenterIdeal K := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro _ _ _ _
    exact ⟨rfl, rfl⟩
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro a _ w hw
  obtain ⟨h0, h1w⟩ := h1 hw
  rw [LieSubmodule.mem_bot]
  ext i
  fin_cases i
  · rfl
  · rfl
  · change a.val.val 0 * w.val.val 1 - a.val.val 1 * w.val.val 0 = 0
    rw [h0, h1w]
    ring

/-- The first Lie algebra of `HeisenbergSl2Example K` is nilpotent (3D Heisenberg algebra). -/
theorem heisenbergSl2_firstLie_isNilpotent (K : Type u) [Field K] :
    LieRing.IsNilpotent (FirstLie (HeisenbergSl2Example K)) :=
  LieModule.IsNilpotent.mk (R := K) (L := FirstLie (HeisenbergSl2Example K))
    (M := FirstLie (HeisenbergSl2Example K)) (k := 2) (heisenbergSl2_firstLie_lcs_two K)

/-- The first Lie algebra of `HeisenbergSl2Example K` has nilpotency class 2. -/
theorem heisenbergSl2_firstLie_nilpotencyLength (K : Type u) [Field K] :
    LieModule.nilpotencyLength (FirstLie (HeisenbergSl2Example K))
      (FirstLie (HeisenbergSl2Example K)) = 2 := by
  have : LieRing.IsNilpotent (FirstLie (HeisenbergSl2Example K)) :=
    heisenbergSl2_firstLie_isNilpotent K
  rw [LieModule.nilpotencyLength_eq_succ_iff (R := K)]
  refine ⟨heisenbergSl2_firstLie_lcs_two K, ?_⟩
  intro hbot
  let x₁ : FirstLie (HeisenbergSl2Example K) := ⟨HeisenbergSl2Example.x⟩
  let y₁ : FirstLie (HeisenbergSl2Example K) := ⟨HeisenbergSl2Example.y⟩
  have hmem : ⁅x₁, y₁⁆ ∈ LieModule.lowerCentralSeries K (FirstLie (HeisenbergSl2Example K))
      (FirstLie (HeisenbergSl2Example K)) 1 := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial trivial
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have h2 : (⁅x₁, y₁⁆).val.val 2 = 0 :=
    congr_fun (congr_arg HeisenbergSl2Example.val (congr_arg FirstLie.val hmem)) 2
  change (1 : K) * 1 - 0 * 0 = 0 at h2
  norm_num at h2

/-- The second Lie algebra of `HeisenbergSl2Example K` satisfies the `sl₂(K)` bracket
relations `{x, y} = z`, `{z, x} = -2x`, and `{z, y} = 2y`. -/
theorem heisenbergSl2_secondLie_relations (K : Type u) [Field K] :
    let x₂ : SecondLie (HeisenbergSl2Example K) := ⟨HeisenbergSl2Example.x⟩
    let y₂ : SecondLie (HeisenbergSl2Example K) := ⟨HeisenbergSl2Example.y⟩
    let z₂ : SecondLie (HeisenbergSl2Example K) := ⟨HeisenbergSl2Example.z⟩
    ⁅x₂, y₂⁆ = z₂ ∧ ⁅z₂, x₂⁆ = -((2 : K) • x₂) ∧ ⁅z₂, y₂⁆ = (2 : K) • y₂ := by
  refine ⟨SecondLie.ext (HeisenbergSl2Example.bracket₂_xy (K := K)), ?_, ?_⟩
  · rw [← lie_skew, neg_inj]
    exact SecondLie.ext (HeisenbergSl2Example.bracket₂_xz (K := K))
  · rw [← lie_skew, neg_eq_iff_eq_neg]
    exact SecondLie.ext (HeisenbergSl2Example.bracket₂_yz (K := K))

/-! ### Example 2.13: Two Lie Brackets That Fail Compatibility -/

/-- First Lie bracket of Example 2.13 on `K³`: `[x, y] = x`, `z` central (`g₂ ⊕ K z`). -/
@[expose]
def nonExampleBracket₁ (K : Type u) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  mkBilin3 K nonEx1Fn
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [nonEx1Fn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [nonEx1Fn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [nonEx1Fn]; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [nonEx1Fn]; ring)

/-- Second Lie bracket of Example 2.13 on `K³`: `sl₂(K)` bracket `{x, y} = z`, `{x, z} = 2x`,
`{y, z} = -2y`. -/
@[expose]
def nonExampleBracket₂ (K : Type u) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  sl2Bilin K

@[simp]
theorem nonExampleBracket₁_apply (K : Type u) [Field K] (u v : Fin 3 → K) :
    nonExampleBracket₁ K u v = nonEx1Fn u v := rfl

@[simp]
theorem nonExampleBracket₂_apply (K : Type u) [Field K] (u v : Fin 3 → K) :
    nonExampleBracket₂ K u v = sl2Fn u v := rfl

theorem nonExampleBracket₁_self (K : Type u) [Field K] (v : Fin 3 → K) :
    nonExampleBracket₁ K v v = 0 := by
  ext i; fin_cases i <;> simp [nonEx1Fn]; ring

theorem nonExampleBracket₁_leibniz (K : Type u) [Field K] (u v w : Fin 3 → K) :
    nonExampleBracket₁ K u (nonExampleBracket₁ K v w) =
      nonExampleBracket₁ K (nonExampleBracket₁ K u v) w +
        nonExampleBracket₁ K v (nonExampleBracket₁ K u w) := by
  ext i; fin_cases i <;> simp [nonEx1Fn]; ring

theorem nonExampleBracket₂_self (K : Type u) [Field K] (v : Fin 3 → K) :
    nonExampleBracket₂ K v v = 0 :=
  sl2Fn_self v

theorem nonExampleBracket₂_leibniz (K : Type u) [Field K] (u v w : Fin 3 → K) :
    nonExampleBracket₂ K u (nonExampleBracket₂ K v w) =
      nonExampleBracket₂ K (nonExampleBracket₂ K u v) w +
        nonExampleBracket₂ K v (nonExampleBracket₂ K u w) :=
  sl2Fn_leibniz u v w

/-- Evaluation of the mixed Jacobi expression for `nonExampleBracket₁` and `nonExampleBracket₂`
on the standard basis `(e₀, e₁, e₂)` yields `2 • e₀`. -/
theorem nonExample_mixedJacobi_eval (K : Type u) [Field K] :
    let e₀ : Fin 3 → K := exVec3 1 0 0
    let e₁ : Fin 3 → K := exVec3 0 1 0
    let e₂ : Fin 3 → K := exVec3 0 0 1
    nonExampleBracket₂ K (nonExampleBracket₁ K e₀ e₁) e₂ +
      nonExampleBracket₂ K (nonExampleBracket₁ K e₁ e₂) e₀ +
      nonExampleBracket₂ K (nonExampleBracket₁ K e₂ e₀) e₁ +
      nonExampleBracket₁ K (nonExampleBracket₂ K e₀ e₁) e₂ +
      nonExampleBracket₁ K (nonExampleBracket₂ K e₁ e₂) e₀ +
      nonExampleBracket₁ K (nonExampleBracket₂ K e₂ e₀) e₁ = (2 : K) • e₀ := by
  ext i
  fin_cases i <;> simp [nonEx1Fn, sl2Fn]

/-- When `(2 : K) ≠ 0`, `nonExampleBracket₁ K` and `nonExampleBracket₂ K` fail the mixed Jacobi
identity and therefore do not form a compatible Lie algebra. -/
theorem nonExample_not_mixedJacobi (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ CompatibleLieAlgebra.MixedJacobi (nonExampleBracket₁ K) (nonExampleBracket₂ K) := by
  intro hmix
  let e₀ : Fin 3 → K := exVec3 1 0 0
  let e₁ : Fin 3 → K := exVec3 0 1 0
  let e₂ : Fin 3 → K := exVec3 0 0 1
  have hjac := CompatibleLieAlgebra.linearComb_leibniz_of_mixedJacobi
    (nonExampleBracket₁_self K) (nonExampleBracket₁_leibniz K)
    (nonExampleBracket₂_self K) (nonExampleBracket₂_leibniz K)
    hmix (1 : K) (1 : K) e₀ e₁ e₂
  simp only [one_smul, LinearMap.add_apply, map_add] at hjac
  have h0 := congr_fun hjac 0
  simp only [nonExampleBracket₁_apply, nonExampleBracket₂_apply, nonEx1Fn, sl2Fn,
    e₀, e₁, e₂, exVec3_zero, exVec3_one, exVec3_two, Pi.add_apply] at h0
  ring_nf at h0
  exact h2 (neg_eq_zero.mp h0)

/-! ### Example 2.14 & Example 3.7: Non-Isomorphic Heisenberg Pairs -/

/-- First 3-dimensional Heisenberg compatible pair `h₁`: `[x, y]₁ = z` and `{x, y}₁ = z`. -/
@[ext]
structure HeisenbergPairOne (K : Type u) where
  /-- Coordinates in the standard basis `(x, y, z)`. -/
  val : Fin 3 → K

/-- Second 3-dimensional Heisenberg compatible pair `h₂`: `[x, y]₂ = z` and `{x, z}₂ = y`. -/
@[ext]
structure HeisenbergPairTwo (K : Type u) where
  /-- Coordinates in the standard basis `(x, y, z)`. -/
  val : Fin 3 → K

namespace HeisenbergPairOne

variable {K : Type u}

instance [Field K] : AddCommGroup (HeisenbergPairOne K) where
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := HeisenbergPairOne.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := HeisenbergPairOne.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _

instance [Field K] : Module K (HeisenbergPairOne K) where
  smul r u := ⟨r • u.val⟩
  one_smul u := by ext i; exact one_smul K _
  mul_smul r s u := by ext i; exact mul_smul r s _
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r _ _
  add_smul r s u := by ext i; exact add_smul r s _
  zero_smul u := by ext i; exact zero_smul K _

instance [Field K] : CompatibleLieRing (HeisenbergPairOne K) where
  bracket₁ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨heisenbergBilin K u.val v.val⟩
          map_add' := fun v w ↦
            HeisenbergPairOne.ext (map_add (heisenbergBilin K u.val) v.val w.val)
          map_zero' := HeisenbergPairOne.ext (map_zero (heisenbergBilin K u.val)) }
      map_add' := fun u v ↦ by
        ext w i
        exact congr_fun (LinearMap.congr_fun (map_add (heisenbergBilin K) u.val v.val) w.val) i
      map_zero' := by
        ext w i
        change heisenbergFn (0 : Fin 3 → K) w.val i = 0
        fin_cases i <;> simp [heisenbergFn] }
  bracket₂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨heisenbergBilin K u.val v.val⟩
          map_add' := fun v w ↦
            HeisenbergPairOne.ext (map_add (heisenbergBilin K u.val) v.val w.val)
          map_zero' := HeisenbergPairOne.ext (map_zero (heisenbergBilin K u.val)) }
      map_add' := fun u v ↦ by
        ext w i
        exact congr_fun (LinearMap.congr_fun (map_add (heisenbergBilin K) u.val v.val) w.val) i
      map_zero' := by
        ext w i
        change heisenbergFn (0 : Fin 3 → K) w.val i = 0
        fin_cases i <;> simp [heisenbergFn] }
  bracket₁_self u := HeisenbergPairOne.ext (heisenbergFn_self u.val)
  leibniz₁ u v w := HeisenbergPairOne.ext (heisenbergFn_leibniz u.val v.val w.val)
  bracket₂_self u := HeisenbergPairOne.ext (heisenbergFn_self u.val)
  leibniz₂ u v w := HeisenbergPairOne.ext (heisenbergFn_leibniz u.val v.val w.val)
  mixed_jacobi u v w := by
    ext i
    change (heisenbergFn (heisenbergFn u.val v.val) w.val +
      heisenbergFn (heisenbergFn v.val w.val) u.val +
      heisenbergFn (heisenbergFn w.val u.val) v.val +
      heisenbergFn (heisenbergFn u.val v.val) w.val +
      heisenbergFn (heisenbergFn v.val w.val) u.val +
      heisenbergFn (heisenbergFn w.val u.val) v.val) i = 0
    fin_cases i <;> simp [heisenbergFn]

instance [Field K] : CompatibleLieAlgebra K (HeisenbergPairOne K) where
  lie₁_smul r u v := HeisenbergPairOne.ext (map_smul (heisenbergBilin K u.val) r v.val)
  lie₂_smul r u v := HeisenbergPairOne.ext (map_smul (heisenbergBilin K u.val) r v.val)

@[simp]
theorem zero_val [Field K] : (0 : HeisenbergPairOne K).val = 0 := rfl

@[simp]
theorem smul_val [Field K] (r : K) (u : HeisenbergPairOne K) : (r • u).val = r • u.val := rfl

@[simp]
theorem bracket₁_val [Field K] (u v : HeisenbergPairOne K) :
    (⁅u, v⁆₁).val = heisenbergFn u.val v.val := rfl

@[simp]
theorem bracket₂_val [Field K] (u v : HeisenbergPairOne K) :
    (⁅u, v⁆₂).val = heisenbergFn u.val v.val := rfl

/-- First basis vector `x` of `HeisenbergPairOne K`. -/
def x [Field K] : HeisenbergPairOne K := ⟨exVec3 1 0 0⟩

/-- Second basis vector `y` of `HeisenbergPairOne K`. -/
def y [Field K] : HeisenbergPairOne K := ⟨exVec3 0 1 0⟩

/-- Third basis vector `z` of `HeisenbergPairOne K`. -/
def z [Field K] : HeisenbergPairOne K := ⟨exVec3 0 0 1⟩

end HeisenbergPairOne

namespace HeisenbergPairTwo

variable {K : Type u}

instance [Field K] : AddCommGroup (HeisenbergPairTwo K) where
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  neg u := ⟨-u.val⟩
  zsmul n u := ⟨n • u.val⟩
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := HeisenbergPairTwo.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := HeisenbergPairTwo.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _

instance [Field K] : Module K (HeisenbergPairTwo K) where
  smul r u := ⟨r • u.val⟩
  one_smul u := by ext i; exact one_smul K _
  mul_smul r s u := by ext i; exact mul_smul r s _
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r _ _
  add_smul r s u := by ext i; exact add_smul r s _
  zero_smul u := by ext i; exact zero_smul K _

instance [Field K] : CompatibleLieRing (HeisenbergPairTwo K) where
  bracket₁ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨heisenbergBilin K u.val v.val⟩
          map_add' := fun v w ↦
            HeisenbergPairTwo.ext (map_add (heisenbergBilin K u.val) v.val w.val)
          map_zero' := HeisenbergPairTwo.ext (map_zero (heisenbergBilin K u.val)) }
      map_add' := fun u v ↦ by
        ext w i
        exact congr_fun (LinearMap.congr_fun (map_add (heisenbergBilin K) u.val v.val) w.val) i
      map_zero' := by
        ext w i
        change heisenbergFn (0 : Fin 3 → K) w.val i = 0
        fin_cases i <;> simp [heisenbergFn] }
  bracket₂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨heisenbergAltBilin K u.val v.val⟩
          map_add' := fun v w ↦
            HeisenbergPairTwo.ext (map_add (heisenbergAltBilin K u.val) v.val w.val)
          map_zero' := HeisenbergPairTwo.ext (map_zero (heisenbergAltBilin K u.val)) }
      map_add' := fun u v ↦ by
        ext w i
        exact congr_fun (LinearMap.congr_fun (map_add (heisenbergAltBilin K) u.val v.val) w.val) i
      map_zero' := by
        ext w i
        change heisenbergAltFn (0 : Fin 3 → K) w.val i = 0
        fin_cases i <;> simp [heisenbergAltFn] }
  bracket₁_self u := HeisenbergPairTwo.ext (heisenbergFn_self u.val)
  leibniz₁ u v w := HeisenbergPairTwo.ext (heisenbergFn_leibniz u.val v.val w.val)
  bracket₂_self u := HeisenbergPairTwo.ext (heisenbergAltFn_self u.val)
  leibniz₂ u v w := HeisenbergPairTwo.ext (heisenbergAltFn_leibniz u.val v.val w.val)
  mixed_jacobi u v w := by
    ext i
    change (heisenbergAltFn (heisenbergFn u.val v.val) w.val +
      heisenbergAltFn (heisenbergFn v.val w.val) u.val +
      heisenbergAltFn (heisenbergFn w.val u.val) v.val +
      heisenbergFn (heisenbergAltFn u.val v.val) w.val +
      heisenbergFn (heisenbergAltFn v.val w.val) u.val +
      heisenbergFn (heisenbergAltFn w.val u.val) v.val) i = 0
    fin_cases i <;> simp [heisenbergFn, heisenbergAltFn] <;> ring

instance [Field K] : CompatibleLieAlgebra K (HeisenbergPairTwo K) where
  lie₁_smul r u v := HeisenbergPairTwo.ext (map_smul (heisenbergBilin K u.val) r v.val)
  lie₂_smul r u v := HeisenbergPairTwo.ext (map_smul (heisenbergAltBilin K u.val) r v.val)

@[simp]
theorem zero_val [Field K] : (0 : HeisenbergPairTwo K).val = 0 := rfl

@[simp]
theorem bracket₁_val [Field K] (u v : HeisenbergPairTwo K) :
    (⁅u, v⁆₁).val = heisenbergFn u.val v.val := rfl

@[simp]
theorem bracket₂_val [Field K] (u v : HeisenbergPairTwo K) :
    (⁅u, v⁆₂).val = heisenbergAltFn u.val v.val := rfl

/-- First basis vector `x` of `HeisenbergPairTwo K`. -/
def x [Field K] : HeisenbergPairTwo K := ⟨exVec3 1 0 0⟩

/-- Second basis vector `y` of `HeisenbergPairTwo K`. -/
def y [Field K] : HeisenbergPairTwo K := ⟨exVec3 0 1 0⟩

/-- Third basis vector `z` of `HeisenbergPairTwo K`. -/
def z [Field K] : HeisenbergPairTwo K := ⟨exVec3 0 0 1⟩

end HeisenbergPairTwo

/-- Explicit Lie algebra isomorphism
`FirstLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairOne K)`. -/
def heisenbergPairOneFirstEquivSecond (K : Type u) [Field K] :
    FirstLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairOne K) where
  toFun u := ⟨u.val⟩
  invFun u := ⟨u.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Explicit Lie algebra isomorphism
`FirstLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ FirstLie (HeisenbergPairTwo K)`. -/
def heisenbergPairOneFirstEquivTwoFirst (K : Type u) [Field K] :
    FirstLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ FirstLie (HeisenbergPairTwo K) where
  toFun u := ⟨⟨u.val.val⟩⟩
  invFun u := ⟨⟨u.val.val⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Explicit Lie algebra isomorphism
`FirstLie (HeisenbergPairTwo K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairTwo K)` swapping `y` and `z`. -/
def heisenbergPairTwoFirstEquivSecond (K : Type u) [Field K] :
    FirstLie (HeisenbergPairTwo K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairTwo K) where
  toFun u := ⟨⟨exVec3 (u.val.val 0) (u.val.val 2) (u.val.val 1)⟩⟩
  invFun u := ⟨⟨exVec3 (u.val.val 0) (u.val.val 2) (u.val.val 1)⟩⟩
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r u := by ext i; fin_cases i <;> rfl
  map_lie' {u v} := by
    ext i
    change (exVec3 (⁅u.val, v.val⁆₁.val 0) (⁅u.val, v.val⁆₁.val 2) (⁅u.val, v.val⁆₁.val 1)) i =
      (⁅(⟨exVec3 (u.val.val 0) (u.val.val 2) (u.val.val 1)⟩ : HeisenbergPairTwo K),
        ⟨exVec3 (v.val.val 0) (v.val.val 2) (v.val.val 1)⟩⁆₂).val i
    simp only [HeisenbergPairTwo.bracket₁_val, HeisenbergPairTwo.bracket₂_val,
      heisenbergFn, heisenbergAltFn]
    fin_cases i <;> simp

/-- Explicit Lie algebra isomorphism
`FirstLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairTwo K)`. -/
def heisenbergPairOneFirstEquivTwoSecond (K : Type u) [Field K] :
    FirstLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairTwo K) :=
  (heisenbergPairOneFirstEquivTwoFirst K).trans (heisenbergPairTwoFirstEquivSecond K)

/-- Explicit Lie algebra isomorphism
`SecondLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairTwo K)`. -/
def heisenbergPairOneSecondEquivTwoSecond (K : Type u) [Field K] :
    SecondLie (HeisenbergPairOne K) ≃ₗ⁅K⁆ SecondLie (HeisenbergPairTwo K) :=
  (heisenbergPairOneFirstEquivSecond K).symm.trans (heisenbergPairOneFirstEquivTwoSecond K)

private def heisenbergPairOneFirstCenterIdeal (K : Type u) [Field K] :
    LieIdeal K (FirstLie (HeisenbergPairOne K)) where
  carrier := {w | w.val.val 0 = 0 ∧ w.val.val 1 = 0}
  add_mem' {u v} hu hv :=
    ⟨by change u.val.val 0 + v.val.val 0 = 0; rw [hu.1, hv.1, add_zero],
     by change u.val.val 1 + v.val.val 1 = 0; rw [hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {u} hu :=
    ⟨by change r * u.val.val 0 = 0; rw [hu.1, mul_zero],
     by change r * u.val.val 1 = 0; rw [hu.2, mul_zero]⟩
  lie_mem _ := ⟨rfl, rfl⟩

theorem heisenbergPairOne_firstLie_isNilpotent (K : Type u) [Field K] :
    LieRing.IsNilpotent (FirstLie (HeisenbergPairOne K)) := by
  refine LieModule.IsNilpotent.mk (R := K) (L := FirstLie (HeisenbergPairOne K))
    (M := FirstLie (HeisenbergPairOne K)) (k := 2) ?_
  have h1 : LieModule.lowerCentralSeries K (FirstLie (HeisenbergPairOne K))
      (FirstLie (HeisenbergPairOne K)) 1 ≤ heisenbergPairOneFirstCenterIdeal K := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro _ _ _ _
    exact ⟨rfl, rfl⟩
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro a _ w hw
  obtain ⟨h0, h1w⟩ := h1 hw
  rw [LieSubmodule.mem_bot]
  ext i
  fin_cases i
  · rfl
  · rfl
  · change a.val.val 0 * w.val.val 1 - a.val.val 1 * w.val.val 0 = 0
    rw [h0, h1w]
    ring

theorem heisenbergPairOne_secondLie_isNilpotent (K : Type u) [Field K] :
    LieRing.IsNilpotent (SecondLie (HeisenbergPairOne K)) := by
  have : LieRing.IsNilpotent (FirstLie (HeisenbergPairOne K)) :=
    heisenbergPairOne_firstLie_isNilpotent K
  exact lieRing_isNilpotent_of_equiv (heisenbergPairOneFirstEquivSecond K)

theorem heisenbergPairTwo_firstLie_isNilpotent (K : Type u) [Field K] :
    LieRing.IsNilpotent (FirstLie (HeisenbergPairTwo K)) := by
  have : LieRing.IsNilpotent (FirstLie (HeisenbergPairOne K)) :=
    heisenbergPairOne_firstLie_isNilpotent K
  exact lieRing_isNilpotent_of_equiv (heisenbergPairOneFirstEquivTwoFirst K)

theorem heisenbergPairTwo_secondLie_isNilpotent (K : Type u) [Field K] :
    LieRing.IsNilpotent (SecondLie (HeisenbergPairTwo K)) := by
  have : LieRing.IsNilpotent (FirstLie (HeisenbergPairTwo K)) :=
    heisenbergPairTwo_firstLie_isNilpotent K
  exact lieRing_isNilpotent_of_equiv (heisenbergPairTwoFirstEquivSecond K)

/-- The center of `HeisenbergPairOne K` is the 1-dimensional subspace spanned by `z`. -/
theorem center_heisenbergPairOne_eq_span (K : Type u) [Field K] :
    (CompatibleLieAlgebra.center K (HeisenbergPairOne K)).toSubmodule =
      Submodule.span K {HeisenbergPairOne.z} := by
  ext u
  rw [Submodule.mem_span_singleton, CompatibleLieAlgebra.mem_center_iff]
  constructor
  · rintro ⟨h1, _⟩
    have hy : (⁅u, HeisenbergPairOne.y⁆₁).val 2 = 0 :=
      congr_fun (congr_arg HeisenbergPairOne.val (h1 HeisenbergPairOne.y)) 2
    have hx : (⁅u, HeisenbergPairOne.x⁆₁).val 2 = 0 :=
      congr_fun (congr_arg HeisenbergPairOne.val (h1 HeisenbergPairOne.x)) 2
    simp only [HeisenbergPairOne.bracket₁_val, heisenbergFn, exVec3_two,
      HeisenbergPairOne.x, HeisenbergPairOne.y, exVec3_zero, exVec3_one] at hx hy
    have hu0 : u.val 0 = 0 := by
      rw [mul_one, mul_zero, sub_zero] at hy; exact hy
    have hu1 : u.val 1 = 0 := by
      rw [mul_zero, mul_one, zero_sub, neg_eq_zero] at hx; exact hx
    refine ⟨u.val 2, ?_⟩
    ext i
    fin_cases i
    · change u.val 2 * 0 = u.val 0; simp [hu0]
    · change u.val 2 * 0 = u.val 1; simp [hu1]
    · change u.val 2 * 1 = u.val 2; simp
  · rintro ⟨r, rfl⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;> ext i <;>
      fin_cases i <;>
      simp [HeisenbergPairOne.z, heisenbergFn]

theorem finrank_center_heisenbergPairOne (K : Type u) [Field K] :
    Module.finrank K (CompatibleLieAlgebra.center K (HeisenbergPairOne K)).toSubmodule = 1 := by
  rw [center_heisenbergPairOne_eq_span]
  refine finrank_span_singleton ?_
  intro h0
  have h2 : (HeisenbergPairOne.z : HeisenbergPairOne K).val 2 = 0 :=
    congr_fun (congr_arg HeisenbergPairOne.val h0) 2
  change (1 : K) = 0 at h2
  exact one_ne_zero h2

/-- The center of `HeisenbergPairTwo K` is trivial (`⊥`). -/
theorem center_heisenbergPairTwo_eq_bot (K : Type u) [Field K] :
    (CompatibleLieAlgebra.center K (HeisenbergPairTwo K)).toSubmodule = ⊥ := by
  ext u
  simp only [CompatibleLieAlgebra.mem_center_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : (⁅u, HeisenbergPairTwo.y⁆₁).val 2 = 0 :=
      congr_fun (congr_arg HeisenbergPairTwo.val (h1 HeisenbergPairTwo.y)) 2
    have hx₁ : (⁅u, HeisenbergPairTwo.x⁆₁).val 2 = 0 :=
      congr_fun (congr_arg HeisenbergPairTwo.val (h1 HeisenbergPairTwo.x)) 2
    have hx₂ : (⁅u, HeisenbergPairTwo.x⁆₂).val 1 = 0 :=
      congr_fun (congr_arg HeisenbergPairTwo.val (h2 HeisenbergPairTwo.x)) 1
    simp only [HeisenbergPairTwo.bracket₁_val, HeisenbergPairTwo.bracket₂_val,
      heisenbergFn, heisenbergAltFn, exVec3_one, exVec3_two,
      HeisenbergPairTwo.x, HeisenbergPairTwo.y, exVec3_zero] at hx₁ hx₂ hy
    have hu0 : u.val 0 = 0 := by
      rw [mul_one, mul_zero, sub_zero] at hy; exact hy
    have hu1 : u.val 1 = 0 := by
      rw [mul_zero, mul_one, zero_sub, neg_eq_zero] at hx₁; exact hx₁
    have hu2 : u.val 2 = 0 := by
      rw [mul_zero, mul_one, zero_sub, neg_eq_zero] at hx₂; exact hx₂
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
  · rintro rfl
    exact ⟨fun v ↦ by simp, fun v ↦ by simp⟩

theorem finrank_center_heisenbergPairTwo (K : Type u) [Field K] :
    Module.finrank K (CompatibleLieAlgebra.center K (HeisenbergPairTwo K)).toSubmodule = 0 := by
  rw [center_heisenbergPairTwo_eq_bot]
  exact finrank_bot K (HeisenbergPairTwo K)

/-- **Example 2.14**: Although all four component Lie algebras of `HeisenbergPairOne K` and
`HeisenbergPairTwo K` are isomorphic to the 3-dimensional Heisenberg Lie algebra, `h₁` and `h₂`
are not isomorphic as compatible Lie algebras. -/
theorem heisenbergPair_not_compatibleLieEquiv (K : Type u) [Field K] :
    ¬ Nonempty (CompatibleLieEquiv K (HeisenbergPairOne K) (HeisenbergPairTwo K)) := by
  rintro ⟨f⟩
  have hz : (HeisenbergPairOne.z : HeisenbergPairOne K) ∈
      (CompatibleLieAlgebra.center K (HeisenbergPairOne K)).toSubmodule := by
    rw [center_heisenbergPairOne_eq_span]
    exact Submodule.subset_span rfl
  have hfz : f HeisenbergPairOne.z ∈
      (CompatibleLieAlgebra.center K (HeisenbergPairTwo K)).toSubmodule := by
    rw [← f.map_center]
    exact Submodule.mem_map_of_mem hz
  rw [center_heisenbergPairTwo_eq_bot, Submodule.mem_bot] at hfz
  have hz0 : (HeisenbergPairOne.z : HeisenbergPairOne K) = 0 :=
    f.toLinearEquiv.injective (hfz.trans (map_zero f.toLinearEquiv).symm)
  have h2 : (HeisenbergPairOne.z : HeisenbergPairOne K).val 2 = 0 :=
    congr_fun (congr_arg HeisenbergPairOne.val hz0) 2
  change (1 : K) = 0 at h2
  exact one_ne_zero h2

/-- **Example 3.7 (positive side)**: `HeisenbergPairOne K` is a nilpotent compatible Lie
algebra. -/
theorem heisenbergPairOne_isNilpotent (K : Type u) [Field K] :
    CompatibleLieAlgebra.IsNilpotent K (HeisenbergPairOne K) := by
  rw [CompatibleLieAlgebra.isNilpotent_iff_upperCentralSeries]
  have h1 : upperCentralSeries K (HeisenbergPairOne K) 1 =
      Submodule.span K {HeisenbergPairOne.z} :=
    upperCentralSeries_one_eq_center.trans (center_heisenbergPairOne_eq_span K)
  refine ⟨2, ?_⟩
  ext u
  have h2 : u ∈ upperCentralSeries K (HeisenbergPairOne K) 2 ↔
      (∀ y : HeisenbergPairOne K, ⁅u, y⁆₁ ∈ upperCentralSeries K (HeisenbergPairOne K) 1) ∧
      (∀ y : HeisenbergPairOne K, ⁅u, y⁆₂ ∈ upperCentralSeries K (HeisenbergPairOne K) 1) :=
    Iff.rfl
  simp only [Submodule.mem_top, iff_true]
  rw [h2, h1]
  simp only [Submodule.mem_span_singleton]
  refine ⟨fun v ↦ ⟨u.val 0 * v.val 1 - u.val 1 * v.val 0, ?_⟩,
          fun v ↦ ⟨u.val 0 * v.val 1 - u.val 1 * v.val 0, ?_⟩⟩ <;>
    ext i <;>
    fin_cases i <;>
    simp [HeisenbergPairOne.z, heisenbergFn]

/-- **Example 3.7 (negative side)**: Although both component Lie algebras of
`HeisenbergPairTwo K` are nilpotent, `HeisenbergPairTwo K` is not nilpotent as a compatible Lie
algebra because its center is trivial. -/
theorem heisenbergPairTwo_not_isNilpotent (K : Type u) [Field K] :
    ¬ CompatibleLieAlgebra.IsNilpotent K (HeisenbergPairTwo K) := by
  have : Nontrivial (HeisenbergPairTwo K) := by
    refine ⟨⟨HeisenbergPairTwo.x, 0, fun h0 ↦ ?_⟩⟩
    have h0' : (HeisenbergPairTwo.x : HeisenbergPairTwo K).val 0 = 0 :=
      congr_fun (congr_arg HeisenbergPairTwo.val h0) 0
    change (1 : K) = 0 at h0'
    exact one_ne_zero h0'
  intro hnilp
  exact CompatibleLieAlgebra.center_ne_bot_of_isNilpotent hnilp (center_heisenbergPairTwo_eq_bot K)

end Papers.arxiv_2406_04036
