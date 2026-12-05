module

public import Papers.arxiv_2404_17741.NambuPoissonBasic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Codimension-3 Nambu–Poisson Algebra Example

Constructs `InfCodimThreeNambu F`, an infinite-dimensional non-abelian Poisson $(2\text{-}3)$-
algebra over any field `F` (arbitrary characteristic) with zero associative multiplication and
ternary bracket given by the $3 \times 3$ determinant on the `Fin 3 → F` summand landing in the
`0`-th coordinate of `ℕ →₀ F`. Its center is `{0} × (ℕ →₀ F)` of exact codimension `3`.
-/

@[expose] public section

noncomputable section

open scoped TernaryBracket

/-- Carrier `(Fin 3 → F) × (ℕ →₀ F)` for an infinite-dimensional non-abelian Poisson
$(2\text{-}3)$-algebra over `F` whose center has exact codimension `3`. -/
def InfCodimThreeNambu (F : Type*) [Field F] : Type _ :=
  (Fin 3 → F) × (ℕ →₀ F)

namespace InfCodimThreeNambu

variable {F : Type*} [Field F]

/-- The $3 \times 3$ determinant of three vectors in `Fin 3 → F`. -/
def det3 (u v w : Fin 3 → F) : F :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

instance : AddCommGroup (InfCodimThreeNambu F) :=
  inferInstanceAs (AddCommGroup ((Fin 3 → F) × (ℕ →₀ F)))

instance : Module F (InfCodimThreeNambu F) :=
  inferInstanceAs (Module F ((Fin 3 → F) × (ℕ →₀ F)))

instance : Mul (InfCodimThreeNambu F) := ⟨fun _ _ ↦ 0⟩

@[simp] theorem zero_fst : (0 : InfCodimThreeNambu F).1 = 0 := rfl
@[simp] theorem zero_snd : (0 : InfCodimThreeNambu F).2 = 0 := rfl
@[simp] theorem add_fst (x y : InfCodimThreeNambu F) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem add_snd (x y : InfCodimThreeNambu F) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem smul_fst (r : F) (x : InfCodimThreeNambu F) : (r • x).1 = r • x.1 := rfl
@[simp] theorem smul_snd (r : F) (x : InfCodimThreeNambu F) : (r • x).2 = r • x.2 := rfl
@[simp] theorem mul_eq_zero (x y : InfCodimThreeNambu F) : x * y = 0 := rfl

instance : NonUnitalCommRing (InfCodimThreeNambu F) where
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl

instance : TernaryBracket (InfCodimThreeNambu F) where
  lie3 x y z := ((0 : Fin 3 → F), Finsupp.single 0 (det3 x.1 y.1 z.1))

@[simp] theorem lie3_fst (x y z : InfCodimThreeNambu F) : ⁅x, y, z⁆.1 = 0 := rfl

@[simp] theorem lie3_snd (x y z : InfCodimThreeNambu F) :
    ⁅x, y, z⁆.2 = Finsupp.single 0 (det3 x.1 y.1 z.1) := rfl

private lemma det3_add_left (u₁ u₂ v w : Fin 3 → F) :
    det3 (u₁ + u₂) v w = det3 u₁ v w + det3 u₂ v w := by
  simp only [det3, Pi.add_apply]; ring

private lemma det3_add_mid (u v₁ v₂ w : Fin 3 → F) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3, Pi.add_apply]; ring

private lemma det3_add_right (u v w₁ w₂ : Fin 3 → F) :
    det3 u v (w₁ + w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp only [det3, Pi.add_apply]; ring

private lemma det3_smul_left (r : F) (u v w : Fin 3 → F) :
    det3 (r • u) v w = r * det3 u v w := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

private lemma det3_self_left_mid (u w : Fin 3 → F) : det3 u u w = 0 := by
  simp only [det3]; ring

private lemma det3_self_left_right (u v : Fin 3 → F) : det3 u v u = 0 := by
  simp only [det3]; ring

private lemma det3_self_mid_right (u v : Fin 3 → F) : det3 u v v = 0 := by
  simp only [det3]; ring

private lemma det3_zero_left (v w : Fin 3 → F) : det3 0 v w = 0 := by
  simp only [det3, Pi.zero_apply]; ring

private lemma det3_zero_mid (u w : Fin 3 → F) : det3 u 0 w = 0 := by
  simp only [det3, Pi.zero_apply]; ring

private lemma det3_zero_right (u v : Fin 3 → F) : det3 u v 0 = 0 := by
  simp only [det3, Pi.zero_apply]; ring

instance : IsNambuPoissonAlgebra F (InfCodimThreeNambu F) where
  add_lie3 a₁ a₂ b c := Prod.ext (by simp) (by simp [det3_add_left, Finsupp.single_add])
  lie3_add_mid a b₁ b₂ c := Prod.ext (by simp) (by simp [det3_add_mid, Finsupp.single_add])
  lie3_add_right a b c₁ c₂ := Prod.ext (by simp) (by simp [det3_add_right, Finsupp.single_add])
  lie3_self_left_mid a b := Prod.ext rfl (by simp [det3_self_left_mid])
  lie3_self_left_right a b := Prod.ext rfl (by simp [det3_self_left_right])
  lie3_self_mid_right a b := Prod.ext rfl (by simp [det3_self_mid_right])
  lie3_jacobi a b x y z :=
    Prod.ext (by simp) (by simp [det3_zero_left, det3_zero_mid, det3_zero_right])
  smul_lie3 r a b c := Prod.ext (by simp) (by simp [det3_smul_left, Finsupp.smul_single])
  smul_assoc _ _ _ := (smul_zero _).symm
  smul_comm _ _ _ := smul_zero _
  leibniz_lie3 _ _ _ _ := Prod.ext (by simp) (by simp [det3_zero_left])

private def basisVec (i : Fin 3) : InfCodimThreeNambu F :=
  (Pi.single i 1, 0)

private lemma det3_std : det3 (Pi.single 0 (1 : F)) (Pi.single 1 1) (Pi.single 2 1) = 1 := by
  simp [det3]

theorem not_isLie3Abelian : ¬ IsLie3Abelian (InfCodimThreeNambu F) := by
  intro hab
  have h0 : ⁅basisVec (F := F) 0, basisVec 1, basisVec 2⁆ = 0 :=
    hab.lie3_eq_zero _ _ _
  have h1 := congrArg (fun x : InfCodimThreeNambu F ↦ x.2 0) h0
  rw [lie3_snd, zero_snd] at h1
  simp [basisVec, det3_std] at h1

theorem derivedIdeal_ne_bot : Lie3Algebra.derivedIdeal F (InfCodimThreeNambu F) ≠ ⊥ := by
  intro hbot
  exact not_isLie3Abelian (F := F)
    ((Lie3Algebra.isLie3Abelian_iff_derivedIdeal_eq_bot (R := F)).mpr hbot)

theorem not_module_finite : ¬ Module.Finite F (InfCodimThreeNambu F) := by
  intro hfin
  let incl : (ℕ →₀ F) →ₗ[F] InfCodimThreeNambu F :=
    { toFun := fun t ↦ (0, t)
      map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm rfl }
  have hinj : Function.Injective incl := fun _ _ h ↦ congrArg Prod.snd h
  have hfin_nat : Module.Finite F (ℕ →₀ F) := Module.Finite.of_injective incl hinj
  have hlt : Module.rank F (ℕ →₀ F) < Cardinal.aleph0 := Module.rank_lt_aleph0 F (ℕ →₀ F)
  rw [rank_finsupp_self F ℕ, Cardinal.mk_nat, Cardinal.lift_aleph0] at hlt
  exact lt_irrefl _ hlt

private def headLinearMap : InfCodimThreeNambu F →ₗ[F] (Fin 3 → F) where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fstIncl : (Fin 3 → F) →ₗ[F] InfCodimThreeNambu F where
  toFun v := (v, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

private lemma ker_headLinearMap_eq_center :
    LinearMap.ker (headLinearMap (F := F)) =
      (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule := by
  ext x
  change x.1 = 0 ↔ ∀ b c : InfCodimThreeNambu F, ⁅x, b, c⁆ = 0
  constructor
  · intro hx b c
    exact Prod.ext rfl (by simp [hx, det3_zero_left])
  · intro hx
    ext i
    fin_cases i
    · have h := congrArg (fun y : InfCodimThreeNambu F ↦ y.2 0)
        (hx (basisVec 1) (basisVec 2))
      rw [lie3_snd, zero_snd] at h
      simpa [basisVec, det3] using h
    · have h := congrArg (fun y : InfCodimThreeNambu F ↦ y.2 0)
        (hx (basisVec 2) (basisVec 0))
      rw [lie3_snd, zero_snd] at h
      simpa [basisVec, det3] using h
    · have h := congrArg (fun y : InfCodimThreeNambu F ↦ y.2 0)
        (hx (basisVec 0) (basisVec 1))
      rw [lie3_snd, zero_snd] at h
      simpa [basisVec, det3] using h

private def quotientCenterEquiv :
    (InfCodimThreeNambu F ⧸
      (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule) ≃ₗ[F]
      (Fin 3 → F) :=
  LinearEquiv.ofLinearMap
    (((NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule).liftQ
      headLinearMap (ker_headLinearMap_eq_center (F := F)).symm.le)
    (((NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule).mkQ.comp fstIncl)
    (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      change Submodule.Quotient.mk (fstIncl x.1) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, ← ker_headLinearMap_eq_center (F := F), LinearMap.mem_ker]
      change x.1 - x.1 = 0
      exact sub_self _)

theorem finite_quotient_center :
    Module.Finite F
      (InfCodimThreeNambu F ⧸
        (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule) :=
  Module.Finite.equiv (quotientCenterEquiv (F := F)).symm

theorem finrank_quotient_center :
    Module.finrank F
      (InfCodimThreeNambu F ⧸
        (NambuPoissonAlgebra.center F (InfCodimThreeNambu F)).toSubmodule) = 3 := by
  rw [(quotientCenterEquiv (F := F)).finrank_eq, Module.finrank_fin_fun]

end InfCodimThreeNambu
