module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.Defs
public import PaperLib.Algebra.Lie.Coalgebra
public import Mathlib.LinearAlgebra.Contraction

/-!
# Nearly Coassociative Coalgebras, `L`-Coalgebras, and `R`-Coalgebras

Formalization of the first half of Section 5 of E. Barreiro, S. Benayadi, and C. Rizzo,
*Bialgebra theory for nearly associative algebras and $LR$-algebras: Equivalence,
characterization, and $LR$-Yang-Baxter equation* (`arXiv:2409.00390v2`), under standard Lean
axioms. Finite-free duality equivalences and Examples 5.7–5.8 are in `CoalgebraDuality.lean`.

## Main declarations

- Tensor-form algebra laws: `isNearlyAssociative_iff_mul_tensor`, `isLAlgebra_iff_mul_tensor`,
  `isRAlgebra_iff_mul_tensor`.
- Coalgebras & opposite comultiplication: `IsNearlyCoassociative`, `IsLCoalgebra`, `IsRCoalgebra`,
  `IsLRCoalgebra`, `IsNALCoalgebra`, `IsNearlyCoassociative.isLCoalgebra_iff_isRCoalgebra`,
  `nalCoalgebra_isRCoalgebra_and_isLRCoalgebra`, `opComul`, `isNearlyCoassociative_opComul_iff`,
  `isLCoalgebra_opComul_iff`, `isRCoalgebra_opComul_iff`.
- Dual convolution algebra & one-way duality: `dualMul`, `DualAlg`,
  `IsNearlyCoassociative.isNearlyAssociative_dualAlg`, `IsLCoalgebra.isLAlgebra_dualAlg`,
  `IsRCoalgebra.isRAlgebra_dualAlg`, `IsLRCoalgebra.isLRAlgebra_dualAlg`,
  `IsNALCoalgebra.isNALAlgebra_dualAlg`.

## Source correspondence

`main.tex` (Section 5, `1230–1369`): tensor laws (`1243–1272`),
Defs 5.1/5.2/5.5 (`1251, 1278, 1358`), Prop 5.3 (coalgebra-to-dual-algebra direction, `1335`),
Cor 5.4 (`1353`), Rmk 5.6 (`1367`).

## Formalization Notes

- **Definition 5.1, Corollary 5.4 (`main.tex`, lines 1255, 1353)**: prints
  `(Δ ⊗ I) Δ = ξ (I ⊗ Δ) Δ` with `ξ(x ⊗ y ⊗ z) = y ⊗ z ⊗ x` instead of `ξ⁻¹(x ⊗ y ⊗ z) = z ⊗ x ⊗ y`
  (`TensorProduct.cyclicPermRight`). Repaired via `IsNearlyCoassociative`; see
  `CoalgebraDuality.lean` for the disproofs on the un-repaired law.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Tensor-form algebra laws -/

/-- Tensor characterization of `IsNearlyAssociative A`:
`m ∘ₗ (m ⊗ id) = m ∘ₗ (id ⊗ m) ∘ₗ ξ ∘ₗ assoc` with `ξ = (TensorProduct.cyclicPermRight K A).symm`.
-/
theorem isNearlyAssociative_iff_mul_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    let m : A ⊗[K] A →ₗ[K] A := TensorProduct.lift (LinearMap.mul K A)
    IsNearlyAssociative A ↔ m ∘ₗ m.rTensor A = m ∘ₗ m.lTensor A ∘ₗ
      (TensorProduct.cyclicPermRight K A).symm.toLinearMap ∘ₗ
        (TensorProduct.assoc K A A A).toLinearMap := by
  intro m; rw [NearlyAssociative.isNearlyAssociative_iff]
  exact ⟨fun h ↦ TensorProduct.ext_threefold fun x y z ↦ by simpa [m] using h x y z,
    fun h x y z ↦ by simpa [m] using LinearMap.congr_fun h ((x ⊗ₜ[K] y) ⊗ₜ[K] z)⟩

/-- Tensor characterization of `IsLAlgebra A`: `m ∘ₗ (id ⊗ m) = m ∘ₗ (id ⊗ m) ∘ₗ (τ ⊗ id)`. -/
theorem isLAlgebra_iff_mul_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    let m : A ⊗[K] A →ₗ[K] A := TensorProduct.lift (LinearMap.mul K A)
    IsLAlgebra A ↔
      m ∘ₗ m.lTensor A = m ∘ₗ m.lTensor A ∘ₗ (TensorProduct.leftComm K A A A).toLinearMap := by
  intro m; rw [NearlyAssociative.isLAlgebra_iff]
  exact ⟨fun h ↦ TensorProduct.ext_threefold' fun x y z ↦ by simpa [m] using h x y z,
    fun h x y z ↦ by simpa [m] using LinearMap.congr_fun h (x ⊗ₜ[K] (y ⊗ₜ[K] z))⟩

/-- Tensor characterization of `IsRAlgebra A`: `m ∘ₗ (m ⊗ id) = m ∘ₗ (m ⊗ id) ∘ₗ (id ⊗ τ)`. -/
theorem isRAlgebra_iff_mul_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    let m : A ⊗[K] A →ₗ[K] A := TensorProduct.lift (LinearMap.mul K A)
    IsRAlgebra A ↔
      m ∘ₗ m.rTensor A = m ∘ₗ m.rTensor A ∘ₗ (TensorProduct.rightComm K A A A).toLinearMap := by
  intro m; rw [NearlyAssociative.isRAlgebra_iff]
  exact ⟨fun h ↦ TensorProduct.ext_threefold fun x y z ↦ by simpa [m] using h x y z,
    fun h x y z ↦ by simpa [m] using LinearMap.congr_fun h ((x ⊗ₜ[K] y) ⊗ₜ[K] z)⟩

/-! ### 2. Coalgebra definitions, `L ↔ R` equivalence, and opposite comultiplication -/

section Coalgebras
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Definition 5.1 (repaired): `Δ : A →ₗ[R] A ⊗[R] A` is *nearly coassociative* if
`assoc ∘ₗ (Δ ⊗ id) ∘ₗ Δ = ξ⁻¹ ∘ₗ (id ⊗ Δ) ∘ₗ Δ` with `ξ⁻¹ = TensorProduct.cyclicPermRight R A`. -/
def IsNearlyCoassociative (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
    (TensorProduct.cyclicPermRight R A).toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ
theorem isNearlyCoassociative_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyCoassociative Δ = ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      (TensorProduct.cyclicPermRight R A).toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ) := by rfl
@[simp, grind =] theorem isNearlyCoassociative_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyCoassociative Δ ↔ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      (TensorProduct.cyclicPermRight R A).toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ := by rfl

/-- Definition 5.2(1): `(A, Δ)` is an *`L`-coalgebra* if `(id ⊗ Δ) ∘ₗ Δ = (τ ⊗ id) ∘ₗ (id ⊗ Δ) ∘ₗ Δ`
via `TensorProduct.leftComm R A A A`. -/
def IsLCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  Δ.lTensor A ∘ₗ Δ = (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ
theorem isLCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLCoalgebra Δ =
      (Δ.lTensor A ∘ₗ Δ = (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ) := by
  rfl
@[simp, grind =] theorem isLCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLCoalgebra Δ ↔
      Δ.lTensor A ∘ₗ Δ = (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ := by rfl

private lemma conj_eq_iff {X Y : Type*} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] (e : X ≃ₗ[R] Y) {L₁ : X →ₗ[R] X} {L₂ : Y →ₗ[R] Y}
    (hL : e.toLinearMap ∘ₗ L₁ = L₂ ∘ₗ e.toLinearMap) (f : A →ₗ[R] X) :
    f = L₁ ∘ₗ f ↔ e.toLinearMap ∘ₗ f = L₂ ∘ₗ e.toLinearMap ∘ₗ f := by
  rw [LinearMap.ext_iff, LinearMap.ext_iff]; refine forall_congr' fun x ↦ ?_
  have hx := LinearMap.congr_fun hL (f x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx ⊢
  rw [← e.injective.eq_iff, hx]

theorem isLCoalgebra_iff_rTensor_comm (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLCoalgebra Δ ↔
      (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ =
        (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ
          (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ Δ.lTensor A ∘ₗ Δ := by
  rw [isLCoalgebra_iff]
  exact conj_eq_iff (TensorProduct.assoc R A A A).symm
    (TensorProduct.ext_threefold' fun _ _ _ ↦ rfl) (Δ.lTensor A ∘ₗ Δ)

/-- Definition 5.2(2): `(A, Δ)` is an *`R`-coalgebra* if
`assoc ∘ₗ (Δ ⊗ id) ∘ₗ Δ = (id ⊗ τ) ∘ₗ assoc ∘ₗ (Δ ⊗ id) ∘ₗ Δ`. -/
def IsRCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
    (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ
theorem isRCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRCoalgebra Δ = ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ) := by rfl
@[simp, grind =] theorem isRCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRCoalgebra Δ ↔ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ := by rfl
theorem isRCoalgebra_iff_rightComm (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRCoalgebra Δ ↔
      Δ.rTensor A ∘ₗ Δ = (TensorProduct.rightComm R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ := by
  rw [isRCoalgebra_iff]
  exact (conj_eq_iff (TensorProduct.assoc R A A A)
    (TensorProduct.ext_threefold fun _ _ _ ↦ rfl) (Δ.rTensor A ∘ₗ Δ)).symm

/-- Definition 5.2(3): `(A, Δ)` is an *`LR`-coalgebra* if it is both an `L`- and `R`-coalgebra. -/
def IsLRCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop := IsLCoalgebra Δ ∧ IsRCoalgebra Δ
theorem isLRCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLRCoalgebra Δ = (IsLCoalgebra Δ ∧ IsRCoalgebra Δ) := by rfl
@[simp, grind =] theorem isLRCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLRCoalgebra Δ ↔ IsLCoalgebra Δ ∧ IsRCoalgebra Δ := by rfl

/-- Definition 5.5: `(A, Δ)` is a *nearly coassociative `L`-coalgebra* (`NAL`-coalgebra) if it is
both nearly coassociative and an `L`-coalgebra. -/
def IsNALCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop := IsNearlyCoassociative Δ ∧ IsLCoalgebra Δ
theorem isNALCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNALCoalgebra Δ = (IsNearlyCoassociative Δ ∧ IsLCoalgebra Δ) := by rfl
@[simp, grind =] theorem isNALCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNALCoalgebra Δ ↔ IsNearlyCoassociative Δ ∧ IsLCoalgebra Δ := by rfl

/-- Corollary 5.4 (`cor: NCAcoal L-coal and R-coal`): if `(A, Δ)` is nearly coassociative, then
`Δ` is an `L`-coalgebra if and only if `Δ` is an `R`-coalgebra. -/
theorem IsNearlyCoassociative.isLCoalgebra_iff_isRCoalgebra {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyCoassociative Δ) : IsLCoalgebra Δ ↔ IsRCoalgebra Δ := by
  rw [isLCoalgebra_iff, isRCoalgebra_iff, (isNearlyCoassociative_iff Δ).mp h]
  exact conj_eq_iff (TensorProduct.cyclicPermRight R A)
    (TensorProduct.ext_threefold' fun _ _ _ ↦ by simp) (Δ.lTensor A ∘ₗ Δ)
theorem IsNALCoalgebra.toIsNearlyCoassociative {Δ : A →ₗ[R] A ⊗[R] A} (h : IsNALCoalgebra Δ) :
    IsNearlyCoassociative Δ := ((isNALCoalgebra_iff Δ).mp h).1
theorem IsNALCoalgebra.toIsLCoalgebra {Δ : A →ₗ[R] A ⊗[R] A} (h : IsNALCoalgebra Δ) :
    IsLCoalgebra Δ := ((isNALCoalgebra_iff Δ).mp h).2
theorem IsNALCoalgebra.toIsRCoalgebra {Δ : A →ₗ[R] A ⊗[R] A} (h : IsNALCoalgebra Δ) :
    IsRCoalgebra Δ := h.toIsNearlyCoassociative.isLCoalgebra_iff_isRCoalgebra.mp h.toIsLCoalgebra
theorem IsNALCoalgebra.toIsLRCoalgebra {Δ : A →ₗ[R] A ⊗[R] A} (h : IsNALCoalgebra Δ) :
    IsLRCoalgebra Δ := (isLRCoalgebra_iff Δ).mpr ⟨h.toIsLCoalgebra, h.toIsRCoalgebra⟩
/-- Remark 5.6 (`main.tex`, line 1367): every `NAL`-coalgebra is an `R`- and `LR`-coalgebra. -/
theorem nalCoalgebra_isRCoalgebra_and_isLRCoalgebra {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNALCoalgebra Δ) : IsRCoalgebra Δ ∧ IsLRCoalgebra Δ :=
  ⟨h.toIsRCoalgebra, h.toIsLRCoalgebra⟩
/-- The opposite comultiplication `τ ∘ₗ Δ` of `Δ : A →ₗ[R] A ⊗[R] A`. -/
def opComul (Δ : A →ₗ[R] A ⊗[R] A) : A →ₗ[R] A ⊗[R] A :=
  (TensorProduct.comm R A A).toLinearMap ∘ₗ Δ
theorem opComul_def (Δ : A →ₗ[R] A ⊗[R] A) :
    opComul Δ = (TensorProduct.comm R A A).toLinearMap ∘ₗ Δ := by rfl
@[simp, grind =] theorem opComul_apply (Δ : A →ₗ[R] A ⊗[R] A) (x : A) :
    opComul Δ x = TensorProduct.comm R A A (Δ x) := by rfl
@[simp] theorem opComul_opComul (Δ : A →ₗ[R] A ⊗[R] A) : opComul (opComul Δ) = Δ := by ext x; simp
variable (R A) in
private def revThreefold : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.cyclicPermRight R A).trans ((TensorProduct.comm R A A).lTensor A)
private lemma revThreefold_lTensor_opComul (Δ : A →ₗ[R] A ⊗[R] A) (x : A) :
    (opComul Δ).lTensor A (opComul Δ x) =
      revThreefold R A ((TensorProduct.assoc R A A A) (Δ.rTensor A (Δ x))) := by
  have heq : (opComul Δ).lTensor A ∘ₗ (TensorProduct.comm R A A).toLinearMap =
      (revThreefold R A).toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        Δ.rTensor A := TensorProduct.ext' fun a _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, opComul_apply]
    exact (Δ a).inductionOn (fun _ _ ↦ by simp [revThreefold]) fun _ _ hu hv ↦ by
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← opComul_apply] using
    LinearMap.congr_fun heq (Δ x)
private lemma revThreefold_assoc_rTensor_opComul (Δ : A →ₗ[R] A ⊗[R] A) (x : A) :
    (TensorProduct.assoc R A A A) ((opComul Δ).rTensor A (opComul Δ x)) =
      revThreefold R A (Δ.lTensor A (Δ x)) := by
  have heq : (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (opComul Δ).rTensor A ∘ₗ
        (TensorProduct.comm R A A).toLinearMap =
      (revThreefold R A).toLinearMap ∘ₗ Δ.lTensor A := TensorProduct.ext' fun _ b ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, opComul_apply]
    exact (Δ b).inductionOn (fun _ _ ↦ by simp [revThreefold]) fun _ _ hu hv ↦ by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hu, hv]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← opComul_apply] using
    LinearMap.congr_fun heq (Δ x)
theorem isNearlyCoassociative_opComul_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNearlyCoassociative (opComul Δ) ↔ IsNearlyCoassociative Δ := by
  have hcyc : (TensorProduct.cyclicPermRight R A).toLinearMap ∘ₗ (revThreefold R A).toLinearMap =
      (revThreefold R A).toLinearMap ∘ₗ (TensorProduct.cyclicPermRight R A).symm.toLinearMap :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [revThreefold]
  rw [isNearlyCoassociative_iff, isNearlyCoassociative_iff, LinearMap.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  have hcomp := LinearMap.congr_fun hcyc ((TensorProduct.assoc R A A A) (Δ.rTensor A (Δ x)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomp ⊢
  rw [revThreefold_assoc_rTensor_opComul, revThreefold_lTensor_opComul, hcomp,
    (revThreefold R A).injective.eq_iff, eq_comm (a := Δ.lTensor A (Δ x)),
    LinearEquiv.symm_apply_eq]

theorem isLCoalgebra_opComul_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsLCoalgebra (opComul Δ) ↔ IsRCoalgebra Δ := by
  have hrev : (revThreefold R A).toLinearMap ∘ₗ (TensorProduct.comm R A A).toLinearMap.lTensor A =
      (TensorProduct.leftComm R A A A).toLinearMap ∘ₗ (revThreefold R A).toLinearMap :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [revThreefold]
  rw [isLCoalgebra_iff, isRCoalgebra_iff, LinearMap.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  have hcomm := LinearMap.congr_fun hrev ((TensorProduct.assoc R A A A) (Δ.rTensor A (Δ x)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, revThreefold_lTensor_opComul,
    ← hcomm, (revThreefold R A).injective.eq_iff]

theorem isRCoalgebra_opComul_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsRCoalgebra (opComul Δ) ↔ IsLCoalgebra Δ := by
  have h := isLCoalgebra_opComul_iff (opComul Δ); rwa [opComul_opComul, iff_comm] at h

end Coalgebras

/-! ### 3. Dual algebra `DualAlg Δ`, `dualComulAlg`, `dualComul`, and Proposition 5.3 -/

/-- Type synonym `DualAlg Δ` for `Module.Dual R A` carrying the convolution product `⋆` induced by
`Δ : A →ₗ[R] A ⊗[R] A`. -/
@[expose] def DualAlg {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (_ : A →ₗ[R] A ⊗[R] A) : Type _ := Module.Dual R A

section DualAlgDefs
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Convolution multiplication `⋆` on `Module.Dual R A` induced by `Δ : A →ₗ[R] A ⊗[R] A`
(`eq: product A^*=coproduct A`, line 1309). -/
def dualMul (Δ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A where
  toFun f :=
    { toFun := fun g ↦ Δ.dualMap (TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g))
      map_add' := fun _ _ ↦ by ext x; simp [TensorProduct.tmul_add]
      map_smul' := fun _ _ ↦ by ext x; simp [TensorProduct.tmul_smul] }
  map_add' _ _ := by ext g x; simp [TensorProduct.add_tmul]
  map_smul' _ _ := by ext g x; simp [TensorProduct.smul_tmul]
theorem dualMul_def (Δ : A →ₗ[R] A ⊗[R] A) (f g : Module.Dual R A) :
    dualMul Δ f g = Δ.dualMap (TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g)) := by rfl
@[simp, grind =] theorem dualMul_apply (Δ : A →ₗ[R] A ⊗[R] A) (f g : Module.Dual R A) (x : A) :
    dualMul Δ f g x = TensorProduct.dualDistrib R A A (f ⊗ₜ[R] g) (Δ x) := by rfl

namespace DualAlg
variable {Δ : A →ₗ[R] A ⊗[R] A}

/-- Canonical bijection from `Module.Dual R A` to `DualAlg Δ`. -/
@[expose] def toDualAlg (Δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A ≃ DualAlg Δ := Equiv.refl _
/-- Canonical bijection from `DualAlg Δ` to `Module.Dual R A`. -/
@[expose] def ofDualAlg : DualAlg Δ ≃ Module.Dual R A := Equiv.refl _
@[simp, grind =] theorem ofDualAlg_toDualAlg (f : Module.Dual R A) :
    ofDualAlg (toDualAlg Δ f) = f := by rfl
@[simp, grind =] theorem toDualAlg_ofDualAlg (f : DualAlg Δ) :
    toDualAlg Δ (ofDualAlg f) = f := by rfl
@[ext] theorem ext {f g : DualAlg Δ} (h : ofDualAlg f = ofDualAlg g) : f = g := h

instance instNontrivial [Nontrivial (Module.Dual R A)] : Nontrivial (DualAlg Δ) :=
  ‹Nontrivial (Module.Dual R A)›
instance instSubsingleton [Subsingleton (Module.Dual R A)] : Subsingleton (DualAlg Δ) :=
  ‹Subsingleton (Module.Dual R A)›
instance instInhabited : Inhabited (DualAlg Δ) := inferInstanceAs (Inhabited (Module.Dual R A))
instance instAddCommMonoid : AddCommMonoid (DualAlg Δ) :=
  inferInstanceAs (AddCommMonoid (Module.Dual R A))
instance instModule : Module R (DualAlg Δ) := inferInstanceAs (Module R (Module.Dual R A))
instance instMul : Mul (DualAlg Δ) :=
  ⟨fun f g ↦ toDualAlg Δ (dualMul Δ (ofDualAlg f) (ofDualAlg g))⟩

@[simp, grind =] theorem toDualAlg_zero : toDualAlg Δ (0 : Module.Dual R A) = 0 := by rfl
@[simp, grind =] theorem ofDualAlg_zero : ofDualAlg (0 : DualAlg Δ) = 0 := by rfl
@[simp, grind =] theorem toDualAlg_add (f g : Module.Dual R A) :
    toDualAlg Δ (f + g) = toDualAlg Δ f + toDualAlg Δ g := by rfl
@[simp, grind =] theorem ofDualAlg_add (f g : DualAlg Δ) :
    ofDualAlg (f + g) = ofDualAlg f + ofDualAlg g := by rfl
@[simp, grind =] theorem toDualAlg_smul (r : R) (f : Module.Dual R A) :
    toDualAlg Δ (r • f) = r • toDualAlg Δ f := by rfl
@[simp, grind =] theorem ofDualAlg_smul (r : R) (f : DualAlg Δ) :
    ofDualAlg (r • f) = r • ofDualAlg f := by rfl
theorem mul_def (f g : DualAlg Δ) :
    f * g = toDualAlg Δ (dualMul Δ (ofDualAlg f) (ofDualAlg g)) := by rfl
@[simp, grind =] theorem ofDualAlg_mul (f g : DualAlg Δ) :
    ofDualAlg (f * g) = dualMul Δ (ofDualAlg f) (ofDualAlg g) := by rfl
@[simp, grind =] theorem toDualAlg_mul_toDualAlg (f g : Module.Dual R A) :
    toDualAlg Δ f * toDualAlg Δ g = toDualAlg Δ (dualMul Δ f g) := by rfl

instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (DualAlg Δ) where
  __ := instAddCommMonoid
  __ := instMul
  zero_mul _ := ext <| by simp
  mul_zero _ := ext <| by simp
  left_distrib _ _ _ := ext <| by simp
  right_distrib _ _ _ := ext <| by simp
instance instIsScalarTower : IsScalarTower R (DualAlg Δ) (DualAlg Δ) where
  smul_assoc _ _ _ := ext <| by simp
instance instSMulCommClass : SMulCommClass R (DualAlg Δ) (DualAlg Δ) where
  smul_comm _ _ _ := ext <| by simp

variable (R) in
/-- `R`-linear equivalence `Module.Dual R A ≃ₗ[R] DualAlg Δ`. -/
def linearEquiv (Δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A ≃ₗ[R] DualAlg Δ :=
  { toDualAlg Δ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem linearEquiv_apply (f : Module.Dual R A) :
    linearEquiv R Δ f = toDualAlg Δ f := by rfl
@[simp, grind =] theorem linearEquiv_symm_apply (f : DualAlg Δ) :
    (linearEquiv R Δ).symm f = ofDualAlg f := by rfl
end DualAlg
end DualAlgDefs

section DualAlgRing
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
namespace DualAlg
variable {Δ : A →ₗ[R] A ⊗[R] A}
instance instAddCommGroup : AddCommGroup (DualAlg Δ) :=
  inferInstanceAs (AddCommGroup (Module.Dual R A))
@[simp, grind =] theorem toDualAlg_neg (f : Module.Dual R A) :
    toDualAlg Δ (-f) = -toDualAlg Δ f := by rfl
@[simp, grind =] theorem ofDualAlg_neg (f : DualAlg Δ) :
    ofDualAlg (-f) = -ofDualAlg f := by rfl
@[simp, grind =] theorem toDualAlg_sub (f g : Module.Dual R A) :
    toDualAlg Δ (f - g) = toDualAlg Δ f - toDualAlg Δ g := by rfl
@[simp, grind =] theorem ofDualAlg_sub (f g : DualAlg Δ) :
    ofDualAlg (f - g) = ofDualAlg f - ofDualAlg g := by rfl
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (DualAlg Δ) where
  __ := instAddCommGroup
  __ := instMul
  zero_mul _ := ext <| by simp
  mul_zero _ := ext <| by simp
  left_distrib _ _ _ := ext <| by simp
  right_distrib _ _ _ := ext <| by simp
end DualAlg
end DualAlgRing

section Duality
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

private def triplePair (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h))
@[simp] private lemma triplePair_tmul (f g h : Module.Dual R A) (x y z : A) :
    triplePair f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl

private lemma triplePair_lTensor (Δ : A →ₗ[R] A ⊗[R] A) (f g h : Module.Dual R A) (x : A) :
    triplePair f g h (Δ.lTensor A (Δ x)) = dualMul Δ f (dualMul Δ g h) x := by
  have heq : triplePair f g h ∘ₗ Δ.lTensor A =
      TensorProduct.dualDistrib R A A (f ⊗ₜ[R] dualMul Δ g h) := TensorProduct.ext' fun a b ↦ by
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.dualDistrib_apply,
      dualMul_apply]
    exact (Δ b).inductionOn (fun _ _ ↦ rfl) fun _ _ hu hv ↦ by
      simp only [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
  exact LinearMap.congr_fun heq (Δ x)

private lemma triplePair_assoc_rTensor (Δ : A →ₗ[R] A ⊗[R] A) (f g h : Module.Dual R A) (x : A) :
    triplePair f g h ((TensorProduct.assoc R A A A) (Δ.rTensor A (Δ x))) =
      dualMul Δ (dualMul Δ f g) h x := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A =
      TensorProduct.dualDistrib R A A (dualMul Δ f g ⊗ₜ[R] h) := TensorProduct.ext' fun a b ↦ by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.dualDistrib_apply, dualMul_apply]
    exact (Δ a).inductionOn (fun _ _ ↦ by simp [mul_assoc]) fun _ _ hu hv ↦ by
      simp only [TensorProduct.add_tmul, map_add, add_mul, hu, hv]
  exact LinearMap.congr_fun heq (Δ x)

private lemma triplePair_cyclicPermRight (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h (TensorProduct.cyclicPermRight R A t) = triplePair g h f t := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.cyclicPermRight R A).toLinearMap =
      triplePair g h f := TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_left_comm, mul_comm]
  exact LinearMap.congr_fun heq t

private lemma triplePair_cyclicPermRight_symm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h ((TensorProduct.cyclicPermRight R A).symm t) = triplePair h f g t := by
  have h1 := triplePair_cyclicPermRight h f g ((TensorProduct.cyclicPermRight R A).symm t)
  rwa [LinearEquiv.apply_symm_apply, eq_comm] at h1

private lemma triplePair_leftComm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h (TensorProduct.leftComm R A A A t) = triplePair g f h t := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.leftComm R A A A).toLinearMap =
      triplePair g f h := TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_left_comm]
  exact LinearMap.congr_fun heq t

private lemma triplePair_lTensor_comm (f g h : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair f g h ((TensorProduct.comm R A A).toLinearMap.lTensor A t) =
      triplePair f h g t := by
  have heq : triplePair f g h ∘ₗ (TensorProduct.comm R A A).toLinearMap.lTensor A =
      triplePair f h g := TensorProduct.ext_threefold' fun _ _ _ ↦ by simp [mul_comm]
  exact LinearMap.congr_fun heq t

theorem IsNearlyCoassociative.isNearlyAssociative_dualAlg {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNearlyCoassociative Δ) : IsNearlyAssociative (DualAlg Δ) where
  nearly_assoc f g k := DualAlg.ext <| LinearMap.ext fun x ↦ by
    have hx := congrArg (triplePair (DualAlg.ofDualAlg f) (DualAlg.ofDualAlg g)
      (DualAlg.ofDualAlg k)) (LinearMap.congr_fun (isNearlyCoassociative_iff Δ |>.mp h) x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DualAlg.ofDualAlg_mul,
      triplePair_assoc_rTensor, triplePair_cyclicPermRight, triplePair_lTensor] using hx

theorem IsLCoalgebra.isLAlgebra_dualAlg {Δ : A →ₗ[R] A ⊗[R] A} (h : IsLCoalgebra Δ) :
    IsLAlgebra (DualAlg Δ) where
  left_comm_mul f g k := DualAlg.ext <| LinearMap.ext fun x ↦ by
    have hx := congrArg (triplePair (DualAlg.ofDualAlg f) (DualAlg.ofDualAlg g)
      (DualAlg.ofDualAlg k)) (LinearMap.congr_fun (isLCoalgebra_iff Δ |>.mp h) x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DualAlg.ofDualAlg_mul,
      triplePair_lTensor, triplePair_leftComm] using hx

theorem IsRCoalgebra.isRAlgebra_dualAlg {Δ : A →ₗ[R] A ⊗[R] A} (h : IsRCoalgebra Δ) :
    IsRAlgebra (DualAlg Δ) where
  right_comm_mul f g k := DualAlg.ext <| LinearMap.ext fun x ↦ by
    have hx := congrArg (triplePair (DualAlg.ofDualAlg f) (DualAlg.ofDualAlg g)
      (DualAlg.ofDualAlg k)) (LinearMap.congr_fun (isRCoalgebra_iff Δ |>.mp h) x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DualAlg.ofDualAlg_mul,
      triplePair_assoc_rTensor, triplePair_lTensor_comm] using hx

theorem IsLRCoalgebra.isLRAlgebra_dualAlg {Δ : A →ₗ[R] A ⊗[R] A} (h : IsLRCoalgebra Δ) :
    IsLRAlgebra (DualAlg Δ) := by
  rcases (isLRCoalgebra_iff Δ).mp h with ⟨hl, hr⟩
  exact { hl.isLAlgebra_dualAlg, hr.isRAlgebra_dualAlg with }

theorem IsNALCoalgebra.isNALAlgebra_dualAlg {Δ : A →ₗ[R] A ⊗[R] A} (h : IsNALCoalgebra Δ) :
    IsNALAlgebra (DualAlg Δ) :=
  { h.toIsNearlyCoassociative.isNearlyAssociative_dualAlg,
    h.toIsLCoalgebra.isLAlgebra_dualAlg with }
end Duality

end Papers.arxiv_2409_00390

end
