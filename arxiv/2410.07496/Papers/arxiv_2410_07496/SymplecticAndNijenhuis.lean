module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Feiyan Song, "Admissible
   Yang-Baxter equation for Nijenhuis perm algebras", arXiv:2410.07496,
   https://arxiv.org/abs/2410.07496, DOI: https://doi.org/10.5802/jolt.1436. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PermAlgebra.YangBaxter
public import Papers.arxiv_2410_07496.NijenhuisPerm
public import Papers.arxiv_2410_07496.BialgebrasAndManinTriples

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Symplectic Perm Algebras, Cosymplectic Perm Coalgebras, and Nijenhuis Operators

Formalization of Section 3 of `NijPermBialgs.tex` (`arXiv:2410.07496`): quasitriangular perm
bialgebras, the classical co-perm Yang-Baxter equation and its duality, dual quasitriangular perm
bialgebras, symplectic perm algebras, cosymplectic perm coalgebras, Nijenhuis operators induced by
pairs `(r, ω)`, and 2-dimensional parametric examples over an arbitrary field `K` under standard
Lean axioms.

## Main declarations

- `IsQuasitriangularPermBialgebra`, `IsQuasitriangularPermBialgebra.isBialgebra`,
  `isQuasitriangularPermBialgebra_iff_eq_qt1`, `isQuasitriangularPermBialgebra_iff_eq_qt2`.
- `coPermYBEForm`, `IsCoPermYBESolution`, `dualFormOfTensor`,
  `isPermYBESolution_dualMul_of_isCoPermYBESolution`,
  `isCoPermYBESolution_dualComul_of_isPermYBESolution`.
- `dualCqtMul`, `IsDualQuasitriangularPermBialgebra`,
  `IsDualQuasitriangularPermBialgebra.isBialgebra`, `isDualQuasitriangular_iff_eq_cqt1`,
  `isDualQuasitriangular_iff_eq_cqt2`, `IsSymplecticPermAlg`,
  `IsDualQuasitriangularPermBialgebra.isSymplecticPermAlg`.
- `symplecticNijenhuisOp`, `cosymplecticNijenhuisOp`, `isNijenhuisPermAlg_symplecticNijenhuisOp`,
  `IsCosymplecticPermCoalg`, `IsQuasitriangularPermBialgebra.isCosymplecticPermCoalg`,
  `isNijenhuisPermCoalg_cosymplecticNijenhuisOp`, `ex_symplecticNijenhuis_witness`,
  `ex_cosymplecticNijenhuis_witness`.

## Source correspondence (`NijPermBialgs.tex`, `arXiv:2410.07496`)

- `\label{de:qt}`, `\label{pro:qt}`:
  `IsQuasitriangularPermBialgebra`, `.isBialgebra`, `isPermYBESolution_iff_eq_qt1`,
  `isPermYBESolution_iff_eq_qt2`, `isQuasitriangularPermBialgebra_iff_eq_qt1`,
  `isQuasitriangularPermBialgebra_iff_eq_qt2`.
- `\label{de:ccybe}`, Proposition at lines 1015-1020:
  `coPermYBEForm`, `IsCoPermYBESolution`, `dualFormOfTensor`,
  `isCoPermYBESolution_iff_isPermYBESolution_dualMul`,
  `isPermYBESolution_dualMul_of_isCoPermYBESolution`, `isCoPermYBESolution_dualComul_iff`,
  `isCoPermYBESolution_dualComul_of_isPermYBESolution`.
- `\label{de:cqt}`,
  Symplectic Perm Algebra Definition, `\label{pro:de:sym}`:
  `dualCqtMul`, `IsDualQuasitriangularPermBialgebra`, `.isBialgebra`,
  `isCoPermYBESolution_iff_eq_cqt1`, `isCoPermYBESolution_iff_eq_cqt2`,
  `isDualQuasitriangular_iff_eq_cqt1`, `isDualQuasitriangular_iff_eq_cqt2`,
  `IsSymplecticPermAlg`, `IsDualQuasitriangularPermBialgebra.isSymplecticPermAlg`.
- `\label{thm:ln}`, `\label{ex:thm:xc}`:
  `symplecticNijenhuisOp`, `cosymplecticNijenhuisOp`, `cosymplecticNijenhuisOp_eq_symplectic`,
  `isNijenhuisPermAlg_symplecticNijenhuisOp`, `diagRankOneTensor`, `fstSqBilin`,
  `coboundaryComul_rightProjPermMul_diagRankOne`, `isNijenhuisPermAlg_exLn`,
  `ex_symplecticNijenhuis_witness`, `cosympTensor`, `IsCosymplecticPermCoalg`,
  `IsQuasitriangularPermBialgebra.isCosymplecticPermCoalg`,
  `isNijenhuisPermCoalg_cosymplecticNijenhuisOp`, `exXcComul`, `dualCqtMul_exXcComul`,
  `isNijenhuisPermCoalg_exXc`, `ex_cosymplecticNijenhuis_witness`.

## Formalization Notes

None for Section 3 (`NijPermBialgs.tex:974-1221`).
-/

public section

namespace Papers.arxiv_2410_07496

open PermAlgebra
open scoped TensorProduct

/-! ### 1. Quasitriangular Perm Bialgebras -/

section Quasitriangular

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- A pair `(m, r)` defines a *quasitriangular perm bialgebra* `(g, m, r, coboundaryComul m r)`
if `m` is a perm multiplication and `r` is a symmetric solution of the classical perm Yang-Baxter
equation for `m`. -/
def IsQuasitriangularPermBialgebra (m : g →ₗ[K] g →ₗ[K] g) (r : g ⊗[K] g) : Prop :=
  LinearMap.IsPermMul m ∧ IsSymmTensor r ∧ IsPermYBESolution m r

/-- Definitional unfolding of `IsQuasitriangularPermBialgebra`. -/
theorem isQuasitriangularPermBialgebra_def (m : g →ₗ[K] g →ₗ[K] g) (r : g ⊗[K] g) :
    IsQuasitriangularPermBialgebra m r =
      (LinearMap.IsPermMul m ∧ IsSymmTensor r ∧ IsPermYBESolution m r) := by rfl

/-- Equivalence characterization of `IsQuasitriangularPermBialgebra`. -/
@[simp, grind =]
theorem isQuasitriangularPermBialgebra_iff {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g} :
    IsQuasitriangularPermBialgebra m r ↔
      LinearMap.IsPermMul m ∧ IsSymmTensor r ∧ IsPermYBESolution m r := by rfl

theorem IsQuasitriangularPermBialgebra.isPermMul {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g}
    (h : IsQuasitriangularPermBialgebra m r) : LinearMap.IsPermMul m := h.1

theorem IsQuasitriangularPermBialgebra.isSymmTensor {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g}
    (h : IsQuasitriangularPermBialgebra m r) : IsSymmTensor r := h.2.1

theorem IsQuasitriangularPermBialgebra.isPermYBESolution {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g}
    (h : IsQuasitriangularPermBialgebra m r) : IsPermYBESolution m r := h.2.2

/-- Any quasitriangular perm bialgebra datum `(m, r)` induces a perm bialgebra
`(m, coboundaryComul m r)`. -/
theorem IsQuasitriangularPermBialgebra.isBialgebra {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g}
    (h : IsQuasitriangularPermBialgebra m r) : IsBialgebra m (coboundaryComul m r) :=
  h.isPermYBESolution.isBialgebra_coboundaryComul h.isPermMul h.isSymmTensor

private lemma coboundaryComul_add (m : g →ₗ[K] g →ₗ[K] g) (u v : g ⊗[K] g) :
    coboundaryComul m (u + v) = coboundaryComul m u + coboundaryComul m v := by
  ext x; simp [coboundaryComul_apply, map_add]; abel

private lemma rTensor_add_fn {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] (f₁ f₂ : A →ₗ[K] B) (u : A ⊗[K] g) :
    (f₁ + f₂).rTensor g u = f₁.rTensor g u + f₂.rTensor g u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]; abel

private lemma lTensor_add_fn {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] (f₁ f₂ : A →ₗ[K] B) (u : g ⊗[K] A) :
    (f₁ + f₂).lTensor g u = f₁.lTensor g u + f₂.lTensor g u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]; abel

private lemma rTensor_smul_fn {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] (c : K) (f : A →ₗ[K] B) (u : A ⊗[K] g) :
    (c • f).rTensor g u = c • f.rTensor g u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul']
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

private lemma lTensor_smul_fn {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] (c : K) (f : A →ₗ[K] B) (u : g ⊗[K] A) :
    (c • f).lTensor g u = c • f.lTensor g u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

private lemma rTensor_coboundaryComul_eq (m : g →ₗ[K] g →ₗ[K] g) (r₁ r₂ : g ⊗[K] g) :
    (TensorProduct.assoc K g g g).toLinearMap ((coboundaryComul m r₂).rTensor g r₁) =
      leg13Mul12 m r₁ r₂ + leg23Mul12 m r₁ r₂ - leg12Mul23 m r₂ r₁ := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul _ _ => induction r₂ using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [LinearMap.rTensor_tmul, coboundaryComul_tmul, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, map_add, map_sub, LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_tmul, leg13Mul12_tmul, leg23Mul12_tmul, leg12Mul23_tmul]
    | add _ _ hu hv =>
      rw [coboundaryComul_add, rTensor_add_fn, map_add, hu, hv]
      simp only [map_add, LinearMap.add_apply]; abel
  | add _ _ hu hv =>
    rw [map_add, map_add, hu, hv]; simp only [map_add, LinearMap.add_apply]; abel

private lemma lTensor_coboundaryComul_eq (m : g →ₗ[K] g →ₗ[K] g) (r₁ r₂ : g ⊗[K] g) :
    (coboundaryComul m r₂).lTensor g r₁ =
      leg12Mul23 m r₁ r₂ + leg13Mul23 m r₁ r₂ - leg23Mul13 m r₂ r₁ := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul _ _ => induction r₂ using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [LinearMap.lTensor_tmul, coboundaryComul_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_sub, leg12Mul23_tmul, leg13Mul23_tmul, leg23Mul13_tmul]
    | add _ _ hu hv =>
      rw [coboundaryComul_add, lTensor_add_fn, hu, hv]; simp only [map_add, LinearMap.add_apply]
      abel
  | add _ _ hu hv => rw [map_add, hu, hv]; simp only [map_add, LinearMap.add_apply]; abel

private lemma rTensor_coboundaryComul_self (m : g →ₗ[K] g →ₗ[K] g) (r : g ⊗[K] g) :
    (TensorProduct.assoc K g g g).toLinearMap ((coboundaryComul m r).rTensor g r) -
        leg13Mul23 m r r =
      permYBETensor m r := by
  rw [rTensor_coboundaryComul_eq, permYBETensor_def]; abel

private lemma lTensor_coboundaryComul_self (m : g →ₗ[K] g →ₗ[K] g) (r : g ⊗[K] g) :
    (coboundaryComul m r).lTensor g r - leg12Mul13 m r r = -permQTens m r := by
  rw [lTensor_coboundaryComul_eq, permQTens_def]; abel

/-- Characterization of a classical PYBE solution via
`(TensorProduct.assoc K g g g).toLinearMap ((coboundaryComul m r).rTensor g r) = leg13Mul23 m r r`.
-/
theorem isPermYBESolution_iff_eq_qt1 (m : g →ₗ[K] g →ₗ[K] g) (r : g ⊗[K] g) :
    IsPermYBESolution m r ↔
      (TensorProduct.assoc K g g g).toLinearMap ((coboundaryComul m r).rTensor g r) =
        leg13Mul23 m r r := by
  rw [isPermYBESolution_iff, ← rTensor_coboundaryComul_self m r, sub_eq_zero]

/-- For a symmetric tensor `r`, `r` solves the classical perm Yang-Baxter equation iff
`(coboundaryComul m r).lTensor g r = leg12Mul13 m r r`. -/
theorem isPermYBESolution_iff_eq_qt2 (m : g →ₗ[K] g →ₗ[K] g) {r : g ⊗[K] g}
    (hSymm : IsSymmTensor r) :
    IsPermYBESolution m r ↔ (coboundaryComul m r).lTensor g r = leg12Mul13 m r r := by
  let τ := (TensorProduct.comm K g g).toLinearMap
  have hS : τ r = r := isSymmTensor_iff.mp hSymm
  have hAux (r₁ r₂ : g ⊗[K] g) :
      τ.lTensor g (leg13Mul12 m r₁ r₂) = leg12Mul13 m r₁ r₂ ∧
      τ.lTensor g (leg13Mul23 m r₁ r₂) = leg12Mul23 m r₁ (τ r₂) ∧
      τ.lTensor g (leg23Mul12 m r₁ r₂) = leg23Mul13 m (τ r₁) r₂ ∧
      τ.lTensor g (leg12Mul23 m r₁ r₂) = leg13Mul23 m r₁ (τ r₂) := by
    induction r₁ using TensorProduct.inductionOn with
    | tmul _ _ => induction r₂ using TensorProduct.inductionOn with
      | tmul _ _ => simp [τ]
      | add _ _ hu hv => simp only [map_add, hu, hv, and_self]
    | add _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, and_self]
  have hL := hAux r r
  rw [hS] at hL
  have hQ : permQTens m r = τ.lTensor g (permYBETensor m r) := by
    simp only [permQTens_def, permYBETensor_def, map_sub, map_add, hL.1, hL.2.1, hL.2.2.1,
      hL.2.2.2]; abel
  have hInj : Function.Injective (τ.lTensor g) := ((TensorProduct.comm K g g).lTensor g).injective
  have hR : (coboundaryComul m r).lTensor g r = leg12Mul13 m r r ↔ permQTens m r = 0 := by
    rw [← sub_eq_zero, lTensor_coboundaryComul_self m r, neg_eq_zero]
  rw [isPermYBESolution_iff, hR, hQ]
  exact ⟨fun h ↦ by simp [h], fun h ↦ hInj (by simpa only [map_zero] using h)⟩

/-- Characterization of a quasitriangular perm bialgebra via `(Δ_r ⊗ id)(r) = r¹ ⊗ r̄¹ ⊗ r² r̄²`. -/
theorem isQuasitriangularPermBialgebra_iff_eq_qt1 {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g}
    (hm : LinearMap.IsPermMul m) (hSymm : IsSymmTensor r) :
    IsQuasitriangularPermBialgebra m r ↔
      (TensorProduct.assoc K g g g).toLinearMap ((coboundaryComul m r).rTensor g r) =
        leg13Mul23 m r r := by
  rw [isQuasitriangularPermBialgebra_iff, isPermYBESolution_iff_eq_qt1 m r]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hm, hSymm, h⟩⟩

/-- Characterization of a quasitriangular perm bialgebra via `(id ⊗ Δ_r)(r) = r¹ r̄¹ ⊗ r² ⊗ r̄²`. -/
theorem isQuasitriangularPermBialgebra_iff_eq_qt2 {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g}
    (hm : LinearMap.IsPermMul m) (hSymm : IsSymmTensor r) :
    IsQuasitriangularPermBialgebra m r ↔
      (coboundaryComul m r).lTensor g r = leg12Mul13 m r r := by
  rw [isQuasitriangularPermBialgebra_iff, isPermYBESolution_iff_eq_qt2 m hSymm]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hm, hSymm, h⟩⟩

end Quasitriangular

/-! ### 2. Classical Co-Perm Yang-Baxter Equation and Duality -/

section CoPermYBE

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- The classical co-perm Yang-Baxter form associated to `(Δ, ω)` on `g`:
`ω(x₁, z) ω(x₂, y) - ω(x, z₁) ω(y, z₂) + ω(y₁, z) ω(x, y₂) - ω(x, y₁) ω(y₂, z)`. -/
def coPermYBEForm (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) (x y z : g) : K :=
  TensorProduct.dualDistrib K g g (ω.flip z ⊗ₜ[K] ω.flip y) (Δ x) -
    TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω y) (Δ z) +
    TensorProduct.dualDistrib K g g (ω.flip z ⊗ₜ[K] ω x) (Δ y) -
    TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω.flip z) (Δ y)

/-- Definitional unfolding of `coPermYBEForm`. -/
theorem coPermYBEForm_def (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) (x y z : g) :
    coPermYBEForm Δ ω x y z =
      TensorProduct.dualDistrib K g g (ω.flip z ⊗ₜ[K] ω.flip y) (Δ x) -
        TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω y) (Δ z) +
        TensorProduct.dualDistrib K g g (ω.flip z ⊗ₜ[K] ω x) (Δ y) -
        TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω.flip z) (Δ y) := by rfl

/-- A bilinear form `ω` solves the *classical co-perm Yang-Baxter equation* in `(g, Δ)` if
`coPermYBEForm Δ ω x y z = 0` for all `x, y, z : g`. -/
def IsCoPermYBESolution (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) : Prop :=
  ∀ x y z : g, coPermYBEForm Δ ω x y z = 0

/-- Definitional unfolding of `IsCoPermYBESolution`. -/
theorem isCoPermYBESolution_def (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) :
    IsCoPermYBESolution Δ ω = (∀ x y z : g, coPermYBEForm Δ ω x y z = 0) := by rfl

/-- Equivalence characterization of `IsCoPermYBESolution`. -/
@[simp, grind =]
theorem isCoPermYBESolution_iff {Δ : g →ₗ[K] g ⊗[K] g} {ω : g →ₗ[K] g →ₗ[K] K} :
    IsCoPermYBESolution Δ ω ↔ ∀ x y z : g, coPermYBEForm Δ ω x y z = 0 := by rfl

theorem isCoPermYBESolution_zero (Δ : g →ₗ[K] g ⊗[K] g) :
    IsCoPermYBESolution Δ (0 : g →ₗ[K] g →ₗ[K] K) := fun x y z ↦ by
  have hf : (0 : g →ₗ[K] g →ₗ[K] K).flip = 0 := by ext; rfl
  simp [coPermYBEForm_def, hf]

/-- Bilinear form on `Module.Dual K g` dual to a tensor `r : g ⊗[K] g`, defined by
`(ξ, η) ↦ dualDistrib K g g (ξ ⊗ₜ η) r`. -/
def dualFormOfTensor (r : g ⊗[K] g) : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] K :=
  TensorProduct.curry ((TensorProduct.dualDistrib K g g).flip r)

/-- Definitional unfolding of `dualFormOfTensor`. -/
theorem dualFormOfTensor_def (r : g ⊗[K] g) :
    dualFormOfTensor r = TensorProduct.curry ((TensorProduct.dualDistrib K g g).flip r) := by rfl

/-- Evaluation formula for `dualFormOfTensor`. -/
@[simp, grind =]
theorem dualFormOfTensor_apply (r : g ⊗[K] g) (ξ η : Module.Dual K g) :
    dualFormOfTensor r ξ η = TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) r := by rfl

theorem dualFormOfTensor_eq_apply_tensorSharp (r : g ⊗[K] g) (ξ η : Module.Dual K g) :
    dualFormOfTensor r ξ η = η (tensorSharp r ξ) := by
  rw [dualFormOfTensor_apply, apply_tensorSharp]

theorem isSymm_dualFormOfTensor_of_isSymmTensor {r : g ⊗[K] g} (hSymm : IsSymmTensor r) :
    LinearMap.BilinForm.IsSymm (dualFormOfTensor r) :=
  ⟨fun ξ η ↦ by
    rw [dualFormOfTensor_eq_apply_tensorSharp, dualFormOfTensor_eq_apply_tensorSharp,
      apply_tensorSharp_symm hSymm ξ η]⟩

private noncomputable def formOfDualTensor (r : Module.Dual K g ⊗[K] Module.Dual K g) :
    g →ₗ[K] g →ₗ[K] K :=
  (TensorProduct.curry (TensorProduct.dualDistrib K g g r)).comp LinearMap.id

private lemma formOfDualTensor_add (r₁ r₂ : Module.Dual K g ⊗[K] Module.Dual K g) :
    formOfDualTensor (r₁ + r₂) = formOfDualTensor r₁ + formOfDualTensor r₂ := by
  ext x y; simp [formOfDualTensor]

private lemma eval3_dualDistrib_dualMul [FiniteDimensional K g] (Δ : g →ₗ[K] g ⊗[K] g)
    (r₁ r₂ : Module.Dual K g ⊗[K] Module.Dual K g) (x y z : g) :
    let ev := Module.evalEquiv K g
    let eval3 := TensorProduct.dualDistrib K (Module.Dual K g)
      (Module.Dual K g ⊗[K] Module.Dual K g)
      (ev x ⊗ₜ[K] TensorProduct.dualDistrib K (Module.Dual K g) (Module.Dual K g)
        (ev y ⊗ₜ[K] ev z))
    eval3 (leg13Mul12 (dualMul Δ) r₁ r₂) =
      TensorProduct.dualDistrib K g g
        ((formOfDualTensor r₁).flip z ⊗ₜ[K] (formOfDualTensor r₂).flip y) (Δ x) ∧
    eval3 (leg13Mul23 (dualMul Δ) r₁ r₂) =
      TensorProduct.dualDistrib K g g
        (formOfDualTensor r₁ x ⊗ₜ[K] formOfDualTensor r₂ y) (Δ z) ∧
    eval3 (leg23Mul12 (dualMul Δ) r₁ r₂) =
      TensorProduct.dualDistrib K g g
        ((formOfDualTensor r₁).flip z ⊗ₜ[K] formOfDualTensor r₂ x) (Δ y) ∧
    eval3 (leg12Mul23 (dualMul Δ) r₁ r₂) =
      TensorProduct.dualDistrib K g g
        (formOfDualTensor r₁ x ⊗ₜ[K] (formOfDualTensor r₂).flip z) (Δ y) := by
  intro ev eval3
  have hD (u : g ⊗[K] g) (α β : Module.Dual K g) (c d : K) :
      TensorProduct.dualDistrib K g g ((c • α) ⊗ₜ[K] (d • β)) u =
        c * d * TensorProduct.dualDistrib K g g (α ⊗ₜ[K] β) u := by
    simp only [← dualFormOfTensor_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hc (ξ η : Module.Dual K g) (w : g) : formOfDualTensor (ξ ⊗ₜ[K] η) w = ξ w • η := by
    ext u; simp [formOfDualTensor, TensorProduct.curry_apply]
  have hcf (ξ η : Module.Dual K g) (w : g) :
      (formOfDualTensor (ξ ⊗ₜ[K] η)).flip w = η w • ξ := by
    ext u; simp [formOfDualTensor, TensorProduct.curry_apply, mul_comm]
  have hFlipAdd (f₁ f₂ : g →ₗ[K] g →ₗ[K] K) : (f₁ + f₂).flip = f₁.flip + f₂.flip := by
    ext _ _; rfl
  induction r₁ using TensorProduct.inductionOn with
  | tmul ξ₁ η₁ => induction r₂ using TensorProduct.inductionOn with
    | tmul ξ₂ η₂ =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [hc, hcf, hD, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
          eval3, ev, TensorProduct.dualDistrib_apply, Module.evalEquiv_apply,
          Module.Dual.eval_apply, dualMul_apply]; ring
    | add u v hu hv =>
      simp only [map_add, formOfDualTensor_add u v, hFlipAdd, LinearMap.add_apply,
        TensorProduct.tmul_add, hu, hv, and_self]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, formOfDualTensor_add u v, hFlipAdd,
      TensorProduct.add_tmul, hu, hv, and_self]

/-- Over a finite-dimensional space `g`, a bilinear form `ω` solves the classical co-perm
Yang-Baxter equation for `Δ` iff the dual tensor `(dualDistribEquiv K g g).symm (uncurry ω)`
solves the classical perm Yang-Baxter equation for `dualMul Δ`. -/
theorem isCoPermYBESolution_iff_isPermYBESolution_dualMul [FiniteDimensional K g]
    (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) :
    IsCoPermYBESolution Δ ω ↔
      IsPermYBESolution (dualMul Δ)
        ((TensorProduct.dualDistribEquiv K g g).symm (TensorProduct.uncurry (.id K) g g K ω)) := by
  let r := (TensorProduct.dualDistribEquiv K g g).symm (TensorProduct.uncurry (.id K) g g K ω)
  have hω : formOfDualTensor r = ω := by
    ext x y
    change TensorProduct.dualDistrib K g g r (x ⊗ₜ[K] y) = ω x y
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]
    exact congrArg (fun f : Module.Dual K (g ⊗[K] g) ↦ f (x ⊗ₜ[K] y))
      ((TensorProduct.dualDistribEquiv K g g).apply_symm_apply _)
  have hEval (x y z : g) :
      TensorProduct.dualDistrib K (Module.Dual K g) (Module.Dual K g ⊗[K] Module.Dual K g)
          (Module.evalEquiv K g x ⊗ₜ[K]
            TensorProduct.dualDistrib K (Module.Dual K g) (Module.Dual K g)
              (Module.evalEquiv K g y ⊗ₜ[K] Module.evalEquiv K g z))
          (permYBETensor (dualMul Δ) r) =
        coPermYBEForm Δ ω x y z := by
    have hL := eval3_dualDistrib_dualMul Δ r r x y z; dsimp only at hL; rw [hω] at hL
    rw [permYBETensor_def, map_sub, map_add, map_sub, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2,
      coPermYBEForm_def]
  rw [isCoPermYBESolution_iff, isPermYBESolution_iff]
  constructor
  · intro hCo
    refine tensor3_eq_of_tripleDual_eq fun φ ψ χ ↦ ?_
    obtain ⟨x, rfl⟩ := (Module.evalEquiv K g).surjective φ
    obtain ⟨y, rfl⟩ := (Module.evalEquiv K g).surjective ψ
    obtain ⟨z, rfl⟩ := (Module.evalEquiv K g).surjective χ
    rw [hEval x y z, hCo x y z, map_zero]
  · intro hSol x y z; rw [← hEval x y z, hSol, map_zero]

/-- Forward direction of the co-PYBE to PYBE duality on `(Module.Dual K g, dualMul Δ)`. -/
theorem isPermYBESolution_dualMul_of_isCoPermYBESolution [FiniteDimensional K g]
    {Δ : g →ₗ[K] g ⊗[K] g} {ω : g →ₗ[K] g →ₗ[K] K} (hω : IsCoPermYBESolution Δ ω) :
    IsPermYBESolution (dualMul Δ)
      ((TensorProduct.dualDistribEquiv K g g).symm (TensorProduct.uncurry (.id K) g g K ω)) :=
  (isCoPermYBESolution_iff_isPermYBESolution_dualMul Δ ω).mp hω

private lemma dualDistrib_eval_tmul_dual (z : Module.Dual K g ⊗[K] Module.Dual K g) (u v : g) :
    TensorProduct.dualDistrib K (Module.Dual K g) (Module.Dual K g)
        (Module.Dual.eval K g u ⊗ₜ[K] Module.Dual.eval K g v) z =
      TensorProduct.dualDistrib K g g z (u ⊗ₜ[K] v) := by
  induction z using TensorProduct.inductionOn with
  | tmul ξ η => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

private lemma dualFormOfTensor_eval_eq (r : g ⊗[K] g) (ξ : Module.Dual K g) :
    dualFormOfTensor r ξ = Module.Dual.eval K g (tensorSharp r ξ) := by
  ext η; rw [dualFormOfTensor_eq_apply_tensorSharp, Module.Dual.eval_apply]

private lemma dualFormOfTensor_flip_eval_eq (r : g ⊗[K] g) (ζ : Module.Dual K g) :
    (dualFormOfTensor r).flip ζ =
      Module.Dual.eval K g (tensorSharp ((TensorProduct.comm K g g).toLinearMap r) ζ) := by
  ext η
  rw [LinearMap.flip_apply, dualFormOfTensor_apply, Module.Dual.eval_apply, apply_tensorSharp]
  change TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ζ) r =
    TensorProduct.dualDistrib K g g (ζ ⊗ₜ[K] η) (TensorProduct.comm K g g r)
  rw [TensorProduct.dualDistrib_apply_comm]; simp

private lemma eval3_permYBETensor_eq (m : g →ₗ[K] g →ₗ[K] g) (ξ η ζ : Module.Dual K g)
    (r₁ r₂ : g ⊗[K] g) :
    let eval3 := TensorProduct.dualDistrib K g (g ⊗[K] g)
      (ξ ⊗ₜ[K] TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ζ))
    eval3 (leg13Mul12 m r₁ r₂) =
      ξ (m (tensorSharp ((TensorProduct.comm K g g).toLinearMap r₁) ζ)
        (tensorSharp ((TensorProduct.comm K g g).toLinearMap r₂) η)) ∧
    eval3 (leg13Mul23 m r₁ r₂) = ζ (m (tensorSharp r₁ ξ) (tensorSharp r₂ η)) ∧
    eval3 (leg23Mul12 m r₁ r₂) =
      η (m (tensorSharp ((TensorProduct.comm K g g).toLinearMap r₁) ζ) (tensorSharp r₂ ξ)) ∧
    eval3 (leg12Mul23 m r₁ r₂) =
      η (m (tensorSharp r₁ ξ) (tensorSharp ((TensorProduct.comm K g g).toLinearMap r₂) ζ)) := by
  intro eval3
  induction r₁ using TensorProduct.inductionOn with
  | tmul a b => induction r₂ using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [eval3, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
        TensorProduct.dualDistrib_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        tensorSharp_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨by ring, by ring, by ring, by ring⟩
    | add u v hu hv =>
      simp only [map_add, LinearMap.add_apply, tensorSharp_add, hu, hv, and_self]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, tensorSharp_add, hu, hv, and_self]

/-- Over a finite-dimensional space `g`, `dualFormOfTensor r` solves the classical co-perm
Yang-Baxter equation for `dualComul m` iff `r` solves the classical perm Yang-Baxter equation
for `m`. -/
theorem isCoPermYBESolution_dualComul_iff [FiniteDimensional K g] (m : g →ₗ[K] g →ₗ[K] g)
    (r : g ⊗[K] g) :
    IsCoPermYBESolution (dualComul m) (dualFormOfTensor r) ↔ IsPermYBESolution m r := by
  have hForm (ξ η ζ : Module.Dual K g) :
      coPermYBEForm (dualComul m) (dualFormOfTensor r) ξ η ζ =
        TensorProduct.dualDistrib K g (g ⊗[K] g)
          (ξ ⊗ₜ[K] TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ζ)) (permYBETensor m r) := by
    have hL := eval3_permYBETensor_eq m ξ η ζ r r; dsimp only at hL
    rw [coPermYBEForm_def, permYBETensor_def, map_sub, map_add, map_sub, hL.1, hL.2.1, hL.2.2.1,
      hL.2.2.2]
    simp only [dualFormOfTensor_eval_eq, dualFormOfTensor_flip_eval_eq,
      dualDistrib_eval_tmul_dual, dualDistrib_dualComul]
  rw [isCoPermYBESolution_iff, isPermYBESolution_iff]
  exact ⟨fun h ↦ tensor3_eq_of_tripleDual_eq fun ξ η ζ ↦ by rw [← hForm, h ξ η ζ, map_zero],
    fun h ξ η ζ ↦ by rw [hForm, h, map_zero]⟩

/-- Forward direction of the PYBE to co-PYBE duality on `(Module.Dual K g, dualComul m)`. -/
theorem isCoPermYBESolution_dualComul_of_isPermYBESolution [FiniteDimensional K g]
    {m : g →ₗ[K] g →ₗ[K] g} {r : g ⊗[K] g} (hr : IsPermYBESolution m r) :
    IsCoPermYBESolution (dualComul m) (dualFormOfTensor r) :=
  (isCoPermYBESolution_dualComul_iff m r).mpr hr

end CoPermYBE

/-! ### 3. Dual Quasitriangular Perm Bialgebras and Symplectic Perm Algebras -/

section DualQuasitriangular

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- Dual quasitriangular multiplication on `g` induced by `(Δ, ω)`:
`x ·_ω y = x₁ ω(x₂, y) + y₁ ω(x, y₂) - y₂ ω(x, y₁)`. -/
def dualCqtMul (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) : g →ₗ[K] g →ₗ[K] g :=
  LinearMap.mk₂ K (fun x y ↦
    TensorProduct.rid K g ((ω.flip y).lTensor g (Δ x)) +
      TensorProduct.rid K g ((ω x).lTensor g (Δ y)) -
      TensorProduct.lid K g ((ω x).rTensor g (Δ y)))
    (fun x₁ x₂ y ↦ by simp only [map_add, lTensor_add_fn, rTensor_add_fn]; abel)
    (fun c x y ↦ by simp only [map_smul, lTensor_smul_fn, rTensor_smul_fn, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by simp only [map_add, lTensor_add_fn]; abel)
    (fun c x y ↦ by simp only [map_smul, lTensor_smul_fn, smul_add, smul_sub])

/-- Definitional unfolding of `dualCqtMul`. -/
theorem dualCqtMul_def (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) :
    dualCqtMul Δ ω =
      LinearMap.mk₂ K (fun x y ↦
        TensorProduct.rid K g ((ω.flip y).lTensor g (Δ x)) +
          TensorProduct.rid K g ((ω x).lTensor g (Δ y)) -
          TensorProduct.lid K g ((ω x).rTensor g (Δ y)))
        (fun _ _ _ ↦ by simp only [map_add, lTensor_add_fn, rTensor_add_fn]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, lTensor_smul_fn, rTensor_smul_fn, smul_add, smul_sub])
        (fun _ _ _ ↦ by simp only [map_add, lTensor_add_fn]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, lTensor_smul_fn, smul_add, smul_sub]) := by rfl

/-- Evaluation formula for `dualCqtMul`. -/
@[simp, grind =]
theorem dualCqtMul_apply (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) (x y : g) :
    dualCqtMul Δ ω x y =
      TensorProduct.rid K g ((ω.flip y).lTensor g (Δ x)) +
        TensorProduct.rid K g ((ω x).lTensor g (Δ y)) -
        TensorProduct.lid K g ((ω x).rTensor g (Δ y)) := by rfl

private lemma dual_rid_lTensor (ξ f : Module.Dual K g) (u : g ⊗[K] g) :
    ξ (TensorProduct.rid K g (f.lTensor g u)) = TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] f) u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_comm]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma dual_lid_rTensor (ξ f : Module.Dual K g) (u : g ⊗[K] g) :
    ξ (TensorProduct.lid K g (f.rTensor g u)) = TensorProduct.dualDistrib K g g (f ⊗ₜ[K] ξ) u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Pairing any linear functional `ξ` with `dualCqtMul Δ ω x y`. -/
theorem apply_dualCqtMul (Δ : g →ₗ[K] g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K)
    (ξ : Module.Dual K g) (x y : g) :
    ξ (dualCqtMul Δ ω x y) =
      TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] ω.flip y) (Δ x) +
        TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] ω x) (Δ y) -
        TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ξ) (Δ y) := by
  rw [dualCqtMul_apply, map_sub, map_add, dual_rid_lTensor, dual_rid_lTensor, dual_lid_rTensor]

/-- A pair `(Δ, ω)` defines a *dual quasitriangular perm bialgebra* `(g, Δ, ω, dualCqtMul Δ ω)`
if `Δ` is a perm coalgebra comultiplication, `ω` is a symmetric bilinear form, and `ω` solves the
classical co-perm Yang-Baxter equation for `Δ`. -/
def IsDualQuasitriangularPermBialgebra (Δ : g →ₗ[K] g ⊗[K] g)
    (ω : g →ₗ[K] g →ₗ[K] K) : Prop :=
  IsCoalgebra Δ ∧ LinearMap.BilinForm.IsSymm ω ∧ IsCoPermYBESolution Δ ω

/-- Definitional unfolding of `IsDualQuasitriangularPermBialgebra`. -/
theorem isDualQuasitriangularPermBialgebra_def (Δ : g →ₗ[K] g ⊗[K] g)
    (ω : g →ₗ[K] g →ₗ[K] K) :
    IsDualQuasitriangularPermBialgebra Δ ω =
      (IsCoalgebra Δ ∧ LinearMap.BilinForm.IsSymm ω ∧ IsCoPermYBESolution Δ ω) := by rfl

/-- Equivalence characterization of `IsDualQuasitriangularPermBialgebra`. -/
@[simp, grind =]
theorem isDualQuasitriangularPermBialgebra_iff {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} :
    IsDualQuasitriangularPermBialgebra Δ ω ↔
      IsCoalgebra Δ ∧ LinearMap.BilinForm.IsSymm ω ∧ IsCoPermYBESolution Δ ω := by rfl

theorem IsDualQuasitriangularPermBialgebra.isCoalgebra {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} (h : IsDualQuasitriangularPermBialgebra Δ ω) :
    IsCoalgebra Δ := h.1

theorem IsDualQuasitriangularPermBialgebra.isSymm {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} (h : IsDualQuasitriangularPermBialgebra Δ ω) :
    LinearMap.BilinForm.IsSymm ω := h.2.1

theorem IsDualQuasitriangularPermBialgebra.isCoPermYBESolution {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} (h : IsDualQuasitriangularPermBialgebra Δ ω) :
    IsCoPermYBESolution Δ ω := h.2.2

private lemma flip_eq_of_isSymm {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω) :
    ω.flip = ω := by
  ext x y; exact hω.eq y x

/-- Characterization of `IsCoPermYBESolution` for symmetric `ω` via
`ω (dualCqtMul Δ ω x y) z = TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω y) (Δ z)`. -/
theorem isCoPermYBESolution_iff_eq_cqt1 (Δ : g →ₗ[K] g ⊗[K] g) {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) :
    IsCoPermYBESolution Δ ω ↔
      ∀ x y z : g, ω (dualCqtMul Δ ω x y) z =
        TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω y) (Δ z) := by
  have hDiff (x y z : g) :
      ω (dualCqtMul Δ ω x y) z - TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω y) (Δ z) =
        coPermYBEForm Δ ω x y z := by
    rw [hω.eq (dualCqtMul Δ ω x y) z, apply_dualCqtMul, flip_eq_of_isSymm hω, coPermYBEForm_def,
      flip_eq_of_isSymm hω]; ring
  rw [isCoPermYBESolution_iff]
  exact ⟨fun h x y z ↦ sub_eq_zero.mp ((hDiff x y z).trans (h x y z)),
    fun h x y z ↦ (hDiff x y z).symm.trans (sub_eq_zero.mpr (h x y z))⟩

/-- Characterization of `IsCoPermYBESolution` for symmetric `ω` via
`ω x (dualCqtMul Δ ω y z) = TensorProduct.dualDistrib K g g (ω y ⊗ₜ[K] ω z) (Δ x)`. -/
theorem isCoPermYBESolution_iff_eq_cqt2 (Δ : g →ₗ[K] g ⊗[K] g) {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) :
    IsCoPermYBESolution Δ ω ↔
      ∀ x y z : g, ω x (dualCqtMul Δ ω y z) =
        TensorProduct.dualDistrib K g g (ω y ⊗ₜ[K] ω z) (Δ x) := by
  have hDiff (x y z : g) :
      TensorProduct.dualDistrib K g g (ω y ⊗ₜ[K] ω z) (Δ x) - ω x (dualCqtMul Δ ω y z) =
        coPermYBEForm Δ ω x z y := by
    rw [apply_dualCqtMul, flip_eq_of_isSymm hω, coPermYBEForm_def, flip_eq_of_isSymm hω]; ring
  rw [isCoPermYBESolution_iff]
  exact ⟨fun h x y z ↦ (sub_eq_zero.mp ((hDiff x y z).trans (h x z y))).symm,
    fun h x y z ↦ (hDiff x z y).symm.trans (sub_eq_zero.mpr (h x z y).symm)⟩

/-- Characterization of a dual quasitriangular perm bialgebra via the left-product pairing
identity. -/
theorem isDualQuasitriangular_iff_eq_cqt1 {Δ : g →ₗ[K] g ⊗[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (hΔ : IsCoalgebra Δ) (hω : LinearMap.BilinForm.IsSymm ω) :
    IsDualQuasitriangularPermBialgebra Δ ω ↔
      ∀ x y z : g, ω (dualCqtMul Δ ω x y) z =
        TensorProduct.dualDistrib K g g (ω x ⊗ₜ[K] ω y) (Δ z) := by
  rw [isDualQuasitriangularPermBialgebra_iff, isCoPermYBESolution_iff_eq_cqt1 Δ hω]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hΔ, hω, h⟩⟩

/-- Characterization of a dual quasitriangular perm bialgebra via the right-product pairing
identity. -/
theorem isDualQuasitriangular_iff_eq_cqt2 {Δ : g →ₗ[K] g ⊗[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (hΔ : IsCoalgebra Δ) (hω : LinearMap.BilinForm.IsSymm ω) :
    IsDualQuasitriangularPermBialgebra Δ ω ↔
      ∀ x y z : g, ω x (dualCqtMul Δ ω y z) =
        TensorProduct.dualDistrib K g g (ω y ⊗ₜ[K] ω z) (Δ x) := by
  rw [isDualQuasitriangularPermBialgebra_iff, isCoPermYBESolution_iff_eq_cqt2 Δ hω]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hΔ, hω, h⟩⟩

private lemma dualDistrib_comm_self (ξ η : Module.Dual K g) (z : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) ((TensorProduct.comm K g g).toLinearMap z) =
      TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ξ) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [mul_comm]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma dualDistrib_rTensor_self (ξ η : Module.Dual K g) (f : Module.End K g)
    (z : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) (f.rTensor g z) =
      TensorProduct.dualDistrib K g g (f.dualMap ξ ⊗ₜ[K] η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma dualDistrib_lTensor_self (ξ η : Module.Dual K g) (f : Module.End K g)
    (z : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) (f.lTensor g z) =
      TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] f.dualMap η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma dualDistrib_comul_dualCqtMul {Δ : g →ₗ[K] g ⊗[K] g} (hΔ : IsCoalgebra Δ)
    {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω)
    (ξ η : Module.Dual K g) (x y : g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) (Δ (dualCqtMul Δ ω x y)) =
      dualMul Δ ξ (dualMul Δ η (ω y)) x + dualMul Δ (dualMul Δ ξ (ω x)) η y -
        dualMul Δ (dualMul Δ (ω x) ξ) η y := by
  have hm := isPermMul_dualMul_of_isCoalgebra hΔ
  rw [← dualMul_apply, apply_dualCqtMul, flip_eq_of_isSymm hω]
  simp only [← dualMul_apply]
  rw [hm.mul_assoc ξ η (ω y), hm.mul_assoc ξ η (ω x), hm.mul_right_comm ξ η (ω x),
    ← hm.mul_assoc ξ (ω x) η, ← hm.mul_assoc (ω x) ξ η]

private def lContr (ξ : Module.Dual K g) : g ⊗[K] g →ₗ[K] g :=
  (TensorProduct.lid K g).toLinearMap.comp (ξ.rTensor g)

private def rContr (ξ : Module.Dual K g) : g ⊗[K] g →ₗ[K] g :=
  (TensorProduct.rid K g).toLinearMap.comp (ξ.lTensor g)

private lemma eval_lContr {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω)
    (ξ : Module.Dual K g) (u : g ⊗[K] g) (c : g) :
    ω (lContr ξ u) c = TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] ω c) u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => simp [lContr, hω.eq b c]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma eval_rContr {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω)
    (ξ : Module.Dual K g) (u : g ⊗[K] g) (c : g) :
    ω (rContr ξ u) c = TensorProduct.dualDistrib K g g (ω c ⊗ₜ[K] ξ) u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => simp [rContr, hω.eq a c, mul_comm]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma dualDistrib_lContr_swap {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) (ξ η : Module.Dual K g) (u v : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ω (lContr ξ u) ⊗ₜ[K] η) v =
      TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] ω (rContr η v)) u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => induction v using TensorProduct.inductionOn with
    | tmul c d => simp [lContr, rContr, hω.eq b c]; ring
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hx, hy]

private lemma dualDistrib_lContr_right_swap {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) (ξ η : Module.Dual K g) (u v : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] ω (lContr η u)) v =
      TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ω (lContr ξ v)) u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => induction v using TensorProduct.inductionOn with
    | tmul c d => simp [lContr, hω.eq b d]; ring
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, hx, hy]

private lemma dualDistrib_rContr_swap {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) (ξ η : Module.Dual K g) (u v : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ω (rContr ξ u) ⊗ₜ[K] η) v =
      TensorProduct.dualDistrib K g g (ω (rContr η v) ⊗ₜ[K] ξ) u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => induction v using TensorProduct.inductionOn with
    | tmul c d => simp [rContr, hω.eq a c]; ring
    | add _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hy]
  | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hx, hy]

private lemma dualMap_leftMul_dualCqtMul (Δ : g →ₗ[K] g ⊗[K] g) {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) (ξ : Module.Dual K g) (x : g) :
    (leftMul (dualCqtMul Δ ω) x).dualMap ξ =
      ω (lContr ξ (Δ x)) + dualMul Δ ξ (ω x) - dualMul Δ (ω x) ξ := by
  ext c
  simp only [LinearMap.dualMap_apply, leftMul_apply, apply_dualCqtMul, flip_eq_of_isSymm hω,
    eval_lContr hω, dualMul_apply, LinearMap.sub_apply, LinearMap.add_apply]

private lemma dualMap_rightMul_dualCqtMul (Δ : g →ₗ[K] g ⊗[K] g) {ω : g →ₗ[K] g →ₗ[K] K}
    (hω : LinearMap.BilinForm.IsSymm ω) (ξ : Module.Dual K g) (x : g) :
    (rightMul (dualCqtMul Δ ω) x).dualMap ξ =
      dualMul Δ ξ (ω x) + ω (lContr ξ (Δ x)) - ω (rContr ξ (Δ x)) := by
  ext c
  simp only [LinearMap.dualMap_apply, rightMul_apply, apply_dualCqtMul, flip_eq_of_isSymm hω,
    eval_lContr hω, eval_rContr hω, dualMul_apply, LinearMap.sub_apply, LinearMap.add_apply]

private lemma isBialgebraCompat1_dualCqtMul {Δ : g →ₗ[K] g ⊗[K] g} (hΔ : IsCoalgebra Δ)
    {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω) :
    IsBialgebraCompat1 (dualCqtMul Δ ω) Δ := by
  have hm := isPermMul_dualMul_of_isCoalgebra hΔ
  rw [isBialgebraCompat1_iff]
  refine ⟨fun x y ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_,
    fun x y ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_⟩
  · simp only [map_sub, dualDistrib_comm_self, dualDistrib_comul_dualCqtMul hΔ hω]
    rw [hm.mul_assoc ξ (ω x) η, hm.mul_assoc (ω x) ξ η, hm.mul_right_comm (ω x) ξ η,
      hm.mul_right_comm ξ (ω x) η, hm.mul_assoc η (ω x) ξ, hm.mul_assoc (ω x) η ξ,
      hm.mul_right_comm η (ω x) ξ, hm.mul_assoc ξ (ω y) η, hm.mul_assoc (ω y) ξ η,
      hm.mul_right_comm (ω y) ξ η, hm.mul_right_comm ξ (ω y) η, hm.mul_assoc η (ω y) ξ,
      hm.mul_assoc (ω y) η ξ, hm.mul_right_comm η (ω y) ξ]; ring
  · simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply, dualDistrib_comm_self,
      dualDistrib_comul_dualCqtMul hΔ hω, dualDistrib_rTensor_self, dualDistrib_lTensor_self,
      dualMap_rightMul_dualCqtMul Δ hω, TensorProduct.add_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub]
    rw [dualDistrib_lContr_swap hω ξ η (Δ y) (Δ x), dualDistrib_rContr_swap hω ξ η (Δ y) (Δ x),
      dualDistrib_lContr_right_swap hω ξ η (Δ x) (Δ y),
      dualDistrib_lContr_swap hω η ξ (Δ x) (Δ y)]
    simp only [← dualMul_apply]
    rw [hm.mul_assoc ξ (ω x) η, hm.mul_assoc (ω x) ξ η, hm.mul_right_comm (ω x) ξ η,
      hm.mul_right_comm ξ (ω x) η, hm.mul_assoc η (ω x) ξ, hm.mul_assoc (ω x) η ξ,
      hm.mul_right_comm η (ω x) ξ, hm.mul_assoc ξ (ω y) η, hm.mul_right_comm ξ (ω y) η]; ring

private lemma isBialgebraCompat2_dualCqtMul {Δ : g →ₗ[K] g ⊗[K] g} (hΔ : IsCoalgebra Δ)
    {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω) :
    IsBialgebraCompat2 (dualCqtMul Δ ω) Δ := by
  have hm := isPermMul_dualMul_of_isCoalgebra hΔ
  rw [isBialgebraCompat2_iff]
  refine ⟨fun x y ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_,
    fun x y ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_,
    fun x y ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_⟩
  · simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply,
      dualDistrib_comul_dualCqtMul hΔ hω, dualDistrib_rTensor_self, dualDistrib_lTensor_self,
      dualMap_leftMul_dualCqtMul Δ hω, dualMap_rightMul_dualCqtMul Δ hω, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
    rw [dualDistrib_lContr_swap hω ξ η (Δ x) (Δ y),
      dualDistrib_lContr_right_swap hω ξ η (Δ y) (Δ x)]
    simp only [← dualMul_apply]
    rw [hm.mul_right_comm ξ (ω y) η]; ring
  · simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply, dualDistrib_comm_self,
      dualDistrib_comul_dualCqtMul hΔ hω, dualDistrib_rTensor_self, dualDistrib_lTensor_self,
      dualMap_leftMul_dualCqtMul Δ hω, dualMap_rightMul_dualCqtMul Δ hω, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
    rw [dualDistrib_lContr_swap hω ξ η (Δ x) (Δ y),
      dualDistrib_lContr_right_swap hω η ξ (Δ x) (Δ y)]
    simp only [← dualMul_apply]
    rw [hm.mul_right_comm η (ω x) ξ]; ring
  · simp only [LinearMap.rTensor_sub, LinearMap.lTensor_sub, LinearMap.sub_apply,
      LinearMap.add_apply, map_sub, map_add, dualDistrib_comm_self,
      dualDistrib_comul_dualCqtMul hΔ hω, dualDistrib_rTensor_self, dualDistrib_lTensor_self,
      dualMap_leftMul_dualCqtMul Δ hω, dualMap_rightMul_dualCqtMul Δ hω, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
    rw [dualDistrib_lContr_swap hω ξ η (Δ y) (Δ x), dualDistrib_rContr_swap hω ξ η (Δ y) (Δ x),
      dualDistrib_lContr_swap hω η ξ (Δ x) (Δ y)]
    simp only [← dualMul_apply]
    rw [hm.mul_assoc ξ (ω y) η, hm.mul_right_comm ξ (ω y) η, hm.mul_assoc ξ (ω x) η,
      hm.mul_assoc (ω x) η ξ, hm.mul_right_comm (ω x) η ξ, hm.mul_assoc (ω x) ξ η]; ring

/-- The dual quasitriangular multiplication `dualCqtMul Δ ω` is a perm multiplication when `Δ` is
a perm coalgebra and `ω` is a symmetric solution of the classical co-perm Yang-Baxter equation. -/
theorem isPermMul_dualCqtMul {Δ : g →ₗ[K] g ⊗[K] g} (hΔ : IsCoalgebra Δ)
    {ω : g →ₗ[K] g →ₗ[K] K} (hω : LinearMap.BilinForm.IsSymm ω)
    (hSol : IsCoPermYBESolution Δ ω) :
    LinearMap.IsPermMul (dualCqtMul Δ ω) := by
  have hm := isPermMul_dualMul_of_isCoalgebra hΔ
  have hcqt1 := (isCoPermYBESolution_iff_eq_cqt1 Δ hω).mp hSol
  have hωm (u v : g) : ω (dualCqtMul Δ ω u v) = dualMul Δ (ω u) (ω v) := by
    ext w; rw [hcqt1 u v w, dualMul_apply]
  have hEval : Function.Injective (Module.Dual.eval K g) :=
    (Module.Free.chooseBasis K g).eval_injective
  have hPair (ξ : Module.Dual K g) (u v : g) :
      ξ (dualCqtMul Δ ω u v) =
        dualMul Δ ξ (ω v) u + dualMul Δ ξ (ω u) v - dualMul Δ (ω u) ξ v := by
    rw [apply_dualCqtMul, flip_eq_of_isSymm hω]; simp only [dualMul_apply]
  rw [LinearMap.isPermMul_iff]
  refine ⟨fun x y z ↦ hEval (LinearMap.ext fun ξ ↦ ?_),
    fun x y z ↦ hEval (LinearMap.ext fun ξ ↦ ?_)⟩
  · simp only [Module.Dual.eval_apply, hPair, hωm]
    rw [hm.mul_assoc ξ (ω z) (ω y), hm.mul_right_comm ξ (ω z) (ω y),
      hm.mul_assoc ξ (ω z) (ω x), hm.mul_right_comm ξ (ω z) (ω x),
      ← hm.mul_assoc ξ (ω x) (ω z), ← hm.mul_assoc (ω x) ξ (ω z),
      ← hm.mul_assoc ξ (ω x) (ω y), hm.mul_assoc (ω x) (ω y) ξ,
      hm.mul_right_comm (ω x) (ω y) ξ, ← hm.mul_assoc (ω x) ξ (ω y),
      hm.mul_right_comm (ω y) ξ (ω x)]; ring
  · simp only [Module.Dual.eval_apply, hPair, hωm]
    rw [hm.mul_right_comm ξ (ω y) (ω z), hm.mul_right_comm (ω y) ξ (ω x),
      hm.mul_right_comm (ω z) ξ (ω x)]; ring

/-- Any dual quasitriangular perm bialgebra datum `(Δ, ω)` equips `g` with a perm bialgebra
`(dualCqtMul Δ ω, Δ)`. -/
theorem IsDualQuasitriangularPermBialgebra.isBialgebra {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} (h : IsDualQuasitriangularPermBialgebra Δ ω) :
    IsBialgebra (dualCqtMul Δ ω) Δ :=
  isBialgebra_iff.mpr
    ⟨isPermMul_dualCqtMul h.isCoalgebra h.isSymm h.isCoPermYBESolution, h.isCoalgebra,
      isBialgebraCompat1_dualCqtMul h.isCoalgebra h.isSymm,
      isBialgebraCompat2_dualCqtMul h.isCoalgebra h.isSymm⟩

/-- A pair `(mul, ω)` is a *symplectic perm algebra* if `mul` is a perm multiplication, `ω` is a
symmetric bilinear form, and `ω (mul x y) z + ω (mul x z) y = ω (mul z x) y + ω (mul z y) x` for
all `x, y, z : g`. -/
def IsSymplecticPermAlg (mul : g →ₗ[K] g →ₗ[K] g) (ω : g →ₗ[K] g →ₗ[K] K) : Prop :=
  LinearMap.IsPermMul mul ∧ LinearMap.BilinForm.IsSymm ω ∧
    ∀ x y z : g, ω (mul x y) z + ω (mul x z) y = ω (mul z x) y + ω (mul z y) x

/-- Definitional unfolding of `IsSymplecticPermAlg`. -/
theorem isSymplecticPermAlg_def (mul : g →ₗ[K] g →ₗ[K] g) (ω : g →ₗ[K] g →ₗ[K] K) :
    IsSymplecticPermAlg mul ω =
      (LinearMap.IsPermMul mul ∧ LinearMap.BilinForm.IsSymm ω ∧
        ∀ x y z : g, ω (mul x y) z + ω (mul x z) y = ω (mul z x) y + ω (mul z y) x) := by rfl

/-- Equivalence characterization of `IsSymplecticPermAlg`. -/
@[simp, grind =]
theorem isSymplecticPermAlg_iff {mul : g →ₗ[K] g →ₗ[K] g} {ω : g →ₗ[K] g →ₗ[K] K} :
    IsSymplecticPermAlg mul ω ↔
      LinearMap.IsPermMul mul ∧ LinearMap.BilinForm.IsSymm ω ∧
        ∀ x y z : g, ω (mul x y) z + ω (mul x z) y = ω (mul z x) y + ω (mul z y) x := by rfl

theorem IsSymplecticPermAlg.isPermMul {mul : g →ₗ[K] g →ₗ[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (h : IsSymplecticPermAlg mul ω) : LinearMap.IsPermMul mul := h.1

theorem IsSymplecticPermAlg.isSymm {mul : g →ₗ[K] g →ₗ[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (h : IsSymplecticPermAlg mul ω) : LinearMap.BilinForm.IsSymm ω := h.2.1

theorem IsSymplecticPermAlg.symplectic_eq {mul : g →ₗ[K] g →ₗ[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (h : IsSymplecticPermAlg mul ω) (x y z : g) :
    ω (mul x y) z + ω (mul x z) y = ω (mul z x) y + ω (mul z y) x := h.2.2 x y z

/-- Every dual quasitriangular perm bialgebra `(Δ, ω)` induces a symplectic perm algebra
`(dualCqtMul Δ ω, ω)`. -/
theorem IsDualQuasitriangularPermBialgebra.isSymplecticPermAlg {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} (h : IsDualQuasitriangularPermBialgebra Δ ω) :
    IsSymplecticPermAlg (dualCqtMul Δ ω) ω := by
  have hcqt := (isCoPermYBESolution_iff_eq_cqt1 Δ h.isSymm).mp h.isCoPermYBESolution
  refine ⟨h.isBialgebra.isPermMul, h.isSymm, fun x y z ↦ ?_⟩
  apply eq_of_sub_eq_zero
  rw [hcqt x y z, hcqt x z y, hcqt z x y, hcqt z y x]
  have hco := isCoPermYBESolution_iff.mp h.isCoPermYBESolution x y z
  rw [coPermYBEForm_def, flip_eq_of_isSymm h.isSymm] at hco
  rw [← neg_zero, ← hco]; ring

end DualQuasitriangular

/-! ### 4. Nijenhuis Operators from Symplectic and Cosymplectic Structures -/

section NijenhuisOperators

variable {K g : Type*} [CommRing K] [AddCommGroup g] [Module K g]

/-- Linear endomorphism `N(x) = ω(x, r¹) r²` induced by a tensor `r : g ⊗[K] g` and a bilinear
form `ω : g →ₗ[K] g →ₗ[K] K`. -/
def symplecticNijenhuisOp (r : g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) : g →ₗ[K] g :=
  (tensorSharp r).comp ω

/-- Definitional unfolding of `symplecticNijenhuisOp`. -/
theorem symplecticNijenhuisOp_def (r : g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) :
    symplecticNijenhuisOp r ω = (tensorSharp r).comp ω := by rfl

/-- Evaluation formula for `symplecticNijenhuisOp`. -/
@[simp, grind =]
theorem symplecticNijenhuisOp_apply (r : g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) (x : g) :
    symplecticNijenhuisOp r ω x = tensorSharp r (ω x) := by rfl

/-- Linear endomorphism `S(x) = r¹ ω(r², x)` induced by a tensor `r : g ⊗[K] g` and a bilinear
form `ω : g →ₗ[K] g →ₗ[K] K`. -/
def cosymplecticNijenhuisOp (r : g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) : g →ₗ[K] g :=
  (tensorSharp ((TensorProduct.comm K g g).toLinearMap r)).comp ω.flip

/-- Definitional unfolding of `cosymplecticNijenhuisOp`. -/
theorem cosymplecticNijenhuisOp_def (r : g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) :
    cosymplecticNijenhuisOp r ω =
      (tensorSharp ((TensorProduct.comm K g g).toLinearMap r)).comp ω.flip := by rfl

/-- Evaluation formula for `cosymplecticNijenhuisOp`. -/
@[simp, grind =]
theorem cosymplecticNijenhuisOp_apply (r : g ⊗[K] g) (ω : g →ₗ[K] g →ₗ[K] K) (x : g) :
    cosymplecticNijenhuisOp r ω x =
      tensorSharp ((TensorProduct.comm K g g).toLinearMap r) (ω.flip x) := by rfl

/-- When both `r` and `ω` are symmetric, `cosymplecticNijenhuisOp r ω` agrees with
`symplecticNijenhuisOp r ω`. -/
theorem cosymplecticNijenhuisOp_eq_symplectic {r : g ⊗[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (hr : IsSymmTensor r) (hω : LinearMap.BilinForm.IsSymm ω) :
    cosymplecticNijenhuisOp r ω = symplecticNijenhuisOp r ω := by
  have hS : (TensorProduct.comm K g g).toLinearMap r = r := isSymmTensor_iff.mp hr
  have hF : ω.flip = ω := by ext x y; exact hω.eq y x
  rw [cosymplecticNijenhuisOp_def, symplecticNijenhuisOp_def, hS, hF]

end NijenhuisOperators

section NijenhuisExampleDefs

/-- Parametric symmetric rank-1 tensor `λ • ((1, 0) ⊗ₜ (1, 0))` on `K × K`. -/
def diagRankOneTensor (K : Type*) [CommRing K] (lam : K) : (K × K) ⊗[K] (K × K) :=
  lam • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K)))

/-- Definitional unfolding of `diagRankOneTensor`. -/
theorem diagRankOneTensor_def (K : Type*) [CommRing K] (lam : K) :
    diagRankOneTensor K lam = lam • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) := by rfl

/-- Symmetric bilinear form `(x, y) ↦ ν * x.1 * y.1` on `K × K`. -/
def fstSqBilin (K : Type*) [CommRing K] (nu : K) : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y : K × K ↦ nu * x.1 * y.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, smul_eq_mul]; ring)

/-- Definitional unfolding of `fstSqBilin`. -/
theorem fstSqBilin_def (K : Type*) [CommRing K] (nu : K) :
    fstSqBilin K nu =
      LinearMap.mk₂ K (fun x y : K × K ↦ nu * x.1 * y.1)
        (fun _ _ _ ↦ by simp only [Prod.fst_add]; ring)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Prod.fst_add]; ring)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, smul_eq_mul]; ring) := by rfl

/-- Evaluation formula for `fstSqBilin`. -/
@[simp, grind =]
theorem fstSqBilin_apply (K : Type*) [CommRing K] (nu : K) (x y : K × K) :
    fstSqBilin K nu x y = nu * x.1 * y.1 := by rfl

/-- Evaluation of `symplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu)`. -/
theorem symplecticNijenhuisOp_diagRankOne_fstSq (K : Type*) [CommRing K] (lam nu : K)
    (x : K × K) :
    symplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu) x =
      (lam * nu * x.1, 0) := by
  simp only [symplecticNijenhuisOp_apply, diagRankOneTensor_def, tensorSharp_smul,
    LinearMap.smul_apply, tensorSharp_tmul, fstSqBilin_apply, mul_one]
  (ext <;> simp); ring

/-- Evaluation of `cosymplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu)`. -/
theorem cosymplecticNijenhuisOp_diagRankOne_fstSq (K : Type*) [CommRing K] (lam nu : K)
    (x : K × K) :
    cosymplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu) x =
      (lam * nu * x.1, 0) := by
  simp only [cosymplecticNijenhuisOp_apply, diagRankOneTensor_def, map_smul,
    TensorProduct.comm_tmul, LinearEquiv.coe_toLinearMap, tensorSharp_smul, LinearMap.smul_apply,
    tensorSharp_tmul, LinearMap.flip_apply, fstSqBilin_apply, mul_one]
  (ext <;> simp); ring

/-- Comultiplication `(x₁, x₂) ↦ x₁ • (e₁ ⊗ₜ e₁) + x₂ • (e₂ ⊗ₜ e₁)` on `K × K`. -/
def exXcComul (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) ⊗[K] (K × K) where
  toFun x := x.1 • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) +
    x.2 • (((0 : K), (1 : K)) ⊗ₜ[K] ((1 : K), (0 : K)))
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

/-- Definitional unfolding of `exXcComul`. -/
theorem exXcComul_def (K : Type*) [CommRing K] :
    exXcComul K =
      { toFun := fun x : K × K ↦ x.1 • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) +
          x.2 • (((0 : K), (1 : K)) ⊗ₜ[K] ((1 : K), (0 : K)))
        map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
        map_smul' := fun _ _ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul,
            RingHom.id_apply] } := by rfl

/-- Evaluation formula for `exXcComul`. -/
@[simp, grind =]
theorem exXcComul_apply (K : Type*) [CommRing K] (x : K × K) :
    exXcComul K x =
      x.1 • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) +
        x.2 • (((0 : K), (1 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) := by rfl

end NijenhuisExampleDefs

section NijenhuisSymplectic

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

private lemma eq_zero_of_comb1 {x a : K} (ha : a = 0) (k : K) (h : x = k * a) : x = 0 := by
  simp [ha, h]
private lemma eq_zero_of_comb2 {x a b : K} (ha : a = 0) (hb : b = 0) (k₁ k₂ : K)
    (h : x = k₁ * a + k₂ * b) : x = 0 := by simp [ha, hb, h]
private lemma eq_zero_of_comb3 {x a b c : K} (ha : a = 0) (hb : b = 0) (hc : c = 0)
    (k₁ k₂ k₃ : K) (h : x = k₁ * a + k₂ * b + k₃ * c) : x = 0 := by simp [ha, hb, hc, h]
private lemma eq_zero_of_comb4 {x a b c d : K} (ha : a = 0) (hb : b = 0) (hc : c = 0)
    (hd : d = 0) (k₁ k₂ k₃ k₄ : K) (h : x = k₁ * a + k₂ * b + k₃ * c + k₄ * d) : x = 0 := by
  simp [ha, hb, hc, hd, h]

private lemma apply_symplecticNijenhuisOp_symm {r : g ⊗[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (hr : IsSymmTensor r) (hω : LinearMap.BilinForm.IsSymm ω) (x y : g) :
    ω (symplecticNijenhuisOp r ω x) y = ω x (symplecticNijenhuisOp r ω y) := by
  rw [symplecticNijenhuisOp_apply, symplecticNijenhuisOp_apply, hω.eq _ y]
  exact apply_tensorSharp_symm hr (ω y) (ω x)

private lemma dualDistrib_coboundaryComul_symm (m : g →ₗ[K] g →ₗ[K] g) {r : g ⊗[K] g}
    (hr : IsSymmTensor r) (α β : Module.Dual K g) (u : g) :
    TensorProduct.dualDistrib K g g (α ⊗ₜ[K] β) (coboundaryComul m r u) =
      α (m u (tensorSharp r β)) + β (m u (tensorSharp r α)) -
        β (m (tensorSharp r α) u) := by
  have hS : (TensorProduct.comm K g g).toLinearMap r = r := isSymmTensor_iff.mp hr
  have hAux (r₀ : g ⊗[K] g) :
      TensorProduct.dualDistrib K g g (α ⊗ₜ[K] β) (coboundaryComul m r₀ u) =
        α (m u (tensorSharp ((TensorProduct.comm K g g).toLinearMap r₀) β)) +
          β (m u (tensorSharp r₀ α)) - β (m (tensorSharp r₀ α) u) := by
    induction r₀ using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [coboundaryComul_tmul, map_sub, map_add, TensorProduct.dualDistrib_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, tensorSharp_tmul, map_smul,
        LinearMap.smul_apply, smul_eq_mul]; ring
    | add p q hp hq =>
      simp only [coboundaryComul_apply, map_add, map_sub, tensorSharp_add,
        LinearMap.add_apply] at hp hq ⊢
      rw [← sub_eq_zero] at hp hq ⊢
      exact eq_zero_of_comb2 hp hq 1 1 (by ring)
  simpa only [hS] using hAux r

private lemma eq_cqt_sym_of_symplectic {m : g →ₗ[K] g →ₗ[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    {r : g ⊗[K] g} (hSymp : IsSymplecticPermAlg m ω) (hr : IsSymmTensor r)
    (hCo : IsCoPermYBESolution (coboundaryComul m r) ω) (x y z : g) :
    ω (m z x) (symplecticNijenhuisOp r ω y) - ω (m x z) (symplecticNijenhuisOp r ω y) -
        ω (m x y) (symplecticNijenhuisOp r ω z) + ω (m z y) (symplecticNijenhuisOp r ω x) =
      0 := by
  let N := symplecticNijenhuisOp r ω
  have hω := hSymp.isSymm
  have hF : ω.flip = ω := by ext u v; exact hω.eq v u
  have h0 := isCoPermYBESolution_iff.mp hCo x y z
  simp only [coPermYBEForm_def, hF, dualDistrib_coboundaryComul_symm m hr] at h0
  change (ω z (m x (N y)) + ω y (m x (N z)) - ω y (m (N z) x)) -
      (ω x (m z (N y)) + ω y (m z (N x)) - ω y (m (N x) z)) +
      (ω z (m y (N x)) + ω x (m y (N z)) - ω x (m (N z) y)) -
      (ω x (m y (N z)) + ω z (m y (N x)) - ω z (m (N x) y)) = 0 at h0
  rw [hω.eq z (m x (N y)), hω.eq y (m x (N z)), hω.eq y (m (N z) x),
    hω.eq x (m z (N y)), hω.eq y (m z (N x)), hω.eq y (m (N x) z),
    hω.eq x (m (N z) y), hω.eq z (m (N x) y)] at h0
  have hS1 := sub_eq_zero.mpr (hSymp.symplectic_eq x (N y) z)
  have hS2 := sub_eq_zero.mpr (hSymp.symplectic_eq x y (N z))
  have hS3 := sub_eq_zero.mpr (hSymp.symplectic_eq z y (N x))
  dsimp only [N] at h0 hS1 hS2 hS3 ⊢
  exact eq_zero_of_comb4 h0 hS1 hS2 hS3 1 (-1) (-1) 1 (by ring)

/-- If `(mul, ω)` is a symplectic perm algebra, `(mul, r)` is a quasitriangular perm
bialgebra, and `(coboundaryComul mul r, ω)` is a dual quasitriangular perm bialgebra, then
`symplecticNijenhuisOp r ω` makes `mul` a Nijenhuis perm algebra. -/
theorem isNijenhuisPermAlg_symplecticNijenhuisOp {mul : g →ₗ[K] g →ₗ[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} {r : g ⊗[K] g} (hSymp : IsSymplecticPermAlg mul ω)
    (hQt : IsQuasitriangularPermBialgebra mul r)
    (hCqt : IsDualQuasitriangularPermBialgebra (coboundaryComul mul r) ω) :
    IsNijenhuisPermAlg mul (symplecticNijenhuisOp r ω) := by
  let N := symplecticNijenhuisOp r ω
  have hOp := isOOperator_iff.mp
    ((isPermYBESolution_iff_isOOperator hQt.isSymmTensor).mp hQt.isPermYBESolution)
  have hω := hSymp.isSymm
  rw [isNijenhuisPermAlg_iff, isNijenhuisOp_iff]
  refine ⟨hSymp.isPermMul, fun x y ↦ ?_⟩
  have hO := hOp (ω x) (ω y)
  have hDual :
      dualAction (rightMul mul - leftMul mul) (N x) (ω y) + dualAction (rightMul mul) (N y) (ω x) =
        ω (mul (N x) y) + ω (mul x (N y)) - ω (N (mul x y)) := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, dualAction_apply, rightMul_apply,
      leftMul_apply, map_sub]
    rw [hω.eq y _, hω.eq y _, hω.eq x _,
      apply_symplecticNijenhuisOp_symm hQt.isSymmTensor hω (mul x y) z]
    have hCqtSym := eq_cqt_sym_of_symplectic hSymp hQt.isSymmTensor hCqt.isCoPermYBESolution x y z
    have hS1 := sub_eq_zero.mpr (hSymp.symplectic_eq (N x) y z)
    have hS2 := sub_eq_zero.mpr (hSymp.symplectic_eq x (N y) z)
    dsimp only [N] at hS1 hS2 hCqtSym ⊢
    exact eq_of_sub_eq_zero (eq_zero_of_comb3 hCqtSym hS1 hS2 (-1) (-1) (-1) (by ring))
  change mul (N x) (N y) = _ at hO
  dsimp only [N] at hO hDual
  simp only [← symplecticNijenhuisOp_apply r ω] at hO
  rw [hO, hDual, map_sub, map_add, ← symplecticNijenhuisOp_apply r ω,
    ← symplecticNijenhuisOp_apply r ω, ← symplecticNijenhuisOp_apply r ω]; abel

end NijenhuisSymplectic

section NijenhuisExampleLn

/-- Explicit coboundary comultiplication induced by `diagRankOneTensor K lam` on
`(K × K, rightProjPermMul K)`. -/
theorem coboundaryComul_rightProjPermMul_diagRankOne (K : Type*) [CommRing K] (lam : K)
    (x : K × K) :
    coboundaryComul (rightProjPermMul K) (diagRankOneTensor K lam) x =
      (lam * x.1) • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) +
        (lam * x.2) • (((1 : K), (0 : K)) ⊗ₜ[K] ((0 : K), (1 : K)) +
          ((0 : K), (1 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) := by
  have hx : x = x.1 • ((1 : K), (0 : K)) + x.2 • ((0 : K), (1 : K)) := by ext <;> simp
  have hz : (((0 : K), (0 : K)) : K × K) = 0 := rfl
  have h1 : coboundaryComul (rightProjPermMul K) (diagRankOneTensor K lam) (1, 0) =
      lam • (((1 : K), (0 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) := by
    simp [diagRankOneTensor_def, coboundaryComul_apply, rightProjPermMul_apply]
  have h2 : coboundaryComul (rightProjPermMul K) (diagRankOneTensor K lam) (0, 1) =
      lam • (((1 : K), (0 : K)) ⊗ₜ[K] ((0 : K), (1 : K)) +
        ((0 : K), (1 : K)) ⊗ₜ[K] ((1 : K), (0 : K))) := by
    simp only [diagRankOneTensor_def, coboundaryComul_apply, map_smul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, leftMul_apply, rightMul_apply, rightProjPermMul_apply, mul_one,
      mul_zero, hz, TensorProduct.tmul_zero, smul_zero, sub_zero, smul_add, add_comm]
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h1, h2]
  simp only [smul_smul, mul_comm _ lam]

/-- For arbitrary `lam, nu : K` over any field `K`,
`(rightProjPermMul K, diagRankOneTensor K lam)` is quasitriangular,
`(coboundaryComul (rightProjPermMul K) (diagRankOneTensor K lam), fstSqBilin K nu)` is dual
quasitriangular, `(rightProjPermMul K, fstSqBilin K nu)` is symplectic, and
`symplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu)` makes `rightProjPermMul K`
a Nijenhuis perm algebra. -/
theorem isNijenhuisPermAlg_exLn {K : Type*} [Field K] (lam nu : K) :
    IsQuasitriangularPermBialgebra (rightProjPermMul K) (diagRankOneTensor K lam) ∧
      IsDualQuasitriangularPermBialgebra
        (coboundaryComul (rightProjPermMul K) (diagRankOneTensor K lam)) (fstSqBilin K nu) ∧
      IsSymplecticPermAlg (rightProjPermMul K) (fstSqBilin K nu) ∧
      IsNijenhuisPermAlg (rightProjPermMul K)
        (symplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu)) := by
  have hQt : IsQuasitriangularPermBialgebra (rightProjPermMul K) (diagRankOneTensor K lam) := by
    refine ⟨isPermMul_rightProjPermMul K, ?_, ?_⟩
    · simp [isSymmTensor_iff, diagRankOneTensor_def]
    · simp only [isPermYBESolution_iff, permYBETensor_def, diagRankOneTensor_def, map_smul,
        LinearMap.smul_apply, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
        rightProjPermMul_apply, mul_one]; abel
  have hCqt : IsDualQuasitriangularPermBialgebra
      (coboundaryComul (rightProjPermMul K) (diagRankOneTensor K lam)) (fstSqBilin K nu) := by
    refine ⟨hQt.isBialgebra.isCoalgebra, ⟨fun x y ↦ by simp only [fstSqBilin_apply]; ring⟩,
      fun x y z ↦ ?_⟩
    simp only [coPermYBEForm_def, coboundaryComul_rightProjPermMul_diagRankOne, map_add, map_smul,
      TensorProduct.dualDistrib_apply, LinearMap.flip_apply, fstSqBilin_apply, mul_one, mul_zero,
      smul_eq_mul]; ring
  have hSymp : IsSymplecticPermAlg (rightProjPermMul K) (fstSqBilin K nu) :=
    ⟨isPermMul_rightProjPermMul K, hCqt.isSymm, fun x y z ↦ by
      simp only [fstSqBilin_apply, rightProjPermMul_apply]; ring⟩
  exact ⟨hQt, hCqt, hSymp, isNijenhuisPermAlg_symplecticNijenhuisOp hSymp hQt hCqt⟩

/-- Concrete non-vacuity witness for symplectic Nijenhuis operators on `ℚ × ℚ`
(`lam = 1`, `nu = 1`). -/
theorem ex_symplecticNijenhuis_witness :
    let m := rightProjPermMul ℚ; let r := diagRankOneTensor ℚ 1
    let ω := fstSqBilin ℚ 1; let N := symplecticNijenhuisOp r ω
    m ≠ 0 ∧ r ≠ 0 ∧ ω ≠ 0 ∧ N ≠ 0 ∧ N ≠ LinearMap.id ∧
      IsQuasitriangularPermBialgebra m r ∧
      IsDualQuasitriangularPermBialgebra (coboundaryComul m r) ω ∧
      IsSymplecticPermAlg m ω ∧ IsNijenhuisPermAlg m N := by
  intro m r ω N
  have hm : m ≠ 0 := fun h ↦ by
    simpa [m] using congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (1, 0))
  have hr : r ≠ 0 := fun h ↦ by
    simpa [r, diagRankOneTensor_def] using congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
      (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.fst ℚ ℚ ℚ)) h
  have hω : ω ≠ 0 := fun h ↦ by
    simpa [ω] using LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (1, 0)
  have hN0 : N ≠ 0 := fun h ↦ by
    simpa [N, r, ω, -symplecticNijenhuisOp_apply, symplecticNijenhuisOp_diagRankOne_fstSq] using
      congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
  have hNid : N ≠ LinearMap.id := fun h ↦ by
    simpa [N, r, ω, -symplecticNijenhuisOp_apply, symplecticNijenhuisOp_diagRankOne_fstSq] using
      congrArg Prod.snd (LinearMap.congr_fun h (0, 1))
  have hEx := isNijenhuisPermAlg_exLn (K := ℚ) 1 1
  exact ⟨hm, hr, hω, hN0, hNid, hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2⟩

end NijenhuisExampleLn

section CosymplecticAndNijenhuis

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- Cosymplectic obstruction 3-tensor for `(Δ, r)` in `g ⊗[K] (g ⊗[K] g)`:
`r¹_(1) ⊗ r¹_(2) ⊗ r² + r¹_(1) ⊗ r² ⊗ r¹_(2) - r¹_(2) ⊗ r² ⊗ r¹_(1) - r² ⊗ r¹_(2) ⊗ r¹_(1)`.
-/
def cosympTensor (Δ : g →ₗ[K] g ⊗[K] g) (r : g ⊗[K] g) : g ⊗[K] (g ⊗[K] g) :=
  let τ := (TensorProduct.comm K g g).toLinearMap
  let α := (TensorProduct.assoc K g g g).toLinearMap
  α (Δ.rTensor g r) + τ.lTensor g (α (Δ.rTensor g r)) -
    τ.lTensor g (α ((τ ∘ₗ Δ).rTensor g r)) - τ.lTensor g (Δ.lTensor g (τ r))

/-- Definitional unfolding of `cosympTensor`. -/
theorem cosympTensor_def (Δ : g →ₗ[K] g ⊗[K] g) (r : g ⊗[K] g) :
    cosympTensor Δ r =
      (TensorProduct.assoc K g g g).toLinearMap (Δ.rTensor g r) +
        (TensorProduct.comm K g g).toLinearMap.lTensor g
          ((TensorProduct.assoc K g g g).toLinearMap (Δ.rTensor g r)) -
        (TensorProduct.comm K g g).toLinearMap.lTensor g
          ((TensorProduct.assoc K g g g).toLinearMap
            (((TensorProduct.comm K g g).toLinearMap ∘ₗ Δ).rTensor g r)) -
        (TensorProduct.comm K g g).toLinearMap.lTensor g
          (Δ.lTensor g ((TensorProduct.comm K g g).toLinearMap r)) := by rfl

private lemma cosympTensor_add (Δ : g →ₗ[K] g ⊗[K] g) (u v : g ⊗[K] g) :
    cosympTensor Δ (u + v) = cosympTensor Δ u + cosympTensor Δ v := by
  simp only [cosympTensor_def, map_add]; abel

/-- Evaluation of `cosympTensor` against triple dual functionals recovers the symplectic condition
for `(dualMul Δ, dualFormOfTensor r)`. -/
theorem tripleDualEval_cosympTensor (Δ : g →ₗ[K] g ⊗[K] g) (r : g ⊗[K] g)
    (ξ η ζ : Module.Dual K g) :
    TensorProduct.dualDistrib K g (g ⊗[K] g)
        (ξ ⊗ₜ[K] TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ζ)) (cosympTensor Δ r) =
      dualFormOfTensor r (dualMul Δ ξ η) ζ + dualFormOfTensor r (dualMul Δ ξ ζ) η -
        dualFormOfTensor r (dualMul Δ ζ ξ) η - dualFormOfTensor r (dualMul Δ ζ η) ξ := by
  let τ := (TensorProduct.comm K g g).toLinearMap
  let α := (TensorProduct.assoc K g g g).toLinearMap
  let e3 := TensorProduct.dualDistrib K g (g ⊗[K] g)
    (ξ ⊗ₜ[K] TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ζ))
  have hAux (b : g) (w : g ⊗[K] g) :
      e3 (α (w ⊗ₜ[K] b)) + e3 (τ.lTensor g (α (w ⊗ₜ[K] b))) -
          e3 (τ.lTensor g (α ((τ w) ⊗ₜ[K] b))) - e3 (τ.lTensor g (b ⊗ₜ[K] w)) =
        TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) w * ζ b +
          TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] ζ) w * η b -
          TensorProduct.dualDistrib K g g (ζ ⊗ₜ[K] ξ) w * η b -
          TensorProduct.dualDistrib K g g (ζ ⊗ₜ[K] η) w * ξ b := by
    induction w using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [e3, α, τ, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
        TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.dualDistrib_apply]; ring
    | add _ _ hu hv =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      rw [← sub_eq_zero] at hu hv ⊢
      exact eq_zero_of_comb2 hu hv 1 1 (by ring)
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    have hS := hAux b (Δ a)
    simpa only [e3, α, τ, cosympTensor_def, map_sub, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, dualFormOfTensor_apply, TensorProduct.dualDistrib_apply,
      dualMul_apply] using hS
  | add _ _ hu hv =>
    simp only [dualFormOfTensor_apply] at hu hv ⊢
    rw [cosympTensor_add, map_add, hu, hv]; simp only [map_add]; ring

/-- A pair `(Δ, r)` is a *cosymplectic perm coalgebra* if `Δ` is a perm coalgebra
comultiplication, `r` is symmetric, and `cosympTensor Δ r = 0`. -/
def IsCosymplecticPermCoalg (Δ : g →ₗ[K] g ⊗[K] g) (r : g ⊗[K] g) : Prop :=
  IsCoalgebra Δ ∧ IsSymmTensor r ∧ cosympTensor Δ r = 0

/-- Definitional unfolding of `IsCosymplecticPermCoalg`. -/
theorem isCosymplecticPermCoalg_def (Δ : g →ₗ[K] g ⊗[K] g) (r : g ⊗[K] g) :
    IsCosymplecticPermCoalg Δ r =
      (IsCoalgebra Δ ∧ IsSymmTensor r ∧ cosympTensor Δ r = 0) := by rfl

/-- Equivalence characterization of `IsCosymplecticPermCoalg`. -/
@[simp, grind =]
theorem isCosymplecticPermCoalg_iff {Δ : g →ₗ[K] g ⊗[K] g} {r : g ⊗[K] g} :
    IsCosymplecticPermCoalg Δ r ↔ IsCoalgebra Δ ∧ IsSymmTensor r ∧ cosympTensor Δ r = 0 := by rfl

theorem IsCosymplecticPermCoalg.isCoalgebra {Δ : g →ₗ[K] g ⊗[K] g} {r : g ⊗[K] g}
    (h : IsCosymplecticPermCoalg Δ r) : IsCoalgebra Δ := h.1

theorem IsCosymplecticPermCoalg.isSymmTensor {Δ : g →ₗ[K] g ⊗[K] g} {r : g ⊗[K] g}
    (h : IsCosymplecticPermCoalg Δ r) : IsSymmTensor r := h.2.1

theorem IsCosymplecticPermCoalg.cosympTensor_eq_zero {Δ : g →ₗ[K] g ⊗[K] g} {r : g ⊗[K] g}
    (h : IsCosymplecticPermCoalg Δ r) : cosympTensor Δ r = 0 := h.2.2

/-- Duality between cosymplectic perm coalgebras `(Δ, r)` and symplectic perm algebras
`(dualMul Δ, dualFormOfTensor r)` for symmetric `r`. -/
theorem isCosymplecticPermCoalg_iff_dual {Δ : g →ₗ[K] g ⊗[K] g} {r : g ⊗[K] g}
    (hr : IsSymmTensor r) :
    IsCosymplecticPermCoalg Δ r ↔ IsSymplecticPermAlg (dualMul Δ) (dualFormOfTensor r) := by
  rw [isCosymplecticPermCoalg_iff, isSymplecticPermAlg_iff, isCoalgebra_iff_isPermMul_dualMul]
  refine ⟨fun ⟨hm, _, hc⟩ ↦ ⟨hm, isSymm_dualFormOfTensor_of_isSymmTensor hr, fun ξ η ζ ↦ ?_⟩,
    fun ⟨hm, _, hs⟩ ↦ ⟨hm, hr, tensor3_eq_of_tripleDual_eq fun ξ η ζ ↦ ?_⟩⟩
  · have h0 := congrArg (TensorProduct.dualDistrib K g (g ⊗[K] g)
      (ξ ⊗ₜ[K] TensorProduct.dualDistrib K g g (η ⊗ₜ[K] ζ))) hc
    rw [tripleDualEval_cosympTensor, map_zero] at h0
    exact sub_eq_zero.mp (by rw [← h0]; ring)
  · rw [tripleDualEval_cosympTensor, map_zero, hs ξ η ζ]; ring

/-- Every quasitriangular perm bialgebra `(mul, r)` induces a cosymplectic perm coalgebra
`(coboundaryComul mul r, r)`. -/
theorem IsQuasitriangularPermBialgebra.isCosymplecticPermCoalg {mul : g →ₗ[K] g →ₗ[K] g}
    {r : g ⊗[K] g} (h : IsQuasitriangularPermBialgebra mul r) :
    IsCosymplecticPermCoalg (coboundaryComul mul r) r := by
  refine ⟨h.isBialgebra.isCoalgebra, h.isSymmTensor, tensor3_eq_of_tripleDual_eq fun ξ η ζ ↦ ?_⟩
  rw [tripleDualEval_cosympTensor, map_zero]
  let T := tensorSharp r
  have hB (α β γ : Module.Dual K g) :
      dualFormOfTensor r (dualMul (coboundaryComul mul r) α β) γ =
        α (mul (T γ) (T β)) + β (mul (T γ) (T α)) - β (mul (T α) (T γ)) := by
    rw [dualFormOfTensor_eq_apply_tensorSharp, apply_tensorSharp_symm h.isSymmTensor, dualMul_apply,
      dualDistrib_coboundaryComul_symm mul h.isSymmTensor]
  have hO := isOOperator_iff.mp
    ((isPermYBESolution_iff_isOOperator h.isSymmTensor).mp h.isPermYBESolution) ζ η
  have hOξ := congrArg (fun x : g ↦ ξ x) hO
  rw [apply_tensorSharp_symm h.isSymmTensor ξ] at hOξ
  simp only [LinearMap.add_apply, dualAction_apply, LinearMap.sub_apply, rightMul_apply,
    leftMul_apply, map_sub] at hOξ
  have hZ : ξ (mul (T ζ) (T η)) + η (mul (T ζ) (T ξ)) - η (mul (T ξ) (T ζ)) -
      ζ (mul (T ξ) (T η)) = 0 := by rw [hOξ]; ring
  rw [hB ξ η ζ, hB ξ ζ η, hB ζ ξ η, hB ζ η ξ]
  exact eq_zero_of_comb1 hZ 2 (by ring)

/-- If `(Δ, r)` is a cosymplectic perm coalgebra, `(Δ, ω)` is a dual quasitriangular perm
bialgebra, and `(dualCqtMul Δ ω, r)` is a quasitriangular perm bialgebra, then
`cosymplecticNijenhuisOp r ω` makes `Δ` a Nijenhuis perm coalgebra. -/
theorem isNijenhuisPermCoalg_cosymplecticNijenhuisOp {Δ : g →ₗ[K] g ⊗[K] g}
    {ω : g →ₗ[K] g →ₗ[K] K} {r : g ⊗[K] g} (hCsym : IsCosymplecticPermCoalg Δ r)
    (hCqt : IsDualQuasitriangularPermBialgebra Δ ω)
    (hQt : IsQuasitriangularPermBialgebra (dualCqtMul Δ ω) r) :
    IsNijenhuisPermCoalg Δ (cosymplecticNijenhuisOp r ω) := by
  let S := cosymplecticNijenhuisOp r ω
  have hSEq : S = symplecticNijenhuisOp r ω :=
    cosymplecticNijenhuisOp_eq_symplectic hCsym.isSymmTensor hCqt.isSymm
  have hOp := isOOperator_iff.mp
    ((isPermYBESolution_iff_isOOperator hQt.isSymmTensor).mp hQt.isPermYBESolution)
  have hcqt1 := (isCoPermYBESolution_iff_eq_cqt1 Δ hCqt.isSymm).mp hCqt.isCoPermYBESolution
  have hSympDual := (isCosymplecticPermCoalg_iff_dual hCsym.isSymmTensor).mp hCsym
  let T := tensorSharp r; let B := dualFormOfTensor r
  let mω := dualCqtMul Δ ω; let mstar := dualMul Δ
  have hS_eq (u : g) : S u = T (ω u) := by rw [hSEq]; rfl
  have hDual_eq (α : Module.Dual K g) : S.dualMap α = ω (T α) := by
    ext u; rw [LinearMap.dualMap_apply, hS_eq u, hCqt.isSymm.eq (T α) u]
    exact apply_tensorSharp_symm hCsym.isSymmTensor α (ω u)
  have hB_T (α : Module.Dual K g) (u : g) : α (T (ω u)) = B α (ω u) :=
    (apply_tensorSharp_symm hCsym.isSymmTensor α (ω u)).trans
      (dualFormOfTensor_eq_apply_tensorSharp r α (ω u)).symm
  have hB_symm (α β : Module.Dual K g) : B α β = B β α := hSympDual.isSymm.eq α β
  have hmω_pair (α : Module.Dual K g) (u v : g) :
      α (mω u v) = mstar α (ω v) u + mstar α (ω u) v - mstar (ω u) α v := by
    rw [apply_dualCqtMul, flip_eq_of_isSymm hCqt.isSymm]; simp only [mstar, dualMul_apply]
  rw [isNijenhuisPermCoalg_iff_dualMul, isNijenhuisPermAlg_iff, isNijenhuisOp_iff]
  refine ⟨isPermMul_dualMul_of_isCoalgebra hCqt.isCoalgebra, fun ξ η ↦ LinearMap.ext fun x ↦ ?_⟩
  simp only [LinearMap.add_apply]
  have hT1 : mstar (S.dualMap ξ) (S.dualMap η) x = ω (mω (T ξ) (T η)) x := by
    rw [hDual_eq ξ, hDual_eq η]; simp only [mstar, dualMul_apply]; exact (hcqt1 (T ξ) (T η) x).symm
  have hO := congrArg (fun z : g ↦ ω x z) (hOp ξ η)
  change ω x (mω (T ξ) (T η)) = ω x (T (dualAction (rightMul mω - leftMul mω) (T ξ) η +
    dualAction (rightMul mω) (T η) ξ)) at hO
  rw [hCqt.isSymm.eq (mω (T ξ) (T η)) x, hO] at hT1
  have hO_eval :
      ω x (T (dualAction (rightMul mω - leftMul mω) (T ξ) η + dualAction (rightMul mω) (T η) ξ)) =
        η (mω (S x) (T ξ)) - η (mω (T ξ) (S x)) + ξ (mω (S x) (T η)) := by
    dsimp only [T]; rw [apply_tensorSharp_symm hCsym.isSymmTensor (ω x)]
    simp only [LinearMap.add_apply, dualAction_apply, LinearMap.sub_apply, rightMul_apply,
      leftMul_apply, map_sub, hS_eq x]; ring
  rw [hO_eval] at hT1
  have hEval_S (α : Module.Dual K g) : α (S x) = B α (ω x) := by rw [hS_eq x, hB_T]
  have hTermA : η (mω (S x) (T ξ)) =
      B (mstar η (S.dualMap ξ)) (ω x) + B (mstar η (ω (S x))) ξ - B (mstar (ω (S x)) η) ξ := by
    rw [hmω_pair η (S x) (T ξ), hEval_S, ← hDual_eq ξ,
      hB_symm (mstar η (ω (S x))) ξ, hB_symm (mstar (ω (S x)) η) ξ]
    simp only [B, dualFormOfTensor_eq_apply_tensorSharp]; rfl
  have hTermB : η (mω (T ξ) (S x)) =
      B (mstar η (ω (S x))) ξ + B (mstar η (S.dualMap ξ)) (ω x) -
        B (mstar (S.dualMap ξ) η) (ω x) := by
    rw [hmω_pair η (T ξ) (S x), hEval_S, hEval_S, ← hDual_eq ξ, hB_symm (mstar η (ω (S x))) ξ]
    simp only [B, dualFormOfTensor_eq_apply_tensorSharp]; rfl
  have hTermC : ξ (mω (S x) (T η)) =
      B (mstar ξ (S.dualMap η)) (ω x) + B (mstar ξ (ω (S x))) η - B (mstar (ω (S x)) ξ) η := by
    rw [hmω_pair ξ (S x) (T η), hEval_S, ← hDual_eq η,
      hB_symm (mstar ξ (ω (S x))) η, hB_symm (mstar (ω (S x)) ξ) η]
    simp only [B, dualFormOfTensor_eq_apply_tensorSharp]; rfl
  have hT2 : S.dualMap (S.dualMap (mstar ξ η)) x = B (mstar ξ η) (ω (S x)) := by
    rw [LinearMap.dualMap_apply, LinearMap.dualMap_apply, hS_eq (S x), hB_T]
  have hT3 : S.dualMap (mstar (S.dualMap ξ) η) x = B (mstar (S.dualMap ξ) η) (ω x) := by
    rw [LinearMap.dualMap_apply, hEval_S]
  have hT4 : S.dualMap (mstar ξ (S.dualMap η)) x = B (mstar ξ (S.dualMap η)) (ω x) := by
    rw [LinearMap.dualMap_apply, hEval_S]
  have hSymp := sub_eq_zero.mpr (hSympDual.symplectic_eq ξ η (ω (S x)))
  rw [hT1, hTermA, hTermB, hTermC, hT2, hT3, hT4]
  exact eq_of_sub_eq_zero (eq_zero_of_comb1 hSymp 1 (by ring))

end CosymplecticAndNijenhuis

section NijenhuisExampleXc

/-- Explicit multiplication table for `dualCqtMul (exXcComul K) (fstSqBilin K nu)`:
`(x₁, x₂) ·_ω (y₁, y₂) = (ν x₁ y₁, ν (x₁ y₂ + x₂ y₁))`. -/
theorem dualCqtMul_exXcComul (K : Type*) [Field K] (nu : K) (x y : K × K) :
    dualCqtMul (exXcComul K) (fstSqBilin K nu) x y =
      (nu * x.1 * y.1, nu * (x.1 * y.2 + x.2 * y.1)) := by
  simp only [dualCqtMul_apply, exXcComul_apply, map_add, map_smul, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, LinearMap.flip_apply,
    fstSqBilin_apply]
  ext <;> simp <;> ring

/-- For arbitrary `lam, nu : K` over any field `K`,
`(exXcComul K, diagRankOneTensor K lam)` is a cosymplectic perm coalgebra,
`(exXcComul K, fstSqBilin K nu)` is a dual quasitriangular perm bialgebra,
`(dualCqtMul (exXcComul K) (fstSqBilin K nu), diagRankOneTensor K lam)` is a quasitriangular
perm bialgebra, and `cosymplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu)` makes
`exXcComul K` a Nijenhuis perm coalgebra. -/
theorem isNijenhuisPermCoalg_exXc {K : Type*} [Field K] (lam nu : K) :
    IsCosymplecticPermCoalg (exXcComul K) (diagRankOneTensor K lam) ∧
      IsDualQuasitriangularPermBialgebra (exXcComul K) (fstSqBilin K nu) ∧
      IsQuasitriangularPermBialgebra
        (dualCqtMul (exXcComul K) (fstSqBilin K nu)) (diagRankOneTensor K lam) ∧
      IsNijenhuisPermCoalg (exXcComul K)
        (cosymplecticNijenhuisOp (diagRankOneTensor K lam) (fstSqBilin K nu)) := by
  have hCo : IsCoalgebra (exXcComul K) := by
    rw [isCoalgebra_iff]
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩ <;> simp [exXcComul_apply]
  have hSymmR : IsSymmTensor (diagRankOneTensor K lam) := by
    simp [isSymmTensor_iff, diagRankOneTensor_def]
  have hCsym : IsCosymplecticPermCoalg (exXcComul K) (diagRankOneTensor K lam) := by
    refine ⟨hCo, hSymmR, ?_⟩
    simp only [cosympTensor_def, diagRankOneTensor_def, map_smul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, exXcComul_apply, one_smul, zero_smul, add_zero,
      TensorProduct.assoc_tmul]; abel
  have hCqt : IsDualQuasitriangularPermBialgebra (exXcComul K) (fstSqBilin K nu) := by
    refine ⟨hCo, ⟨fun x y ↦ by simp only [fstSqBilin_apply]; ring⟩, fun x y z ↦ ?_⟩
    simp only [coPermYBEForm_def, exXcComul_apply, map_add, map_smul,
      TensorProduct.dualDistrib_apply, LinearMap.flip_apply, fstSqBilin_apply, mul_one, mul_zero,
      smul_eq_mul]; ring
  have hQt : IsQuasitriangularPermBialgebra
      (dualCqtMul (exXcComul K) (fstSqBilin K nu)) (diagRankOneTensor K lam) := by
    refine ⟨hCqt.isBialgebra.isPermMul, hSymmR, ?_⟩
    have hnu : (nu, (0 : K)) = nu • ((1 : K), (0 : K)) := by ext <;> simp
    simp only [isPermYBESolution_iff, permYBETensor_def, diagRankOneTensor_def, map_smul,
      LinearMap.smul_apply, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul,
      dualCqtMul_exXcComul, mul_one, mul_zero, add_zero, hnu, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]; abel
  exact ⟨hCsym, hCqt, hQt, isNijenhuisPermCoalg_cosymplecticNijenhuisOp hCsym hCqt hQt⟩

/-- Concrete non-vacuity witness for cosymplectic Nijenhuis operators on `ℚ × ℚ`
(`lam = 1`, `nu = 1`). -/
theorem ex_cosymplecticNijenhuis_witness :
    let Δ := exXcComul ℚ; let ω := fstSqBilin ℚ 1
    let m := dualCqtMul Δ ω; let r := diagRankOneTensor ℚ 1
    let S := cosymplecticNijenhuisOp r ω
    Δ ≠ 0 ∧ ω ≠ 0 ∧ m ≠ 0 ∧ r ≠ 0 ∧ S ≠ 0 ∧ S ≠ LinearMap.id ∧
      IsCosymplecticPermCoalg Δ r ∧ IsDualQuasitriangularPermBialgebra Δ ω ∧
      IsQuasitriangularPermBialgebra m r ∧ IsNijenhuisPermCoalg Δ S := by
  intro Δ ω m r S
  have hΔ : Δ ≠ 0 := fun h ↦ by
    simpa [Δ] using congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
      (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.fst ℚ ℚ ℚ)) (LinearMap.congr_fun h (1, 0))
  have hω : ω ≠ 0 := fun h ↦ by
    simpa [ω] using LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (1, 0)
  have hm : m ≠ 0 := fun h ↦ by
    simpa [m, Δ, ω, dualCqtMul_exXcComul] using
      congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (1, 0))
  have hr : r ≠ 0 := fun h ↦ by
    simpa [r, diagRankOneTensor_def] using congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
      (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.fst ℚ ℚ ℚ)) h
  have hS0 : S ≠ 0 := fun h ↦ by
    simpa [S, r, ω, -cosymplecticNijenhuisOp_apply, cosymplecticNijenhuisOp_diagRankOne_fstSq]
      using congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
  have hSid : S ≠ LinearMap.id := fun h ↦ by
    simpa [S, r, ω, -cosymplecticNijenhuisOp_apply, cosymplecticNijenhuisOp_diagRankOne_fstSq]
      using congrArg Prod.snd (LinearMap.congr_fun h (0, 1))
  have hEx := isNijenhuisPermCoalg_exXc (K := ℚ) 1 1
  exact ⟨hΔ, hω, hm, hr, hS0, hSid, hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2⟩

end NijenhuisExampleXc

end Papers.arxiv_2410_07496

end
