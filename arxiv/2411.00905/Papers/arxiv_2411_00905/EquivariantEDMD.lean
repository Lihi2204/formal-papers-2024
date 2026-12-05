module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Harder, Feliks Nüske, Friedrich M.
   Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, "Group-Convolutional Extended
   Dynamic Mode Decomposition", arXiv:2411.00905v2, https://arxiv.org/abs/2411.00905, DOI:
   https://doi.org/10.1016/j.physd.2025.134725. Original paper copyright (c) 2024-2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2411_00905.OrbitsAndEquivariance

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Koopman Operator, Extended Dynamic Mode Decomposition, and Equivariant EDMD Optimality

Formalization of the Koopman-operator and Extended Dynamic Mode Decomposition (EDMD) framework in
Section 2 (`\label{sec:preliminaries}`) and the group-equivariant EDMD optimality theory,
generating observables, and periodic Convolutional Neural Network (CNN) observable constructions in
Section 3 (`\label{sec:equivariance-edmd}` and `\label{sec:experiments}`) of Harder, Nüske,
Philipp, Schaller, Worthmann, and Peitz, *Group-Convolutional Extended Dynamic Mode Decomposition*
(`arXiv:2411.00905v2`).

## Main declarations

1. **Koopman operators and equivariance**: `koopmanScalar`,
   `koopmanScalarLinearMap`, `koopmanVec`, `obsLeftAct`,
   `obsLeftMulAction`, and `koopmanScalar_obsLeftAct`.
2. **EDMD operator on the observable span and Koopman eigenfunction surrogates**:
   `edmdApprox`, `edmdApprox_eq_vecMul_dotProduct`,
   `edmdApprox_of_vecMul_eq_smul`, `edmdApprox_of_convKernelAct_transposeKernel`,
   and `edmdSpanEndo`.
3. **EDMD least-squares loss, Hilbert-space Galerkin projection, existence, and uniqueness**:
   `edmdLoss`, `edmdLoss_nonneg`, `integrable_edmdPointwiseLoss`,
   `edmdLoss_eq_integral_euclideanNorm_sq`, `IsEDMDMatrix`,
   `edmdLoss_eq_sum_norm_toLp_sq`, `exists_isEDMDMatrix`, and
   `isEDMDMatrix_unique_of_linearIndependent_toLp`.
4. **Equivariant EDMD optimality and convolutional EDMD**:
   `forall_measurePreserving_smul_iff_measure_smul_eq`,
   `exists_equivariant_edmdLoss_le`, `exists_equivariant_isEDMDMatrix`,
   `isEquivariantMatrix_of_unique_isEDMDMatrix`,
   `isEquivariantMatrix_of_isEDMDMatrix_of_linearIndependent_toLp`,
   `edmdLoss_fromConvKernel_eq_convKernelAct`, and
   `exists_convKernel_isEDMDMatrix`.
5. **Generating observables, periodic shifts, and `1 × 1` CNN observables**:
   `prodRightMulAction`, `isFreeRightAction_prodRight`,
   `prodOneTransversal`, `isOrbitRepSet_prodOneTransversal`,
   `generatedObservable`, `generatedObservable_equivariant`,
   `memLp_generatedObservable`, `extractGeneratingObservable`,
   `periodicShiftMulAction`, `cubicGenObs`,
   `generatedObservable_cubicGenObs_apply`, `periodicGrid2DMulAction`,
   `cnn1x1GenObs`, `generatedObservable_cnn1x1GenObs_equivariant`, and
   `exists_unique_equivariant_isEDMDMatrix_perm_fin3`.

## Source correspondence

- `convolutional_edmd.tex` (`arXiv:2411.00905v2`):
  - `\label{sec:preliminaries}` & `\label{eq:edmd-loss}`: `koopmanScalar`,
    `koopmanVec`, `edmdApprox`, `edmdSpanEndo`, `edmdLoss`,
    `edmdLoss_nonneg`, `integrable_edmdPointwiseLoss`,
    `edmdLoss_eq_integral_euclideanNorm_sq`, `IsEDMDMatrix`,
    `exists_isEDMDMatrix`, `isEDMDMatrix_unique_of_linearIndependent_toLp`.
  - `\label{sec:equivariance-edmd}`, `\label{ass:group-action}`,
    `\label{ass:equivariance-observable}`, `\label{ass:equivariance-dynamics}`,
    `\label{ass:invariance-density}`, & `\label{thr:convolution}`: `obsLeftAct`,
    `obsLeftMulAction`, `koopmanScalar_obsLeftAct`,
    `forall_measurePreserving_smul_iff_measure_smul_eq`,
    `exists_equivariant_edmdLoss_le`, `exists_equivariant_isEDMDMatrix`,
    `isEquivariantMatrix_of_unique_isEDMDMatrix`,
    `isEquivariantMatrix_of_isEDMDMatrix_of_linearIndependent_toLp`,
    `edmdLoss_fromConvKernel_eq_convKernelAct`,
    `exists_convKernel_isEDMDMatrix`.
  - `\label{ex:generating-observable}` & `\label{sec:experiments}`:
    `prodRightMulAction`, `isFreeRightAction_prodRight`,
    `prodOneTransversal`, `isOrbitRepSet_prodOneTransversal`,
    `generatedObservable`, `generatedObservable_equivariant`,
    `memLp_generatedObservable`, `extractGeneratingObservable`,
    `periodicShiftMulAction`, `cubicGenObs`,
    `generatedObservable_cubicGenObs_apply`, `periodicGrid2DMulAction`,
    `cnn1x1GenObs`, `generatedObservable_cnn1x1GenObs_equivariant`.

-/

@[expose] public section

open scoped BigOperators Matrix Pointwise ENNReal

namespace Papers.arxiv_2411_00905

/-! ### 1. Koopman operators and symmetry equivariance -/

section KoopmanOperator
/-- Scalar Koopman composition operator `(𝒦 f)(y) = f(Φ(y))` associated with `Φ : Y → Y`. -/
def koopmanScalar {Y R : Type*} (Φ : Y → Y) (f : Y → R) : Y → R := f ∘ Φ

theorem koopmanScalar_def {Y R : Type*} (Φ : Y → Y) (f : Y → R) : koopmanScalar Φ f = f ∘ Φ := rfl
@[simp, grind =] theorem koopmanScalar_apply {Y R : Type*} (Φ : Y → Y) (f : Y → R) (y : Y) :
    koopmanScalar Φ f y = f (Φ y) := rfl
@[simp] theorem koopmanScalar_id {Y R : Type*} (f : Y → R) : koopmanScalar id f = f := rfl

/-- Composition contravariance of the scalar Koopman operator. -/
theorem koopmanScalar_comp {Y R : Type*} (Φ Ψ : Y → Y) (f : Y → R) :
    koopmanScalar (Ψ ∘ Φ) f = koopmanScalar Φ (koopmanScalar Ψ f) := rfl

@[simp] theorem koopmanScalar_zero {Y R : Type*} [Zero R] (Φ : Y → Y) :
    koopmanScalar Φ (0 : Y → R) = 0 := rfl
@[simp] theorem koopmanScalar_add {Y R : Type*} [Add R] (Φ : Y → Y) (f g : Y → R) :
    koopmanScalar Φ (f + g) = koopmanScalar Φ f + koopmanScalar Φ g := rfl
@[simp] theorem koopmanScalar_neg {Y R : Type*} [Neg R] (Φ : Y → Y) (f : Y → R) :
    koopmanScalar Φ (-f) = -koopmanScalar Φ f := rfl
@[simp] theorem koopmanScalar_sub {Y R : Type*} [Sub R] (Φ : Y → Y) (f g : Y → R) :
    koopmanScalar Φ (f - g) = koopmanScalar Φ f - koopmanScalar Φ g := rfl
@[simp] theorem koopmanScalar_smul {Y M R : Type*} [SMul M R] (Φ : Y → Y) (c : M) (f : Y → R) :
    koopmanScalar Φ (c • f) = c • koopmanScalar Φ f := rfl
@[simp] theorem koopmanScalar_mul {Y R : Type*} [Mul R] (Φ : Y → Y) (f g : Y → R) :
    koopmanScalar Φ (f * g) = koopmanScalar Φ f * koopmanScalar Φ g := rfl

/-- Bundled `R`-linear Koopman operator `(Y → M) →ₗ[R] (Y → M)` associated with `Φ : Y → Y`. -/
def koopmanScalarLinearMap (R : Type*) {Y M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (Φ : Y → Y) : (Y → M) →ₗ[R] (Y → M) :=
  { toFun := koopmanScalar Φ, map_add' := koopmanScalar_add Φ, map_smul' := koopmanScalar_smul Φ }

theorem koopmanScalarLinearMap_def (R : Type*) {Y M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (Φ : Y → Y) :
    (koopmanScalarLinearMap R Φ : (Y → M) → (Y → M)) = koopmanScalar Φ := rfl
@[simp, grind =] theorem koopmanScalarLinearMap_apply (R : Type*) {Y M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (Φ : Y → Y) (f : Y → M) :
    koopmanScalarLinearMap R Φ f = koopmanScalar Φ f := rfl

/-- Vector-valued Koopman composition operator `(𝒦 ψ)(y) = ψ(Φ(y))` on dictionaries `Y → O → R`. -/
def koopmanVec {Y O R : Type*} (Φ : Y → Y) (ψ : Y → O → R) : Y → O → R := fun y ↦ ψ (Φ y)

theorem koopmanVec_def {Y O R : Type*} (Φ : Y → Y) (ψ : Y → O → R) :
    koopmanVec Φ ψ = fun y ↦ ψ (Φ y) := rfl
@[simp, grind =] theorem koopmanVec_apply {Y O R : Type*} (Φ : Y → Y) (ψ : Y → O → R) (y : Y) :
    koopmanVec Φ ψ y = ψ (Φ y) := rfl
@[simp] theorem koopmanVec_id {Y O R : Type*} (ψ : Y → O → R) : koopmanVec id ψ = ψ := rfl
@[simp] theorem koopmanVec_zero {Y O R : Type*} [Zero R] (Φ : Y → Y) :
    koopmanVec Φ (0 : Y → O → R) = 0 := rfl
@[simp] theorem koopmanVec_add {Y O R : Type*} [Add R] (Φ : Y → Y) (ψ₁ ψ₂ : Y → O → R) :
    koopmanVec Φ (ψ₁ + ψ₂) = koopmanVec Φ ψ₁ + koopmanVec Φ ψ₂ := rfl
@[simp] theorem koopmanVec_sub {Y O R : Type*} [Sub R] (Φ : Y → Y) (ψ₁ ψ₂ : Y → O → R) :
    koopmanVec Φ (ψ₁ - ψ₂) = koopmanVec Φ ψ₁ - koopmanVec Φ ψ₂ := rfl
@[simp] theorem koopmanVec_smul {Y O M R : Type*} [SMul M R] (Φ : Y → Y) (c : M)
    (ψ : Y → O → R) : koopmanVec Φ (c • ψ) = c • koopmanVec Φ ψ := rfl

/-- Coordinatewise agreement between `koopmanVec` and `koopmanScalar`. -/
theorem koopmanVec_coord {Y O R : Type*} (Φ : Y → Y) (ψ : Y → O → R) (o : O) :
    (fun y ↦ koopmanVec Φ ψ y o) = koopmanScalar Φ (fun y ↦ ψ y o) := rfl

/-- Composition contravariance of the vector-valued Koopman operator. -/
theorem koopmanVec_comp {Y O R : Type*} (Φ Ψ : Y → Y) (ψ : Y → O → R) :
    koopmanVec (Ψ ∘ Φ) ψ = koopmanVec Φ (koopmanVec Ψ ψ) := rfl

/-- Taking the dot product of `c : O → R` with `koopmanVec Φ ψ` commutes with `koopmanScalar Φ`:
`𝒦(cᵀ ψ) = cᵀ (𝒦 ψ)`. -/
theorem koopmanVec_dotProduct {Y O R : Type*} [Fintype O] [Semiring R]
    (Φ : Y → Y) (ψ : Y → O → R) (c : O → R) :
    (fun y ↦ c ⬝ᵥ koopmanVec Φ ψ y) = koopmanScalar Φ (fun y ↦ c ⬝ᵥ ψ y) := rfl

/-- Induced left group action `(g · f)(y) := f(g⁻¹ • y)` on scalar observables `Y → R`. -/
def obsLeftAct {G Y R : Type*} [Group G] [MulAction G Y] (g : G) (f : Y → R) : Y → R :=
  fun y ↦ f (g⁻¹ • y)

theorem obsLeftAct_def {G Y R : Type*} [Group G] [MulAction G Y] (g : G) (f : Y → R) :
    obsLeftAct g f = fun y ↦ f (g⁻¹ • y) := rfl
@[simp, grind =] theorem obsLeftAct_apply {G Y R : Type*} [Group G] [MulAction G Y]
    (g : G) (f : Y → R) (y : Y) : obsLeftAct g f y = f (g⁻¹ • y) := rfl
@[simp, grind =] theorem obsLeftAct_one {G Y R : Type*} [Group G] [MulAction G Y] (f : Y → R) :
    obsLeftAct (1 : G) f = f := by ext y; simp
@[simp, grind =] theorem obsLeftAct_mul {G Y R : Type*} [Group G] [MulAction G Y]
    (g h : G) (f : Y → R) : obsLeftAct (g * h) f = obsLeftAct g (obsLeftAct h f) := by
  ext y; simp [mul_inv_rev, mul_smul]

/-- Bundled `MulAction G (Y → R)` structure for `obsLeftAct`. -/
@[instance_reducible]
def obsLeftMulAction {G Y R : Type*} [Group G] [MulAction G Y] : MulAction G (Y → R) :=
  { smul := obsLeftAct, one_smul := obsLeftAct_one, mul_smul := obsLeftAct_mul }

/-- Equivariance of the dynamical system `Φ(g • y) = g • Φ(y)` implies equivariance of the scalar
Koopman operator `𝒦(g · f) = g · (𝒦 f)` with respect to `obsLeftAct`. -/
theorem koopmanScalar_obsLeftAct {G Y R : Type*} [Group G] [MulAction G Y]
    {Φ : Y → Y} (hΦ : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y) (g : G) (f : Y → R) :
    koopmanScalar Φ (obsLeftAct g f) = obsLeftAct g (koopmanScalar Φ f) := by
  ext y; simp [hΦ g⁻¹ y]

/-- Under observable equivariance `ψ (g • y) o = ψ y (rightAct g o)`, acting on the `o`-th
observable via `obsLeftAct g` shifts the index by `g⁻¹` (`invInducedMap g (ψ y) o`). -/
theorem obsLeftAct_observable_eq_invInducedMap {G Y O R : Type*} [Group G] [MulAction G Y]
    [MulAction Gᵐᵒᵖ O] {ψ : Y → O → R}
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (g : G) (o : O) (y : Y) :
    obsLeftAct g (fun z ↦ ψ z o) y = invInducedMap g (ψ y) o := by simp [hψ_eq g⁻¹ o y]
end KoopmanOperator

/-! ### 2. EDMD operator on the observable span and eigenfunction approximations -/

section EDMDOperator
/-- Finite-dimensional EDMD surrogate `(𝒦_EDMD (cᵀ ψ))(y) := cᵀ K ψ(y)` evaluated on coefficient
vector `c : O → R`. -/
def edmdApprox {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (K : Matrix O O R) (c : O → R) : Y → R := fun y ↦ c ⬝ᵥ (K *ᵥ ψ y)

theorem edmdApprox_def {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (K : Matrix O O R) (c : O → R) :
    edmdApprox ψ K c = fun y ↦ c ⬝ᵥ (K *ᵥ ψ y) := rfl
@[simp, grind =] theorem edmdApprox_apply {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (K : Matrix O O R) (c : O → R) (y : Y) :
    edmdApprox ψ K c y = c ⬝ᵥ (K *ᵥ ψ y) := rfl
@[simp] theorem edmdApprox_zero_matrix {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (c : O → R) : edmdApprox ψ (0 : Matrix O O R) c = 0 := by ext y; simp
@[simp] theorem edmdApprox_zero_coeff {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (K : Matrix O O R) : edmdApprox ψ K (0 : O → R) = 0 := by ext y; simp
@[simp] theorem edmdApprox_one {Y O R : Type*} [Fintype O] [DecidableEq O] [Semiring R]
    (ψ : Y → O → R) (c : O → R) :
    edmdApprox ψ (1 : Matrix O O R) c = fun y ↦ c ⬝ᵥ ψ y := by ext y; simp

/-- Rewriting `edmdApprox ψ K c y` as `(cᵀ K) ψ(y)` via `Matrix.vecMul`. -/
theorem edmdApprox_eq_vecMul_dotProduct {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (K : Matrix O O R) (c : O → R) (y : Y) :
    edmdApprox ψ K c y = Matrix.vecMul c K ⬝ᵥ ψ y := Matrix.dotProduct_mulVec c K (ψ y)

/-- Composition of `edmdApprox` reverses matrix multiplication order:
`edmdApprox ψ (K₁ * K₂) c = edmdApprox ψ K₂ (Matrix.vecMul c K₁)`. -/
theorem edmdApprox_mul {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) (K₁ K₂ : Matrix O O R) (c : O → R) :
    edmdApprox ψ (K₁ * K₂) c = edmdApprox ψ K₂ (Matrix.vecMul c K₁) := by
  ext y; simp [edmdApprox_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

/-- If `v` is a left eigenvector of `K` with eigenvalue `μ` (`vᵀ K = μ • vᵀ`), then the EDMD
operator scales `f(y) = vᵀ ψ(y)` by `μ`: `edmdApprox ψ K v = μ • (vᵀ ψ)`. -/
theorem edmdApprox_of_vecMul_eq_smul {Y O R : Type*} [Fintype O] [Semiring R]
    (ψ : Y → O → R) {K : Matrix O O R} {v : O → R} {μ : R} (hv : Matrix.vecMul v K = μ • v) :
    edmdApprox ψ K v = μ • fun y ↦ v ⬝ᵥ ψ y := by
  ext y; rw [edmdApprox_eq_vecMul_dotProduct, hv, smul_dotProduct]; rfl

/-- For a `G`-equivariant matrix `K`, any convolution eigenpair of `transposeKernel` produces an
EDMD eigenfunction surrogate `edmdApprox ψ K v = μ • (vᵀ ψ)`. -/
theorem edmdApprox_of_convKernelAct_transposeKernel {G Y O R : Type*} [Group G]
    [MulAction Gᵐᵒᵖ O] [Fintype G] [Fintype O] [CommSemiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (ψ : Y → O → R)
    {K : Matrix O O R} (hK : IsEquivariantMatrix G K) {v : O → R} {μ : R}
    (hconv : convKernelAct (transposeKernel (toConvKernel hS K)) (hS.vecOrbitEquiv R hfree v) =
      μ • hS.vecOrbitEquiv R hfree v) :
    edmdApprox ψ K v = μ • fun y ↦ v ⬝ᵥ ψ y :=
  edmdApprox_of_vecMul_eq_smul ψ
    ((leftEigenpair_iff_convKernelAct_transposeKernel hfree hS hK).mpr hconv)

/-- Every linear combination `fun y ↦ c ⬝ᵥ ψ y` lies in the span of `{ψ_o : o ∈ O}`. -/
theorem mem_span_dotProduct_obs {Y O : Type*} [Fintype O] (ψ : Y → O → ℂ) (c : O → ℂ) :
    (fun y ↦ c ⬝ᵥ ψ y) ∈ Submodule.span ℂ (Set.range fun o y ↦ ψ y o) := by
  have heq : (fun y ↦ c ⬝ᵥ ψ y) = ∑ o : O, c o • (fun y ↦ ψ y o) := by
    ext y; simp [dotProduct, Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun o _ ↦ Submodule.smul_mem _ (c o) (Submodule.subset_span ⟨o, rfl⟩)

/-- Every EDMD approximation `edmdApprox ψ K c` lies in the span of `{ψ_o : o ∈ O}`. -/
theorem mem_span_edmdApprox {Y O : Type*} [Fintype O] (ψ : Y → O → ℂ)
    (K : Matrix O O ℂ) (c : O → ℂ) :
    edmdApprox ψ K c ∈ Submodule.span ℂ (Set.range fun o y ↦ ψ y o) := by
  rw [funext (edmdApprox_eq_vecMul_dotProduct ψ K c)]
  exact mem_span_dotProduct_obs ψ (Matrix.vecMul c K)

/-- Well-defined `ℂ`-linear EDMD operator `𝒦_EDMD` on `Submodule.span ℂ (Set.range fun o y ↦ ψ y o)`
when the dictionary functions `o ↦ (fun y ↦ ψ y o)` are `ℂ`-linearly independent, sending
`cᵀ ψ` to `cᵀ K ψ`. -/
noncomputable def edmdSpanEndo {Y O : Type*} [Fintype O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) (K : Matrix O O ℂ) :
    Submodule.span ℂ (Set.range fun o y ↦ ψ y o) →ₗ[ℂ]
      Submodule.span ℂ (Set.range fun o y ↦ ψ y o) :=
  (Module.Basis.span hlin).constr ℂ fun o : O ↦
    ⟨fun y ↦ (K *ᵥ ψ y) o, mem_span_dotProduct_obs ψ (K o)⟩

theorem edmdSpanEndo_def {Y O : Type*} [Fintype O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) (K : Matrix O O ℂ) :
    edmdSpanEndo hlin K = (Module.Basis.span hlin).constr ℂ fun o : O ↦
      ⟨fun y ↦ (K *ᵥ ψ y) o, mem_span_dotProduct_obs ψ (K o)⟩ := rfl

private lemma edmdSpanEndo_span_apply {Y O : Type*} [Fintype O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) (K : Matrix O O ℂ) (o : O) :
    edmdSpanEndo hlin K (Module.Basis.span hlin o) =
      ⟨fun y ↦ (K *ᵥ ψ y) o, mem_span_dotProduct_obs ψ (K o)⟩ :=
  Module.Basis.constr_basis (Module.Basis.span hlin) ℂ _ o

@[simp, grind =] theorem edmdSpanEndo_apply_dotProduct {Y O : Type*} [Fintype O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) (K : Matrix O O ℂ) (c : O → ℂ)
    (hc : (fun y ↦ c ⬝ᵥ ψ y) ∈ Submodule.span ℂ (Set.range fun o y ↦ ψ y o)) :
    edmdSpanEndo hlin K ⟨fun y ↦ c ⬝ᵥ ψ y, hc⟩ =
      ⟨edmdApprox ψ K c, mem_span_edmdApprox ψ K c⟩ := by
  let b := Module.Basis.span hlin
  have hdecomp : (⟨fun y ↦ c ⬝ᵥ ψ y, hc⟩ : Submodule.span ℂ (Set.range fun o y ↦ ψ y o)) =
      ∑ o : O, c o • b o := by apply Subtype.ext; ext y; simp [b, dotProduct, Finset.sum_apply]
  rw [hdecomp, map_sum]; simp only [map_smul, b, edmdSpanEndo_span_apply]
  apply Subtype.ext; ext y; simp [Finset.sum_apply, edmdApprox_apply, dotProduct]

/-- Action of `edmdSpanEndo hlin K` on each basis observable `ψ_o`. -/
theorem edmdSpanEndo_apply_basis {Y O : Type*} [Fintype O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) (K : Matrix O O ℂ) (o : O) :
    (edmdSpanEndo hlin K ⟨fun y ↦ ψ y o, Submodule.subset_span ⟨o, rfl⟩⟩).1 =
      fun y ↦ (K *ᵥ ψ y) o := by
  have hb : (⟨fun y ↦ ψ y o, Submodule.subset_span ⟨o, rfl⟩⟩ :
      Submodule.span ℂ (Set.range fun o' y ↦ ψ y o')) = Module.Basis.span hlin o := by
    simp [Module.Basis.span_apply]
  rw [hb, edmdSpanEndo_span_apply]

@[simp] theorem edmdSpanEndo_zero {Y O : Type*} [Fintype O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) : edmdSpanEndo hlin (0 : Matrix O O ℂ) = 0 := by
  apply (Module.Basis.span hlin).ext; intro o
  rw [edmdSpanEndo_span_apply]; apply Subtype.ext; ext y; simp

@[simp] theorem edmdSpanEndo_one {Y O : Type*} [Fintype O] [DecidableEq O] {ψ : Y → O → ℂ}
    (hlin : LinearIndependent ℂ (fun o y ↦ ψ y o)) :
    edmdSpanEndo hlin (1 : Matrix O O ℂ) = LinearMap.id := by
  apply (Module.Basis.span hlin).ext; intro o
  rw [edmdSpanEndo_span_apply]; apply Subtype.ext; ext y; simp
end EDMDOperator

/-! ### 3. EDMD least-squares loss, Galerkin projection, existence, and uniqueness -/

section EDMDLoss
/-- Population EDMD least-squares loss `𝔼_{y ~ P}[‖K ψ(y) - 𝒦 ψ(y)‖₂²]` associated with measure
`P`, dynamics `Φ : Y → Y`, dictionary `ψ : Y → O → ℂ`, and matrix `K : Matrix O O ℂ`. -/
noncomputable def edmdLoss {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (K : Matrix O O ℂ) : ℝ :=
  ∫ y, (∑ o : O, ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2) ∂P

theorem edmdLoss_def {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (K : Matrix O O ℂ) :
    edmdLoss P Φ ψ K = ∫ y, (∑ o : O, ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2) ∂P := rfl

/-- The EDMD loss is always non-negative. -/
theorem edmdLoss_nonneg {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (K : Matrix O O ℂ) :
    0 ≤ edmdLoss P Φ ψ K :=
  MeasureTheory.integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expressing `edmdLoss` as the Bochner integral of the squared Euclidean `L²` norm
`‖WithLp.toLp 2 (K *ᵥ ψ y - koopmanVec Φ ψ y)‖ ^ 2`. -/
theorem edmdLoss_eq_integral_euclideanNorm_sq {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (K : Matrix O O ℂ) :
    edmdLoss P Φ ψ K = ∫ y, ‖WithLp.toLp 2 (K *ᵥ ψ y - koopmanVec Φ ψ y)‖ ^ 2 ∂P := by
  rw [edmdLoss_def]; congr 1 with y
  simpa [koopmanVec_apply] using (PiLp.norm_sq_eq_of_L2 (fun _ : O ↦ ℂ)
    (WithLp.toLp 2 (K *ᵥ ψ y - koopmanVec Φ ψ y))).symm

private lemma memLp_mulVec_coord {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P) (K : Matrix O O ℂ) (o : O) :
    MeasureTheory.MemLp (fun y ↦ (K *ᵥ ψ y) o) 2 P :=
  MeasureTheory.memLp_finsetSum Finset.univ fun o' _ ↦ (hψ o').const_mul (K o o')

private lemma integrable_edmdCoordLoss {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) (K : Matrix O O ℂ) (o : O) :
    MeasureTheory.Integrable (fun y ↦ ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2) P := by
  simpa using ((memLp_mulVec_coord hψ K o).sub (hKψ o)).integrable_norm_pow two_ne_zero

/-- The pointwise EDMD loss `y ↦ ∑ o : O, ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2` is `P`-integrable
whenever `ψ_o` and `ψ_o ∘ Φ` belong to `L²(P)` for every `o : O` (requiring no extra measurability
assumption on `Φ`). -/
theorem integrable_edmdPointwiseLoss {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) (K : Matrix O O ℂ) :
    MeasureTheory.Integrable (fun y ↦ ∑ o : O, ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2) P :=
  MeasureTheory.integrable_finsetSum Finset.univ fun o _ ↦ integrable_edmdCoordLoss hψ hKψ K o

/-- Coordinatewise decomposition of `edmdLoss` as a finite sum of `L²` coordinate integrals. -/
theorem edmdLoss_eq_sum_integral {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) (K : Matrix O O ℂ) :
    edmdLoss P Φ ψ K = ∑ o : O, ∫ y, ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2 ∂P :=
  MeasureTheory.integral_finsetSum Finset.univ fun o _ ↦ integrable_edmdCoordLoss hψ hKψ K o

/-- A matrix `K : Matrix O O ℂ` is an **optimal EDMD matrix** (`K ∈ argmin edmdLoss P Φ ψ`) if it
minimizes `edmdLoss P Φ ψ` over all `O × O` complex matrices. -/
def IsEDMDMatrix {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (K : Matrix O O ℂ) : Prop :=
  ∀ K' : Matrix O O ℂ, edmdLoss P Φ ψ K ≤ edmdLoss P Φ ψ K'

theorem isEDMDMatrix_def {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (K : Matrix O O ℂ) :
    IsEDMDMatrix P Φ ψ K ↔ ∀ K' : Matrix O O ℂ, edmdLoss P Φ ψ K ≤ edmdLoss P Φ ψ K' := Iff.rfl
@[simp, grind =] theorem isEDMDMatrix_iff {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ} {K : Matrix O O ℂ} :
    IsEDMDMatrix P Φ ψ K ↔ ∀ K' : Matrix O O ℂ, edmdLoss P Φ ψ K ≤ edmdLoss P Φ ψ K' := Iff.rfl

/-- Any two optimal EDMD matrices achieve the same minimal EDMD loss. -/
theorem IsEDMDMatrix.edmdLoss_eq {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ} {K₁ K₂ : Matrix O O ℂ}
    (h₁ : IsEDMDMatrix P Φ ψ K₁) (h₂ : IsEDMDMatrix P Φ ψ K₂) :
    edmdLoss P Φ ψ K₁ = edmdLoss P Φ ψ K₂ := le_antisymm (h₁ K₂) (h₂ K₁)

private lemma integral_norm_sq_eq_lp_norm_sq {Y : Type*} [MeasurableSpace Y]
    {P : MeasureTheory.Measure Y} (u : MeasureTheory.Lp ℂ 2 P) : (∫ y, ‖u y‖ ^ 2 ∂P) = ‖u‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := norm_sq_eq_re_inner u
  have h2 : RCLike.re (inner ℂ u u) = ∫ y, RCLike.re (inner ℂ (u y) (u y)) ∂P := by
    rw [MeasureTheory.L2.inner_def]
    exact ((@RCLike.reCLM ℂ _).integral_comp_comm (MeasureTheory.L2.integrable_inner u u)).symm
  rw [h1, h2]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_sq_eq_re_inner _)

/-- Exact Hilbert-space expression for `edmdLoss` in `MeasureTheory.Lp ℂ 2 P`. -/
theorem edmdLoss_eq_sum_norm_toLp_sq {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) (K : Matrix O O ℂ) :
    edmdLoss P Φ ψ K = ∑ o : O, ‖(hKψ o).toLp (fun y ↦ ψ (Φ y) o) -
      ∑ o' : O, K o o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2 := by
  rw [edmdLoss_eq_sum_integral hψ hKψ K]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  let u : MeasureTheory.Lp ℂ 2 P :=
    (∑ o' : O, K o o' • (hψ o').toLp (fun y ↦ ψ y o')) - (hKψ o).toLp (fun y ↦ ψ (Φ y) o)
  have hall : ∀ᵐ y ∂P, ∀ o' : O,
      (K o o' • (hψ o').toLp (fun y ↦ ψ y o')) y = K o o' * ψ y o' := by
    rw [Filter.eventually_all]; intro o'
    filter_upwards [MeasureTheory.Lp.coeFn_smul (K o o') ((hψ o').toLp (fun y ↦ ψ y o')),
      (hψ o').coeFn_toLp] with y hsmul hto
    rw [hsmul, Pi.smul_apply, hto, smul_eq_mul]
  have hae : ∀ᵐ y ∂P, (K *ᵥ ψ y) o - ψ (Φ y) o = u y := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub
        (∑ o' : O, K o o' • (hψ o').toLp (fun y ↦ ψ y o')) ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)),
      MeasureTheory.Lp.coeFn_fun_finsetSum Finset.univ
        (fun o' ↦ K o o' • (hψ o').toLp (fun y ↦ ψ y o')), hall, (hKψ o).coeFn_toLp]
      with y hsub hsum hcoord hko
    have hsum' : (∑ o' : O, K o o' • (hψ o').toLp (fun y ↦ ψ y o')) y = (K *ᵥ ψ y) o :=
      hsum.trans (Finset.sum_congr rfl fun o' _ ↦ hcoord o')
    dsimp only [u]; rw [hsub, Pi.sub_apply, hsum', hko]
  have hint : (∫ y, ‖(K *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2 ∂P) = ∫ y, ‖u y‖ ^ 2 ∂P :=
    MeasureTheory.integral_congr_ae (hae.mono fun _ hy ↦ by dsimp only; rw [hy])
  rw [hint, integral_norm_sq_eq_lp_norm_sq u, norm_sub_rev]

private lemma hasOrthogonalProjection_obsSpanLp {Y O : Type*} [MeasurableSpace Y] [Finite O]
    {P : MeasureTheory.Measure Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P) :
    (Submodule.span ℂ
      (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o'))).HasOrthogonalProjection := by
  let V : Submodule ℂ (MeasureTheory.Lp ℂ 2 P) :=
    Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o'))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace V

private lemma mem_obsSpanLp_row {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P) (c : O → ℂ) :
    (∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o')) ∈
      Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o')) :=
  Submodule.sum_mem _ fun o' _ ↦ Submodule.smul_mem _ (c o') (Submodule.subset_span ⟨o', rfl⟩)

private lemma exists_row_of_mem_obsSpanLp {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P) {v : MeasureTheory.Lp ℂ 2 P}
    (hv : v ∈ Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o'))) :
    ∃ c : O → ℂ, ∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o') = v := by
  classical
  rwa [Submodule.mem_span_range_iff_exists_fun] at hv

private lemma pythagoras_starProjection_obsSpanLp {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (V : Submodule ℂ (MeasureTheory.Lp ℂ 2 P)) [V.HasOrthogonalProjection]
    (hV : V = Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o')))
    (target : MeasureTheory.Lp ℂ 2 P) (c : O → ℂ) :
    ‖target - ∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2 =
      ‖target - V.starProjection target‖ ^ 2 +
        ‖V.starProjection target - ∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2 := by
  let w : MeasureTheory.Lp ℂ 2 P := ∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o')
  have hdiff_mem : V.starProjection target - w ∈ V :=
    V.sub_mem (Submodule.starProjection_apply_mem V target) (hV ▸ mem_obsSpanLp_row hψ c)
  have horth : inner ℂ (target - V.starProjection target) (V.starProjection target - w) = 0 :=
    Submodule.starProjection_inner_eq_zero target (V.starProjection target - w) hdiff_mem
  rw [show target - w = (target - V.starProjection target) + (V.starProjection target - w) by abel]
  simp only [sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

private lemma isEDMDMatrix_iff_row_eq_starProjection {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ}
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P)
    (V : Submodule ℂ (MeasureTheory.Lp ℂ 2 P)) [V.HasOrthogonalProjection]
    (hV : V = Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o')))
    (K : Matrix O O ℂ) :
    IsEDMDMatrix P Φ ψ K ↔ ∀ o : O, ∑ o' : O, K o o' • (hψ o').toLp (fun y ↦ ψ y o') =
      V.starProjection ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)) := by
  refine ⟨fun hK o ↦ ?_, fun hrow K' ↦ ?_⟩
  · have hex : ∀ o₁ : O, ∃ c : O → ℂ, ∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o') =
        V.starProjection ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁)) := fun o₁ ↦
      exists_row_of_mem_obsSpanLp hψ
        (hV ▸ Submodule.starProjection_apply_mem V ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁)))
    choose row hrow_star using hex
    have hle : edmdLoss P Φ ψ K ≤ edmdLoss P Φ ψ (Matrix.of fun o₁ o' ↦ row o₁ o') := hK _
    rw [edmdLoss_eq_sum_norm_toLp_sq hψ hKψ K, edmdLoss_eq_sum_norm_toLp_sq hψ hKψ] at hle
    have hKstar_sum :
        (∑ o₁ : O, ‖(hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁) -
            ∑ o' : O, (Matrix.of fun m n ↦ row m n) o₁ o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2) =
          ∑ o₁ : O, ‖(hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁) -
            V.starProjection ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁))‖ ^ 2 :=
      Finset.sum_congr rfl fun o₁ _ ↦ by
        change ‖(hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁) -
            ∑ o' : O, row o₁ o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2 = _
        rw [hrow_star o₁]
    have hK_sum :
        (∑ o₁ : O, ‖(hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁) -
            ∑ o' : O, K o₁ o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2) =
          (∑ o₁ : O, ‖(hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁) -
              V.starProjection ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁))‖ ^ 2) +
            ∑ o₁ : O, ‖V.starProjection ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁)) -
              ∑ o' : O, K o₁ o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o₁ _ ↦
        pythagoras_starProjection_obsSpanLp hψ V hV ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁)) (K o₁)
    rw [hK_sum, hKstar_sum] at hle
    have hrem_zero : (∑ o₁ : O, ‖V.starProjection ((hKψ o₁).toLp (fun y ↦ ψ (Φ y) o₁)) -
        ∑ o' : O, K o₁ o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have ho_zero : ‖V.starProjection ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)) -
        ∑ o' : O, K o o' • (hψ o').toLp (fun y ↦ ψ y o')‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrem_zero o (Finset.mem_univ o)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ho_zero))).symm
  · rw [edmdLoss_eq_sum_norm_toLp_sq hψ hKψ K, edmdLoss_eq_sum_norm_toLp_sq hψ hKψ K']
    refine Finset.sum_le_sum fun o _ ↦ ?_
    rw [hrow o,
      pythagoras_starProjection_obsSpanLp hψ V hV ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)) (K' o)]
    linarith [sq_nonneg ‖V.starProjection ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)) -
      ∑ o' : O, K' o o' • (hψ o').toLp (fun y ↦ ψ y o')‖]

/-- Unconditional existence of an optimal EDMD matrix whenever `ψ_o` and `ψ_o ∘ Φ` belong to
`L²(P)` for every `o : O`. -/
theorem exists_isEDMDMatrix {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) :
    ∃ K : Matrix O O ℂ, IsEDMDMatrix P Φ ψ K := by
  let V : Submodule ℂ (MeasureTheory.Lp ℂ 2 P) :=
    Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o'))
  have : V.HasOrthogonalProjection := hasOrthogonalProjection_obsSpanLp hψ
  have hex : ∀ o : O, ∃ c : O → ℂ, ∑ o' : O, c o' • (hψ o').toLp (fun y ↦ ψ y o') =
      V.starProjection ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)) := fun o ↦
    exists_row_of_mem_obsSpanLp hψ
      (Submodule.starProjection_apply_mem V ((hKψ o).toLp (fun y ↦ ψ (Φ y) o)))
  choose row hrow using hex
  exact ⟨Matrix.of fun o o' ↦ row o o',
    (isEDMDMatrix_iff_row_eq_starProjection hψ hKψ V rfl _).mpr hrow⟩

/-- When the `L²(P)` classes `o ↦ (hψ o).toLp (fun y ↦ ψ y o)` are `ℂ`-linearly independent, the
optimal EDMD matrix is unique. -/
theorem isEDMDMatrix_unique_of_linearIndependent_toLp {Y O : Type*} [MeasurableSpace Y] [Fintype O]
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P)
    (hlin : LinearIndependent ℂ (fun o : O ↦ (hψ o).toLp (fun y ↦ ψ y o)))
    {K₁ K₂ : Matrix O O ℂ} (h₁ : IsEDMDMatrix P Φ ψ K₁) (h₂ : IsEDMDMatrix P Φ ψ K₂) :
    K₁ = K₂ := by
  let V : Submodule ℂ (MeasureTheory.Lp ℂ 2 P) :=
    Submodule.span ℂ (Set.range fun o' : O ↦ (hψ o').toLp (fun y ↦ ψ y o'))
  have : V.HasOrthogonalProjection := hasOrthogonalProjection_obsSpanLp hψ
  have hrow₁ := (isEDMDMatrix_iff_row_eq_starProjection hψ hKψ V rfl K₁).mp h₁
  have hrow₂ := (isEDMDMatrix_iff_row_eq_starProjection hψ hKψ V rfl K₂).mp h₂
  ext o o'
  have hEq := (hrow₁ o).trans (hrow₂ o).symm
  have hsub : ∑ m : O, (K₁ o m - K₂ o m) • (hψ m).toLp (fun y ↦ ψ y m) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (K₁ o - K₂ o) hsub o')
end EDMDLoss

/-! ### 4. Symmetry assumptions (A1)–(A4) and existence of equivariant EDMD matrices -/

section EquivariantEDMDOptimality
/-- Equivalence between the measure-preserving formulation `y ~ P ⟹ g • y ~ P` and the setwise
formulation `P(g • A) = P(A)` of distribution invariance under measurable left group actions. -/
theorem forall_measurePreserving_smul_iff_measure_smul_eq
    {G Y : Type*} [Group G] [MeasurableSpace Y] [MulAction G Y] [MeasurableConstSMul G Y]
    (P : MeasureTheory.Measure Y) :
    (∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P) ↔
      ∀ (g : G) ⦃A : Set Y⦄, MeasurableSet A → P (g • A) = P A := by
  refine ⟨fun hMP g A hA ↦ ?_, fun hSet g ↦ ⟨measurable_const_smul g, ?_⟩⟩
  · rw [← Set.preimage_smul_inv]; exact (hMP g⁻¹).measure_preimage hA.nullMeasurableSet
  · ext A hA
    rw [MeasureTheory.Measure.map_apply (measurable_const_smul g) hA, Set.preimage_smul]
    exact hSet g⁻¹ hA

private lemma integral_smul_eq_of_measurePreserving {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] {P : MeasureTheory.Measure Y}
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (g : G) (F : Y → ℝ) : (∫ y, F (g • y) ∂P) = ∫ y, F y ∂P := by
  let e : Y ≃ᵐ Y := ⟨MulAction.toPerm g, (hP_inv g).measurable, (hP_inv g⁻¹).measurable⟩
  exact (hP_inv g).integral_comp' (f := e) F

/-- Equivariant EDMD loss reduction: under a free right action of a finite group `G` on `O`,
observable equivariance `ψ(g • y)_o = ψ(y)_{o · g}`, dynamics equivariance `Φ(g • y) = g • Φ(y)`,
and `G`-invariance of `P`, every matrix `K : Matrix O O ℂ` admits a `G`-equivariant matrix `K'`
with `edmdLoss P Φ ψ K' ≤ edmdLoss P Φ ψ K`. -/
theorem exists_equivariant_edmdLoss_le {G Y O : Type*} [Group G] [Finite G] [Fintype O]
    [MeasurableSpace Y] [MulAction G Y] [MulAction Gᵐᵒᵖ O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ} (hfree : IsFreeRightAction G O)
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) (K : Matrix O O ℂ) :
    ∃ K' : Matrix O O ℂ, IsEquivariantMatrix G K' ∧ edmdLoss P Φ ψ K' ≤ edmdLoss P Φ ψ K := by
  cases nonempty_fintype G
  obtain ⟨S, hS⟩ := exists_isOrbitRepSet G O
  let coordLoss : Matrix O O ℂ → O → ℝ := fun M o ↦ ∫ y, ‖(M *ᵥ ψ y) o - ψ (Φ y) o‖ ^ 2 ∂P
  have hloss_orbit : ∀ M : Matrix O O ℂ,
      edmdLoss P Φ ψ M = ∑ g : G, ∑ s : S, coordLoss M (rightAct g s.1) := fun M ↦ by
    rw [edmdLoss_eq_sum_integral hψ hKψ M, ← hS.sum_orbit hfree (coordLoss M)]
  obtain ⟨gStar, -, hgStar⟩ := Finset.exists_min_image Finset.univ
    (fun g : G ↦ ∑ s : S, coordLoss K (rightAct g s.1)) Finset.univ_nonempty
  let A : G → Matrix S S ℂ := fun u ↦
    Matrix.of fun s s' ↦ K (rightAct gStar s.1) (rightAct (u⁻¹ * gStar) s'.1)
  let K' : Matrix O O ℂ := fromConvKernel hfree hS A
  have hK'_eq : IsEquivariantMatrix G K' := isEquivariantMatrix_fromConvKernel hfree hS A
  have hmulVec_eq : ∀ (g : G) (s : S) (y : Y),
      (K' *ᵥ ψ (g • y)) (rightAct (gStar * g⁻¹) s.1) = (K *ᵥ ψ y) (rightAct gStar s.1) := by
    intro g s y
    calc
      (K' *ᵥ ψ (g • y)) (rightAct (gStar * g⁻¹) s.1)
        = ∑ o' : O, K' (rightAct (gStar * g⁻¹) s.1) o' * ψ (g • y) o' := rfl
      _ = ∑ h : G, ∑ s' : S,
            K' (rightAct (gStar * g⁻¹) s.1) (rightAct h s'.1) * ψ (g • y) (rightAct h s'.1) :=
            (hS.sum_orbit hfree fun o' ↦
              K' (rightAct (gStar * g⁻¹) s.1) o' * ψ (g • y) o').symm
      _ = ∑ h : G, ∑ s' : S,
            K (rightAct gStar s.1) (rightAct (h * g) s'.1) * ψ y (rightAct (h * g) s'.1) := by
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
            have hK'_entry : K' (rightAct (gStar * g⁻¹) s.1) (rightAct h s'.1) =
                K (rightAct gStar s.1) (rightAct (h * g) s'.1) := by
              dsimp only [K']; rw [fromConvKernel_apply_rightAct]; simp [A]
            rw [hK'_entry, hψ_eq g (rightAct h s'.1) y, ← rightAct_mul]
      _ = ∑ u : G, ∑ s' : S,
            K (rightAct gStar s.1) (rightAct u s'.1) * ψ y (rightAct u s'.1) :=
            Equiv.sum_comp (Equiv.mulRight g) fun u ↦
              ∑ s' : S, K (rightAct gStar s.1) (rightAct u s'.1) * ψ y (rightAct u s'.1)
      _ = ∑ o' : O, K (rightAct gStar s.1) o' * ψ y o' :=
            hS.sum_orbit hfree fun o' ↦ K (rightAct gStar s.1) o' * ψ y o'
      _ = (K *ᵥ ψ y) (rightAct gStar s.1) := rfl
  have hcoord_eq : ∀ (g : G) (s : S),
      coordLoss K' (rightAct (gStar * g⁻¹) s.1) = coordLoss K (rightAct gStar s.1) := by
    intro g s; let o' : O := rightAct (gStar * g⁻¹) s.1
    calc
      coordLoss K' o' = ∫ y, ‖(K' *ᵥ ψ (g • y)) o' - ψ (Φ (g • y)) o'‖ ^ 2 ∂P :=
        (integral_smul_eq_of_measurePreserving hP_inv g
          fun z ↦ ‖(K' *ᵥ ψ z) o' - ψ (Φ z) o'‖ ^ 2).symm
      _ = coordLoss K (rightAct gStar s.1) := by
        congr 1 with y
        have hdyn : ψ (Φ (g • y)) o' = ψ (Φ y) (rightAct gStar s.1) := by
          rw [hΦ_eq g y, hψ_eq g o' (Φ y)]; simp [o', ← rightAct_mul]
        rw [hmulVec_eq g s y, hdyn]
  let eG : G ≃ G := ⟨fun g ↦ gStar * g⁻¹, fun u ↦ u⁻¹ * gStar, fun g ↦ by group, fun u ↦ by group⟩
  refine ⟨K', hK'_eq, ?_⟩
  calc
    edmdLoss P Φ ψ K' = ∑ u : G, ∑ s : S, coordLoss K' (rightAct u s.1) := hloss_orbit K'
    _ = ∑ g : G, ∑ s : S, coordLoss K' (rightAct (eG g) s.1) :=
          (Equiv.sum_comp eG fun u ↦ ∑ s : S, coordLoss K' (rightAct u s.1)).symm
    _ = ∑ g : G, ∑ s : S, coordLoss K (rightAct gStar s.1) :=
          Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun s _ ↦ hcoord_eq g s
    _ ≤ ∑ g : G, ∑ s : S, coordLoss K (rightAct g s.1) :=
          Finset.sum_le_sum fun g _ ↦ hgStar g (Finset.mem_univ g)
    _ = edmdLoss P Φ ψ K := (hloss_orbit K).symm

/-- Existence of a `G`-equivariant optimal EDMD matrix: under a free right action of a finite group
`G` on `O`, observable equivariance `ψ(g • y)_o = ψ(y)_{o · g}`, dynamics equivariance
`Φ(g • y) = g • Φ(y)`, `G`-invariance of `P`, and `L²(P)` membership of `ψ_o` and `ψ_o ∘ Φ`, there
exists an optimal EDMD matrix that is `G`-equivariant. -/
theorem exists_equivariant_isEDMDMatrix {G Y O : Type*} [Group G] [Finite G] [Fintype O]
    [MeasurableSpace Y] [MulAction G Y] [MulAction Gᵐᵒᵖ O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ} (hfree : IsFreeRightAction G O)
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) :
    ∃ K : Matrix O O ℂ, IsEquivariantMatrix G K ∧ IsEDMDMatrix P Φ ψ K := by
  obtain ⟨K₀, hK₀⟩ := exists_isEDMDMatrix P Φ ψ hψ hKψ
  obtain ⟨K, hK_eq, hle⟩ := exists_equivariant_edmdLoss_le hfree hψ_eq hΦ_eq hP_inv hψ hKψ K₀
  exact ⟨K, hK_eq, fun K' ↦ hle.trans (hK₀ K')⟩

/-- Whenever the EDMD optimization problem has a unique solution, that unique optimal EDMD matrix
is automatically `G`-equivariant under the symmetry assumptions. -/
theorem isEquivariantMatrix_of_unique_isEDMDMatrix {G Y O : Type*} [Group G] [Finite G] [Fintype O]
    [MeasurableSpace Y] [MulAction G Y] [MulAction Gᵐᵒᵖ O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ} (hfree : IsFreeRightAction G O)
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P)
    (huniq : ∀ K₁ K₂ : Matrix O O ℂ, IsEDMDMatrix P Φ ψ K₁ → IsEDMDMatrix P Φ ψ K₂ → K₁ = K₂)
    {K : Matrix O O ℂ} (hK : IsEDMDMatrix P Φ ψ K) : IsEquivariantMatrix G K := by
  obtain ⟨K', hK'_eq, hK'_edmd⟩ := exists_equivariant_isEDMDMatrix hfree hψ_eq hΦ_eq hP_inv hψ hKψ
  exact huniq K K' hK hK'_edmd ▸ hK'_eq

/-- Under `L²(P)`-linear independence of `{ψ_o : o ∈ O}` and the symmetry assumptions, any optimal
EDMD matrix is `G`-equivariant. -/
theorem isEquivariantMatrix_of_isEDMDMatrix_of_linearIndependent_toLp {G Y O : Type*} [Group G]
    [Finite G] [Fintype O] [MeasurableSpace Y] [MulAction G Y] [MulAction Gᵐᵒᵖ O]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ} (hfree : IsFreeRightAction G O)
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P)
    (hlin : LinearIndependent ℂ (fun o : O ↦ (hψ o).toLp (fun y ↦ ψ y o)))
    {K : Matrix O O ℂ} (hK : IsEDMDMatrix P Φ ψ K) : IsEquivariantMatrix G K :=
  isEquivariantMatrix_of_unique_isEDMDMatrix hfree hψ_eq hΦ_eq hP_inv hψ hKψ
    (fun _ _ ↦ isEDMDMatrix_unique_of_linearIndependent_toLp P Φ ψ hψ hKψ hlin) hK

/-- For any convolution kernel `A : G → Matrix S S ℂ`, the EDMD loss of `fromConvKernel hfree hS A`
equals the group-convolutional loss `𝔼[‖A * u - u⁺‖²]` in orbit coordinates. -/
theorem edmdLoss_fromConvKernel_eq_convKernelAct
    {G Y O : Type*} [Group G] [Fintype G] [Fintype O] [MeasurableSpace Y] [MulAction Gᵐᵒᵖ O]
    {S : Finset O} (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    (P : MeasureTheory.Measure Y) (Φ : Y → Y) (ψ : Y → O → ℂ) (A : G → Matrix S S ℂ) :
    edmdLoss P Φ ψ (fromConvKernel hfree hS A) =
      ∫ y, (∑ g : G, ∑ s : S, ‖convKernelAct A (hS.vecOrbitEquiv ℂ hfree (ψ y)) g s -
        hS.vecOrbitEquiv ℂ hfree (koopmanVec Φ ψ y) g s‖ ^ 2) ∂P := by
  rw [edmdLoss_def]; congr 1 with y; simp only [← Pi.sub_apply]
  rw [← sum_norm_sq_vecOrbitEquiv hfree hS (fromConvKernel hfree hS A *ᵥ ψ y - ψ (Φ y))]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hconv := congrFun (congrFun
    (vecOrbitEquiv_mulVec_eq_convKernelAct hfree hS (isEquivariantMatrix_fromConvKernel hfree hS A)
      (ψ y)) g) s
  rw [toConvKernel_fromConvKernel, IsOrbitRepSet.vecOrbitEquiv_apply] at hconv
  simp [Pi.sub_apply, hconv]

/-- Convolutional EDMD optimality: given any complete set of orbit representatives `S : Finset O`,
there exists a convolution kernel `A : G → Matrix S S ℂ` whose reconstructed equivariant matrix
`fromConvKernel hfree hS A` is an optimal EDMD matrix over all unconstrained `O × O` matrices. -/
theorem exists_convKernel_isEDMDMatrix {G Y O : Type*} [Group G] [Finite G] [Fintype O]
    [MeasurableSpace Y] [MulAction G Y] [MulAction Gᵐᵒᵖ O] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {ψ : Y → O → ℂ}
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ y o) 2 P)
    (hKψ : ∀ o : O, MeasureTheory.MemLp (fun y ↦ ψ (Φ y) o) 2 P) :
    ∃ A : G → Matrix S S ℂ, IsEDMDMatrix P Φ ψ (fromConvKernel hfree hS A) := by
  obtain ⟨K, hK_eq, hK_edmd⟩ := exists_equivariant_isEDMDMatrix hfree hψ_eq hΦ_eq hP_inv hψ hKψ
  exact ⟨toConvKernel hS K, (fromConvKernel_toConvKernel hfree hS hK_eq).symm ▸ hK_edmd⟩
end EquivariantEDMDOptimality

/-! ### 5. Generating observables, periodic shifts, and `1 × 1` CNN observables -/

section GeneratingObservables
/-- Right action of `G` on `S × G` acting on the group factor via `(s, h) · g = (s, h * g)`.
Defined as `@[instance_reducible]` rather than a global instance to avoid diamonds on `G × G`. -/
@[instance_reducible]
def prodRightMulAction (S G : Type*) [Monoid G] : MulAction Gᵐᵒᵖ (S × G) where
  smul g p := (p.1, p.2 * g.unop)
  one_smul p := Prod.ext rfl (mul_one p.2)
  mul_smul g h p := Prod.ext rfl (mul_assoc p.2 h.unop g.unop).symm

attribute [local instance] prodRightMulAction

@[simp, grind =] theorem rightAct_prodRight {S G : Type*} [Monoid G] (g : G) (p : S × G) :
    rightAct g p = (p.1, p.2 * g) := rfl

/-- Right multiplication on the second component of `S × G` is a free right `G`-action. -/
theorem isFreeRightAction_prodRight (S G : Type*) [Group G] : IsFreeRightAction G (S × G) :=
  fun _ _ _ hEq ↦ mul_left_cancel (congrArg Prod.snd hEq)

/-- Canonical orbit-representative transversal `{(s, 1) : s ∈ S}` in `S × G`. -/
def prodOneTransversal (S G : Type*) [One G] [Fintype S] : Finset (S × G) :=
  Finset.univ.map ⟨fun s ↦ (s, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩

theorem prodOneTransversal_def (S G : Type*) [One G] [Fintype S] :
    prodOneTransversal S G = Finset.univ.map ⟨fun s ↦ (s, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩ :=
  rfl
@[simp, grind =] theorem mem_prodOneTransversal_iff {S G : Type*} [One G] [Fintype S] {p : S × G} :
    p ∈ prodOneTransversal S G ↔ p.2 = 1 := by
  rcases p with ⟨s, g⟩
  simp only [prodOneTransversal_def, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm, fun hg ↦ ⟨s, Prod.ext rfl hg.symm⟩⟩
@[simp] theorem card_prodOneTransversal (S G : Type*) [One G] [Fintype S] :
    (prodOneTransversal S G).card = Fintype.card S := by simp [prodOneTransversal_def]

/-- `prodOneTransversal S G` (`{(s, 1) : s ∈ S}`) is a complete set of orbit representatives for
`prodRightMulAction S G`. -/
theorem isOrbitRepSet_prodOneTransversal (S G : Type*) [Group G] [Fintype S] :
    IsOrbitRepSet G (prodOneTransversal S G) := by
  rw [isOrbitRepSet_def]
  refine ⟨fun ⟨s, g⟩ ↦ ⟨(s, 1), by simp, g, by simp⟩,
    fun ⟨s₁, g₁⟩ hs₁ ⟨s₂, g₂⟩ hs₂ g hg ↦ ?_⟩
  rw [mem_prodOneTransversal_iff] at hs₁ hs₂; dsimp only at hs₁ hs₂; subst hs₁ hs₂
  rw [rightAct_prodRight] at hg
  have hs : s₁ = s₂ := congrArg Prod.fst hg
  exact Prod.ext hs rfl

/-- Observable dictionary `ψ : Y → (S × G) → R` generated from `χ : Y → S → R` by expanding along
a group action: `ψ_{(s, g)}(y) := χ_s(g • y)`. -/
def generatedObservable {G Y S R : Type*} [SMul G Y] (χ : Y → S → R) (y : Y) : S × G → R :=
  fun p ↦ χ (p.2 • y) p.1

theorem generatedObservable_def {G Y S R : Type*} [SMul G Y] (χ : Y → S → R) (y : Y) :
    generatedObservable χ y = fun p : S × G ↦ χ (p.2 • y) p.1 := rfl
@[simp, grind =] theorem generatedObservable_apply {G Y S R : Type*} [SMul G Y]
    (χ : Y → S → R) (y : Y) (p : S × G) : generatedObservable χ y p = χ (p.2 • y) p.1 := rfl

/-- Every dictionary `generatedObservable χ` automatically satisfies observable equivariance:
`ψ_p(g • y) = ψ_{p · g}(y)` for all `g : G`, `p : S × G`, and `y : Y`. -/
theorem generatedObservable_equivariant {G Y S R : Type*} [Group G] [MulAction G Y]
    (χ : Y → S → R) (g : G) (p : S × G) (y : Y) :
    generatedObservable χ (g • y) p = generatedObservable χ y (rightAct g p) := by
  rcases p with ⟨s, h⟩; simp [mul_smul]

/-- Under `G`-invariance of `P`, `MemLp` membership of the generating observables `χ_s` transfers to
every coordinate `q : S × G` of `generatedObservable χ`. -/
theorem memLp_generatedObservable {G Y S E : Type*} [Group G] [MeasurableSpace Y] [MulAction G Y]
    [NormedAddCommGroup E] {P : MeasureTheory.Measure Y} {p : ℝ≥0∞} {χ : Y → S → E}
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hχ : ∀ s : S, MeasureTheory.MemLp (fun y ↦ χ y s) p P) (q : S × G) :
    MeasureTheory.MemLp (fun y ↦ generatedObservable χ y q) p P :=
  (hχ q.1).comp_measurePreserving (hP_inv q.2)

/-- Under `G`-equivariance of `Φ` and `G`-invariance of `P`, `MemLp` membership of `χ_s ∘ Φ`
transfers to every coordinate `q : S × G` of `(generatedObservable χ) ∘ Φ`. -/
theorem memLp_koopman_generatedObservable {G Y S E : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [NormedAddCommGroup E] {P : MeasureTheory.Measure Y} {p : ℝ≥0∞}
    {Φ : Y → Y} {χ : Y → S → E} (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hKχ : ∀ s : S, MeasureTheory.MemLp (fun y ↦ χ (Φ y) s) p P) (q : S × G) :
    MeasureTheory.MemLp (fun y ↦ generatedObservable χ (Φ y) q) p P := by
  have heq : (fun y ↦ generatedObservable χ (Φ y) q) = fun y ↦ χ (Φ (q.2 • y)) q.1 := by
    ext y; simp [hΦ_eq q.2 y]
  rw [heq]; exact (hKχ q.1).comp_measurePreserving (hP_inv q.2)

/-- End-to-end equivariant EDMD optimality for dictionaries constructed from any `L²(P)` generating
observable `χ : Y → S → ℂ` on a `G`-equivariant system `(Y, P, Φ)`. -/
theorem exists_equivariant_isEDMDMatrix_generatedObservable
    {G Y S : Type*} [Group G] [Fintype G] [Fintype S] [MeasurableSpace Y] [MulAction G Y]
    {P : MeasureTheory.Measure Y} {Φ : Y → Y} {χ : Y → S → ℂ}
    (hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y)
    (hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P)
    (hχ : ∀ s : S, MeasureTheory.MemLp (fun y ↦ χ y s) 2 P)
    (hKχ : ∀ s : S, MeasureTheory.MemLp (fun y ↦ χ (Φ y) s) 2 P) :
    ∃ K : Matrix (S × G) (S × G) ℂ,
      IsEquivariantMatrix G K ∧ IsEDMDMatrix P Φ (generatedObservable χ) K :=
  exists_equivariant_isEDMDMatrix (isFreeRightAction_prodRight S G)
    (generatedObservable_equivariant χ) hΦ_eq hP_inv
    (memLp_generatedObservable hP_inv hχ) (memLp_koopman_generatedObservable hΦ_eq hP_inv hKχ)

/-- Converse extraction of a generating observable `χ_s(y) := ψ_s(y)` by restricting `ψ : Y → O → R`
to a finite subset `S : Finset O`. -/
def extractGeneratingObservable {O Y R : Type*} (S : Finset O) (ψ : Y → O → R)
    (y : Y) (s : S) : R := ψ y s.1

theorem extractGeneratingObservable_def {O Y R : Type*} (S : Finset O) (ψ : Y → O → R) :
    extractGeneratingObservable S ψ = fun y s ↦ ψ y s.1 := rfl
@[simp, grind =] theorem extractGeneratingObservable_apply {O Y R : Type*} (S : Finset O)
    (ψ : Y → O → R) (y : Y) (s : S) : extractGeneratingObservable S ψ y s = ψ y s.1 := rfl

/-- Under observable equivariance `ψ (g • y) o = ψ y (rightAct g o)`, restricting to `S` recovers
all shifted observables via `ψ y (rightAct g s.1) = extractGeneratingObservable S ψ (g • y) s`. -/
theorem extractGeneratingObservable_smul {G Y O R : Type*} [Group G] [MulAction G Y]
    [MulAction Gᵐᵒᵖ O] (S : Finset O) {ψ : Y → O → R}
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (g : G) (y : Y) (s : S) :
    ψ y (rightAct g s.1) = extractGeneratingObservable S ψ (g • y) s := (hψ_eq g s.1 y).symm

/-- Re-expanding `extractGeneratingObservable S ψ` via `generatedObservable` matches `ψ` along the
orbit-coordinate bijection `hS.orbitCoordEquiv hfree : S × G ≃ O`. -/
theorem generatedObservable_extractGeneratingObservable_orbitCoordEquiv
    {G Y O R : Type*} [Group G] [MulAction G Y] [MulAction Gᵐᵒᵖ O] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) {ψ : Y → O → R}
    (hψ_eq : ∀ (g : G) (o : O) (y : Y), ψ (g • y) o = ψ y (rightAct g o))
    (y : Y) (p : S × G) :
    generatedObservable (extractGeneratingObservable S ψ) y p =
      ψ y (hS.orbitCoordEquiv hfree p) := by rcases p with ⟨s, g⟩; simp [hψ_eq g s.1 y]
end GeneratingObservables

/-! ### 6. Periodic 1D cubic observables, 2D `1 × 1` CNN observables, and non-abelian witness -/

section PeriodicShiftAndCNNExamples
attribute [local instance] prodRightMulAction

/-- Periodic shift left action `(g • y) i = y (i - g.toAdd)` of `Multiplicative (ZMod n)` on
discrete 1D periodic states `ZMod n → R`. -/
@[instance_reducible]
def periodicShiftMulAction (n : ℕ) (R : Type*) :
    MulAction (Multiplicative (ZMod n)) (ZMod n → R) where
  smul g y i := y (i - g.toAdd)
  one_smul y := funext fun i ↦ by change y (i - 0) = y i; simp
  mul_smul g h y := funext fun i ↦ by
    change y (i - (g.toAdd + h.toAdd)) = y (i - g.toAdd - h.toAdd); rw [sub_sub]

attribute [local instance] periodicShiftMulAction

@[simp, grind =] theorem periodicShift_smul_apply {n : ℕ} {R : Type*}
    (g : Multiplicative (ZMod n)) (y : ZMod n → R) (i : ZMod n) : (g • y) i = y (i - g.toAdd) := rfl

/-- Three-component cubic generating observable `χ(y) = [y_0, y_0², y_0³]` at `0 : ZMod n`. -/
def cubicGenObs {n : ℕ} (y : ZMod n → ℝ) : Fin 3 → ℂ :=
  ![(y 0 : ℂ), ((y 0 ^ 2 : ℝ) : ℂ), ((y 0 ^ 3 : ℝ) : ℂ)]

theorem cubicGenObs_def {n : ℕ} (y : ZMod n → ℝ) :
    cubicGenObs y = ![(y 0 : ℂ), ((y 0 ^ 2 : ℝ) : ℂ), ((y 0 ^ 3 : ℝ) : ℂ)] := rfl
@[simp] theorem cubicGenObs_zero {n : ℕ} (y : ZMod n → ℝ) : cubicGenObs y 0 = (y 0 : ℂ) := rfl
@[simp] theorem cubicGenObs_one {n : ℕ} (y : ZMod n → ℝ) :
    cubicGenObs y 1 = ((y 0 ^ 2 : ℝ) : ℂ) := rfl
@[simp] theorem cubicGenObs_two {n : ℕ} (y : ZMod n → ℝ) :
    cubicGenObs y 2 = ((y 0 ^ 3 : ℝ) : ℂ) := rfl

/-- Closed-form evaluation `cubicGenObs y s = (y 0) ^ (s.val + 1)` across `s : Fin 3`. -/
theorem cubicGenObs_apply {n : ℕ} (y : ZMod n → ℝ) (s : Fin 3) :
    cubicGenObs y s = ((y 0 ^ (s.val + 1) : ℝ) : ℂ) := by fin_cases s <;> simp

/-- Expanding `cubicGenObs` along the periodic shift action evaluates `[y_{-g}, y_{-g}², y_{-g}³]`
across all shifts `g : Multiplicative (ZMod n)` and powers `s : Fin 3`. -/
theorem generatedObservable_cubicGenObs_apply {n : ℕ}
    (y : ZMod n → ℝ) (s : Fin 3) (g : Multiplicative (ZMod n)) :
    generatedObservable cubicGenObs y (s, g) =
      ((y (-g.toAdd) ^ (s.val + 1) : ℝ) : ℂ) := by simp [cubicGenObs_apply]

/-- Equivariance of the periodic cubic observable dictionary `generatedObservable cubicGenObs`. -/
theorem generatedObservable_cubicGenObs_equivariant {n : ℕ}
    (g : Multiplicative (ZMod n)) (p : Fin 3 × Multiplicative (ZMod n)) (y : ZMod n → ℝ) :
    generatedObservable cubicGenObs (g • y) p =
      generatedObservable cubicGenObs y (rightAct g p) :=
  generatedObservable_equivariant cubicGenObs g p y

/-- Translational left action `(g • y) x = y (x - g.toAdd)` of `Multiplicative (ZMod n × ZMod n)`
on two-dimensional periodic grid fields `(ZMod n × ZMod n) → V`. -/
@[instance_reducible]
def periodicGrid2DMulAction (n : ℕ) (V : Type*) :
    MulAction (Multiplicative (ZMod n × ZMod n)) ((ZMod n × ZMod n) → V) where
  smul g y x := y (x - g.toAdd)
  one_smul y := funext fun x ↦ by change y (x - 0) = y x; simp
  mul_smul g h y := funext fun x ↦ by
    change y (x - (g.toAdd + h.toAdd)) = y (x - g.toAdd - h.toAdd); rw [sub_sub]

attribute [local instance] periodicGrid2DMulAction

@[simp, grind =] theorem periodicGrid2D_smul_apply {n : ℕ} {V : Type*}
    (g : Multiplicative (ZMod n × ZMod n)) (y : (ZMod n × ZMod n) → V) (x : ZMod n × ZMod n) :
    (g • y) x = y (x - g.toAdd) := rfl

/-- Generating observable `χ(y) = σ(W y(0) + b)` of a `1 × 1` convolutional neural network
expanding `m` channels to `S` channels on `(ZMod n × ZMod n) → (Fin m → ℝ)`. -/
def cnn1x1GenObs {n m : ℕ} {S : Type*} (W : Matrix S (Fin m) ℝ) (b : S → ℝ) (σ : ℝ → ℝ)
    (y : (ZMod n × ZMod n) → (Fin m → ℝ)) : S → ℝ := fun s ↦ σ ((W *ᵥ y 0) s + b s)

theorem cnn1x1GenObs_def {n m : ℕ} {S : Type*} (W : Matrix S (Fin m) ℝ) (b : S → ℝ) (σ : ℝ → ℝ)
    (y : (ZMod n × ZMod n) → (Fin m → ℝ)) :
    cnn1x1GenObs W b σ y = fun s ↦ σ ((W *ᵥ y 0) s + b s) := rfl
@[simp, grind =] theorem cnn1x1GenObs_apply {n m : ℕ} {S : Type*} (W : Matrix S (Fin m) ℝ)
    (b : S → ℝ) (σ : ℝ → ℝ) (y : (ZMod n × ZMod n) → (Fin m → ℝ)) (s : S) :
    cnn1x1GenObs W b σ y s = σ ((W *ᵥ y 0) s + b s) := rfl

/-- Expanding `cnn1x1GenObs W b σ` under `periodicGrid2DMulAction` applies the channel-wise
`1 × 1` layer `v ↦ σ(W v + b)` at pixel `-g.toAdd` for every spatial shift `g`. -/
theorem generatedObservable_cnn1x1GenObs_apply {n m : ℕ} {S : Type*}
    (W : Matrix S (Fin m) ℝ) (b : S → ℝ) (σ : ℝ → ℝ)
    (y : (ZMod n × ZMod n) → (Fin m → ℝ)) (s : S) (g : Multiplicative (ZMod n × ZMod n)) :
    generatedObservable (cnn1x1GenObs W b σ) y (s, g) =
      σ ((W *ᵥ y (-g.toAdd)) s + b s) := by simp

/-- The `1 × 1` CNN observable dictionary `generatedObservable (cnn1x1GenObs W b σ)` satisfies
observable equivariance on `(ZMod n × ZMod n) → (Fin m → ℝ)`. -/
theorem generatedObservable_cnn1x1GenObs_equivariant {n m : ℕ} {S : Type*}
    (W : Matrix S (Fin m) ℝ) (b : S → ℝ) (σ : ℝ → ℝ)
    (g : Multiplicative (ZMod n × ZMod n)) (p : S × Multiplicative (ZMod n × ZMod n))
    (y : (ZMod n × ZMod n) → (Fin m → ℝ)) :
    generatedObservable (cnn1x1GenObs W b σ) (g • y) p =
      generatedObservable (cnn1x1GenObs W b σ) y (rightAct g p) :=
  generatedObservable_equivariant (cnn1x1GenObs W b σ) g p y

/-- Concrete non-abelian witness on `G = Equiv.Perm (Fin 3)` acting diagonally on
`Y = Fin 3 × Fin 3 × Fin 3` with counting measure and cyclic coordinate shift `Φ(i, j, k) =
(j, k, i)`: all hypotheses of `exists_equivariant_isEDMDMatrix` and `L²`-uniqueness hold jointly,
yielding a unique optimal EDMD matrix that is `Equiv.Perm (Fin 3)`-equivariant. -/
theorem exists_unique_equivariant_isEDMDMatrix_perm_fin3 :
    let G := Equiv.Perm (Fin 3)
    let Y := Fin 3 × Fin 3 × Fin 3
    let P : MeasureTheory.Measure Y := MeasureTheory.Measure.count
    let Φ : Y → Y := fun y ↦ (y.2.1, y.2.2, y.1)
    let χ : Y → Unit → ℂ := fun y _ ↦ if y = (0, 1, 2) then 1 else 0
    ∃! K : Matrix (Unit × G) (Unit × G) ℂ,
      IsEquivariantMatrix G K ∧ IsEDMDMatrix P Φ (generatedObservable χ) K := by
  intro G Y P Φ χ
  have hΦ_eq : ∀ (g : G) (y : Y), Φ (g • y) = g • Φ y := fun _ _ ↦ rfl
  have hP_inv : ∀ g : G, MeasureTheory.MeasurePreserving (fun y : Y ↦ g • y) P P := fun g ↦ by
    refine ⟨measurable_of_finite _, MeasureTheory.Measure.ext fun A hA ↦ ?_⟩
    rw [MeasureTheory.Measure.map_apply (measurable_of_finite _) hA, Set.preimage_smul]
    exact MeasureTheory.Measure.count_injective_image (MulAction.injective g⁻¹) A
  have hχ : ∀ s : Unit, MeasureTheory.MemLp (fun y : Y ↦ χ y s) 2 P :=
    fun _ ↦ MeasureTheory.MemLp.of_discrete
  have hKχ : ∀ s : Unit, MeasureTheory.MemLp (fun y : Y ↦ χ (Φ y) s) 2 P :=
    fun _ ↦ MeasureTheory.MemLp.of_discrete
  let ψ : Y → (Unit × G) → ℂ := generatedObservable χ
  have hψ := memLp_generatedObservable hP_inv hχ
  have hKψ := memLp_koopman_generatedObservable hΦ_eq hP_inv hKχ
  have hlin : LinearIndependent ℂ (fun o : Unit × G ↦ (hψ o).toLp (fun y ↦ ψ y o)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨u, g₀⟩
    have hae : ∀ᵐ y ∂P, (∑ o : Unit × G, c o • (hψ o).toLp (fun z ↦ ψ z o)) y = 0 := by
      rw [hc]; exact MeasureTheory.Lp.coeFn_zero ℂ 2 P
    have hsum_ae := MeasureTheory.Lp.coeFn_fun_finsetSum Finset.univ
      (fun o : Unit × G ↦ c o • (hψ o).toLp (fun z ↦ ψ z o))
    have hall : ∀ᵐ y ∂P, ∀ o : Unit × G,
        (c o • (hψ o).toLp (fun z ↦ ψ z o)) y = c o * ψ y o := by
      rw [Filter.eventually_all]; intro o
      filter_upwards [MeasureTheory.Lp.coeFn_smul (c o) ((hψ o).toLp (fun z ↦ ψ z o)),
        (hψ o).coeFn_toLp] with y hsm hto
      rw [hsm, Pi.smul_apply, hto, smul_eq_mul]
    have hcomb : ∀ᵐ y ∂P, ∑ o : Unit × G, c o * ψ y o = 0 := by
      filter_upwards [hae, hsum_ae, hall] with y hy0 hsum hpt
      rw [← hy0, hsum]; exact Finset.sum_congr rfl fun o _ ↦ (hpt o).symm
    rw [MeasureTheory.Measure.ae_count_iff] at hcomb
    let y₀ : Y := g₀⁻¹ • ((0, 1, 2) : Y)
    have heval := hcomb y₀
    have hsingle : (∑ o : Unit × G, c o * ψ y₀ o) = c ((), g₀) := by
      rw [Finset.sum_eq_single ((), g₀)]
      · have hy₀ : g₀ • y₀ = (0, 1, 2) := smul_inv_smul g₀ (0, 1, 2)
        simp [ψ, χ, hy₀]
      · rintro ⟨⟨⟩, g⟩ _ hne
        have hfix : g • y₀ ≠ (0, 1, 2) := fun hEq ↦ by
          rw [show g • y₀ = (g * g₀⁻¹) • ((0, 1, 2) : Y) from (mul_smul g g₀⁻¹ _).symm] at hEq
          have h1 : g * g₀⁻¹ = 1 := Equiv.ext fun i ↦ by
            fin_cases i
            · exact congrArg Prod.fst hEq
            · exact congrArg (fun q : Y ↦ q.2.1) hEq
            · exact congrArg (fun q : Y ↦ q.2.2) hEq
          exact hne (Prod.ext rfl (mul_inv_eq_one.mp h1))
        simp [ψ, χ, hfix]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    rcases u with ⟨⟩; rwa [← hsingle]
  obtain ⟨K, hK_eq, hK_edmd⟩ :=
    exists_equivariant_isEDMDMatrix_generatedObservable hΦ_eq hP_inv hχ hKχ
  exact ⟨K, ⟨hK_eq, hK_edmd⟩, fun K' ⟨_, hK'_edmd⟩ ↦
    isEDMDMatrix_unique_of_linearIndependent_toLp P Φ ψ hψ hKψ hlin hK'_edmd hK_edmd⟩
end PeriodicShiftAndCNNExamples

end Papers.arxiv_2411_00905

end
