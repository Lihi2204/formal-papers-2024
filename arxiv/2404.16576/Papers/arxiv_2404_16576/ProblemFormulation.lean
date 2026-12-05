module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Vasilyeva, "Implicit-Explicit schemes
   for decoupling multicontinuum problems in porous media", arXiv:2404.16576 (v1),
   https://arxiv.org/abs/2404.16576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Continuous Multicontinuum Flow Formulation and Euclidean Matrix Bridge

Formalizes the continuous and Hilbert direct-sum multicontinuum problem formulation under standard
Lean axioms for Maria Vasilyeva, *Implicit-Explicit schemes for decoupling multicontinuum
problems in porous media*, `arXiv:2404.16576v1` (Section 2, `\label{mm}`–`\label{mas}`):

1. **Euclidean Matrix-to-Hilbert-Operator Bridge (`matrixToCLM`)**: embeds finite-dimensional real
   matrices `A : Matrix I I ℝ` as bounded linear operators on `EuclideanSpace ℝ I`, establishing
   algebraic compatibility (`0`, `1`, `+`, `-`, `•`, `*`), inner-product representation, and exact
   equivalences between `IsSelfAdjoint`, Loewner non-negativity `0 ≤ ·`, `IsStrictlyPositive`,
   `IsUnit`, and `Ring.inverse` on `EuclideanSpace ℝ I` and `Matrix.IsSymm`, `Matrix.PosSemidef`,
   `Matrix.PosDef`, `IsUnit`, and `A⁻¹`.
2. **Hilbert Direct-Sum & 1D PDE Multicontinuum Formulation**: defines block-diagonal operators
   `hilbertBlockDiag`, inter-continuum coupling operators `hilbertCouplingOp`, coupled elliptic
   operators `hilbertMulticontinuumOp`, and semi-discrete evolution trajectories
   `IsMulticontinuumEvolution` on `PiLp 2`, proving exact pairwise coupling energy identities,
   self-adjointness, Loewner positivity, strict positivity of capacity operators, and the
   integration-by-parts identity connecting the 1D multicontinuum diffusion-coupling PDE with
   homogeneous Neumann boundary conditions (`IsHomogeneousNeumannBC1D`) to the symmetric
   non-negative Dirichlet-plus-coupling bilinear form.

## Main declarations

- Matrix-to-Hilbert bridge: `matrixToCLM`, `inner_matrixToCLM_right`, `inner_matrixToCLM_left`,
  `isSelfAdjoint_matrixToCLM_iff`, `nonneg_matrixToCLM_iff`, `isStrictlyPositive_matrixToCLM_iff`,
  `isUnit_matrixToCLM_iff`, `ringInverse_matrixToCLM`.
- Hilbert direct-sum & 1D PDE formulation: `hilbertBlockDiag`, `hilbertCouplingOp`,
  `hilbertMulticontinuumOp`, `IsMulticontinuumEvolution`, `inner_hilbertCouplingOp_self`,
  `nonneg_hilbertCouplingOp`, `nonneg_hilbertMulticontinuumOp`,
  `IsHomogeneousNeumannBC1D`, `pdeMulticontinuum1D_ibp`, `pdeMulticontinuum1D_energy_nonneg`.

## Source correspondence

Corresponds to Section 2 (introductory continuous formulation, lines 104–186) of
`paper6.tex` (`arXiv:2404.16576v1`):
- `\label{mm}`, `\label{mm-bc}`: `IsHomogeneousNeumannBC1D`, `pdeMulticontinuum1D_ibp`,
  `pdeMulticontinuum1D_energy_nonneg`.
- `\label{mm1}`, `\label{mas}`: `hilbertBlockDiag`, `hilbertCouplingOp`,
  `hilbertMulticontinuumOp`, `IsMulticontinuumEvolution`, `isStrictlyPositive_hilbertBlockDiag_iff`,
  `inner_hilbertCouplingOp_self`, `nonneg_hilbertCouplingOp`, `nonneg_hilbertMulticontinuumOp`,
  `isStrictlyPositive_hilbertMulticontinuumOp`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped InnerProductSpace Interval MatrixOrder

namespace Papers.arxiv_2404_16576

/-! ### 1. Euclidean Matrix-to-Hilbert-Operator Bridge -/

section MatrixToCLM

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Continuous linear endomorphism on `EuclideanSpace ℝ I` induced by a square matrix
`A : Matrix I I ℝ`. -/
noncomputable def matrixToCLM (A : Matrix I I ℝ) :
    EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Definitional unfolding of `matrixToCLM`. -/
theorem matrixToCLM_def (A : Matrix I I ℝ) :
    matrixToCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap := rfl

@[simp, grind =]
theorem ofLp_matrixToCLM_apply (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    (matrixToCLM A x).ofLp = A.mulVec x.ofLp := rfl

@[simp, grind =]
theorem matrixToCLM_apply_toLp (A : Matrix I I ℝ) (x : I → ℝ) :
    matrixToCLM A (WithLp.toLp 2 x) = WithLp.toLp 2 (A.mulVec x) := rfl

@[simp, grind =]
theorem matrixToCLM_zero : matrixToCLM (0 : Matrix I I ℝ) = 0 := by
  ext x i
  simp [matrixToCLM_def]

@[simp, grind =]
theorem matrixToCLM_one : matrixToCLM (1 : Matrix I I ℝ) = 1 := by
  ext x i
  simp [matrixToCLM_def]

@[simp, grind =]
theorem matrixToCLM_add (A B : Matrix I I ℝ) :
    matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by
  ext x i
  simp [matrixToCLM_def]

@[simp, grind =]
theorem matrixToCLM_neg (A : Matrix I I ℝ) :
    matrixToCLM (-A) = -matrixToCLM A := by
  ext x i
  simp [matrixToCLM_def]

@[simp, grind =]
theorem matrixToCLM_sub (A B : Matrix I I ℝ) :
    matrixToCLM (A - B) = matrixToCLM A - matrixToCLM B := by
  ext x i
  simp [matrixToCLM_def]

@[simp, grind =]
theorem matrixToCLM_smul (c : ℝ) (A : Matrix I I ℝ) :
    matrixToCLM (c • A) = c • matrixToCLM A := by
  ext x i
  simp [matrixToCLM_def]

@[simp, grind =]
theorem matrixToCLM_mul (A B : Matrix I I ℝ) :
    matrixToCLM (A * B) = matrixToCLM A * matrixToCLM B := by
  ext x i
  simp [matrixToCLM_def]

/-- `matrixToCLM` is injective on `Matrix I I ℝ`. -/
theorem matrixToCLM_injective : Function.Injective (matrixToCLM (I := I)) := by
  intro A B hAB
  apply Matrix.toEuclideanLin.injective
  ext x i
  exact congrArg (fun v : EuclideanSpace ℝ I ↦ v.ofLp i) (DFunLike.congr_fun hAB x)

/-- Euclidean inner product with `matrixToCLM A y` on the right equals the dot product
`x.ofLp ⬝ᵥ A.mulVec y.ofLp`. -/
@[simp, grind =]
theorem inner_matrixToCLM_right (A : Matrix I I ℝ) (x y : EuclideanSpace ℝ I) :
    ⟪x, matrixToCLM A y⟫_ℝ = x.ofLp ⬝ᵥ A.mulVec y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matrixToCLM_apply, star_trivial,
    dotProduct_comm]

/-- Euclidean inner product with `matrixToCLM A x` on the left equals
`A.mulVec x.ofLp ⬝ᵥ y.ofLp`. -/
@[simp, grind =]
theorem inner_matrixToCLM_left (A : Matrix I I ℝ) (x y : EuclideanSpace ℝ I) :
    ⟪matrixToCLM A x, y⟫_ℝ = A.mulVec x.ofLp ⬝ᵥ y.ofLp := by
  rw [real_inner_comm, inner_matrixToCLM_right, dotProduct_comm]

/-- Adjoint of `matrixToCLM A` on `EuclideanSpace ℝ I` equals `matrixToCLM Aᵀ`. -/
@[simp, grind =]
theorem adjoint_matrixToCLM (A : Matrix I I ℝ) :
    (matrixToCLM A).adjoint = matrixToCLM Aᵀ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_matrixToCLM_left, inner_matrixToCLM_right, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

/-- `matrixToCLM A` is self-adjoint if and only if `A` is symmetric. -/
@[simp, grind =]
theorem isSelfAdjoint_matrixToCLM_iff (A : Matrix I I ℝ) :
    IsSelfAdjoint (matrixToCLM A) ↔ A.IsSymm := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_matrixToCLM, matrixToCLM_injective.eq_iff,
    Matrix.IsSymm]

/-- `matrixToCLM A` is Loewner non-negative (`0 ≤ matrixToCLM A`) if and only if `A` is positive
semidefinite. -/
@[simp, grind =]
theorem nonneg_matrixToCLM_iff (A : Matrix I I ℝ) :
    0 ≤ matrixToCLM A ↔ A.PosSemidef := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, matrixToCLM_def,
    LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]

/-- `matrixToCLM A` is a unit in `EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I` if and only if `A`
is a unit in `Matrix I I ℝ`. -/
@[simp, grind =]
theorem isUnit_matrixToCLM_iff (A : Matrix I I ℝ) :
    IsUnit (matrixToCLM A) ↔ IsUnit A := by
  constructor
  · intro hU
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hclm : matrixToCLM A (WithLp.toLp 2 x) = matrixToCLM A (WithLp.toLp 2 y) := by
      rw [matrixToCLM_apply_toLp, matrixToCLM_apply_toLp, hxy]
    obtain ⟨u, hu⟩ := hU
    have hinj : WithLp.toLp 2 x = WithLp.toLp 2 y := by
      calc WithLp.toLp 2 x
          = ((↑u⁻¹ : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) * ↑u) (WithLp.toLp 2 x) := by
            rw [u.inv_mul]; rfl
        _ = (↑u⁻¹ : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
              (matrixToCLM A (WithLp.toLp 2 x)) := by rw [hu]; rfl
        _ = (↑u⁻¹ : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
              (matrixToCLM A (WithLp.toLp 2 y)) := by rw [hclm]
        _ = ((↑u⁻¹ : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) * ↑u) (WithLp.toLp 2 y) := by
            rw [hu]; rfl
        _ = WithLp.toLp 2 y := by rw [u.inv_mul]; rfl
    exact WithLp.toLp_injective 2 hinj
  · rintro ⟨u, rfl⟩
    refine isUnit_iff_exists.mpr ⟨matrixToCLM (↑u⁻¹ : Matrix I I ℝ), ?_, ?_⟩
    · rw [← matrixToCLM_mul, u.mul_inv, matrixToCLM_one]
    · rw [← matrixToCLM_mul, u.inv_mul, matrixToCLM_one]

/-- `matrixToCLM A` is strictly positive on `EuclideanSpace ℝ I` if and only if `A` is positive
definite. -/
@[simp, grind =]
theorem isStrictlyPositive_matrixToCLM_iff (A : Matrix I I ℝ) :
    IsStrictlyPositive (matrixToCLM A) ↔ A.PosDef := by
  rw [IsStrictlyPositive.iff_of_unital, nonneg_matrixToCLM_iff, isUnit_matrixToCLM_iff]
  exact ⟨fun ⟨hpsd, hu⟩ ↦ hpsd.posDef_iff_isUnit.mpr hu,
    fun hpd ↦ ⟨hpd.posSemidef, hpd.isUnit⟩⟩

/-- When `A` is invertible, `Ring.inverse (matrixToCLM A)` equals `matrixToCLM A⁻¹`. -/
theorem ringInverse_matrixToCLM {A : Matrix I I ℝ} (hA : IsUnit A) :
    Ring.inverse (matrixToCLM A) = matrixToCLM A⁻¹ := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  let uCLM : (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)ˣ :=
    { val := matrixToCLM A
      inv := matrixToCLM A⁻¹
      val_inv := by rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv _ hdet, matrixToCLM_one]
      inv_val := by rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul _ hdet, matrixToCLM_one] }
  exact Ring.inverse_unit uCLM

end MatrixToCLM

/-! ### 2. Continuous & Hilbert Direct-Sum Multicontinuum Formulation -/

section HilbertBlockDiag

section Defs

variable {α : Type*} {V : α → Type*}
  [∀ a, NormedAddCommGroup (V a)] [∀ a, InnerProductSpace ℝ (V a)]

/-- Block-diagonal continuous linear operator on the `L²` direct sum `PiLp 2 V` applying `D a` on
each continuum component `a`, modeling the capacity operator `\mathcal{C}` and uncoupled diffusion
operator `\mathcal{D}`. -/
noncomputable def hilbertBlockDiag (D : ∀ a, V a →L[ℝ] V a) : PiLp 2 V →L[ℝ] PiLp 2 V :=
  (PiLp.continuousLinearEquiv 2 ℝ V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a ↦ D a ∘L PiLp.proj (𝕜 := ℝ) 2 V a

/-- Definitional unfolding of `hilbertBlockDiag`. -/
theorem hilbertBlockDiag_def (D : ∀ a, V a →L[ℝ] V a) :
    hilbertBlockDiag D =
      (PiLp.continuousLinearEquiv 2 ℝ V).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun a ↦ D a ∘L PiLp.proj (𝕜 := ℝ) 2 V a := rfl

@[simp, grind =]
theorem hilbertBlockDiag_apply (D : ∀ a, V a →L[ℝ] V a) (u : PiLp 2 V) (a : α) :
    hilbertBlockDiag D u a = D a (u a) := rfl

/-- Composition/multiplication of `hilbertBlockDiag` operators acts blockwise. -/
theorem hilbertBlockDiag_mul (D₁ D₂ : ∀ a, V a →L[ℝ] V a) :
    hilbertBlockDiag (fun a ↦ D₁ a * D₂ a) = hilbertBlockDiag D₁ * hilbertBlockDiag D₂ := by
  ext u a
  simp

@[simp, grind =]
theorem hilbertBlockDiag_zero :
    hilbertBlockDiag (fun a : α ↦ (0 : V a →L[ℝ] V a)) = 0 := by
  ext u a
  simp

@[simp, grind =]
theorem hilbertBlockDiag_one :
    hilbertBlockDiag (fun a : α ↦ (1 : V a →L[ℝ] V a)) = 1 := by
  ext u a
  simp

/-- `hilbertBlockDiag D` is a unit on `PiLp 2 V` if and only if every block `D a` is a unit. -/
@[simp, grind =]
theorem isUnit_hilbertBlockDiag_iff {D : ∀ a, V a →L[ℝ] V a} :
    IsUnit (hilbertBlockDiag D) ↔ ∀ a, IsUnit (D a) := by
  classical
  constructor
  · rintro ⟨u, hu⟩ a
    let ι_a : V a →L[ℝ] PiLp 2 V :=
      { toLinearMap := (WithLp.linearEquiv 2 ℝ (∀ b, V b)).symm.toLinearMap ∘ₗ
          LinearMap.single ℝ V a
        cont := (PiLp.continuous_toLp 2 V).comp (continuous_pi fun b ↦ by
          by_cases hba : b = a
          · subst hba
            have hid : (fun x : V b ↦ (LinearMap.single ℝ V b x) b) = fun x ↦ x := by
              ext x; simp
            rw [hid]
            exact continuous_id'
          · have h0 : (fun x : V a ↦ (LinearMap.single ℝ V a x) b) = fun _ ↦ 0 := by
              ext x; simp [Pi.single_eq_of_ne hba]
            rw [h0]
            exact continuous_const) }
    have hι_apply (x : V a) (b : α) : ι_a x b = Pi.single a x b := rfl
    let E : V a →L[ℝ] V a := PiLp.proj (𝕜 := ℝ) 2 V a ∘L (↑u⁻¹ : PiLp 2 V →L[ℝ] PiLp 2 V) ∘L ι_a
    have hleft : E * D a = 1 := by
      ext x
      have hDι : hilbertBlockDiag D (ι_a x) = ι_a (D a x) := by
        ext b
        by_cases hba : b = a
        · subst hba
          simp [hι_apply]
        · simp [hι_apply, Pi.single_eq_of_ne hba]
      have h1 : (↑u⁻¹ : PiLp 2 V →L[ℝ] PiLp 2 V) (hilbertBlockDiag D (ι_a x)) = ι_a x := by
        rw [← hu]
        exact DFunLike.congr_fun u.inv_mul (ι_a x)
      rw [hDι] at h1
      simpa [E, hι_apply] using congrArg (fun w : PiLp 2 V ↦ w a) h1
    have hright : D a * E = 1 := by
      ext y
      have h2 : hilbertBlockDiag D ((↑u⁻¹ : PiLp 2 V →L[ℝ] PiLp 2 V) (ι_a y)) = ι_a y := by
        rw [← hu]
        exact DFunLike.congr_fun u.mul_inv (ι_a y)
      simpa [E, hι_apply] using congrArg (fun w : PiLp 2 V ↦ w a) h2
    exact isUnit_iff_exists.mpr ⟨E, hright, hleft⟩
  · intro hD
    refine isUnit_iff_exists.mpr ⟨hilbertBlockDiag fun a ↦ Ring.inverse (D a), ?_, ?_⟩
    · rw [← hilbertBlockDiag_mul]
      have h1 : (fun a ↦ D a * Ring.inverse (D a)) = fun _ ↦ 1 :=
        funext fun a ↦ Ring.mul_inverse_cancel (D a) (hD a)
      rw [h1, hilbertBlockDiag_one]
    · rw [← hilbertBlockDiag_mul]
      have h2 : (fun a ↦ Ring.inverse (D a) * D a) = fun _ ↦ 1 :=
        funext fun a ↦ Ring.inverse_mul_cancel (D a) (hD a)
      rw [h2, hilbertBlockDiag_one]

end Defs

section FintypeBlockDiag

variable {α : Type*} [Fintype α] {V : α → Type*}
  [∀ a, NormedAddCommGroup (V a)] [∀ a, InnerProductSpace ℝ (V a)]

/-- Inner-product expansion of `hilbertBlockDiag D` as the sum of component inner products. -/
theorem inner_hilbertBlockDiag_right (D : ∀ a, V a →L[ℝ] V a) (u v : PiLp 2 V) :
    ⟪u, hilbertBlockDiag D v⟫_ℝ = ∑ a, ⟪u a, D a (v a)⟫_ℝ := by
  simp [PiLp.inner_apply]

section CompleteBlockDiag

variable [∀ a, CompleteSpace (V a)]

/-- Adjoint of `hilbertBlockDiag D` on `PiLp 2 V` is componentwise `hilbertBlockDiag (D ·)†`. -/
@[simp, grind =]
theorem adjoint_hilbertBlockDiag (D : ∀ a, V a →L[ℝ] V a) :
    (hilbertBlockDiag D).adjoint = hilbertBlockDiag fun a ↦ (D a).adjoint := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [PiLp.inner_apply, hilbertBlockDiag_apply, ContinuousLinearMap.adjoint_inner_left]

/-- `hilbertBlockDiag D` is self-adjoint on `PiLp 2 V` if and only if each block `D a` is
self-adjoint. -/
@[simp, grind =]
theorem isSelfAdjoint_hilbertBlockDiag_iff {D : ∀ a, V a →L[ℝ] V a} :
    IsSelfAdjoint (hilbertBlockDiag D) ↔ ∀ a, IsSelfAdjoint (D a) := by
  classical
  simp_rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_hilbertBlockDiag]
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · ext x
    have ha := congrArg (fun w : PiLp 2 V ↦ w a) (DFunLike.congr_fun h (PiLp.single 2 a x))
    simpa only [hilbertBlockDiag_apply, PiLp.single_eq_same] using ha
  · ext u a
    simp [h a]

/-- `hilbertBlockDiag D` is Loewner non-negative (`0 ≤ hilbertBlockDiag D`) if and only if each
block `D a` satisfies `0 ≤ D a`. -/
@[simp, grind =]
theorem nonneg_hilbertBlockDiag_iff {D : ∀ a, V a →L[ℝ] V a} :
    0 ≤ hilbertBlockDiag D ↔ ∀ a, 0 ≤ D a := by
  classical
  simp_rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  rw [isSelfAdjoint_hilbertBlockDiag_iff]
  refine ⟨fun ⟨hsa, hpos⟩ a ↦ ⟨hsa a, fun x ↦ ?_⟩, fun h ↦ ⟨fun a ↦ (h a).1, fun u ↦ ?_⟩⟩
  · have hx := hpos (PiLp.single 2 a x)
    rw [PiLp.inner_apply, Finset.sum_eq_single a] at hx
    · simpa only [hilbertBlockDiag_apply, PiLp.single_eq_same] using hx
    · intro b _ hba
      have hs : (PiLp.single 2 a x : PiLp 2 V) b = 0 := Pi.single_eq_of_ne hba x
      rw [hilbertBlockDiag_apply, hs, map_zero, inner_zero_left]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun a _ ↦ (h a).2 (u a)

/-- `hilbertBlockDiag D` is strictly positive on `PiLp 2 V` if and only if each block `D a` is
strictly positive (`c_\alpha \ge c_{0,\alpha} > 0` in the multicontinuum physical assumptions). -/
@[simp, grind =]
theorem isStrictlyPositive_hilbertBlockDiag_iff {D : ∀ a, V a →L[ℝ] V a} :
    IsStrictlyPositive (hilbertBlockDiag D) ↔ ∀ a, IsStrictlyPositive (D a) := by
  simp_rw [IsStrictlyPositive.iff_of_unital]
  rw [nonneg_hilbertBlockDiag_iff, isUnit_hilbertBlockDiag_iff, forall_and]

end CompleteBlockDiag

end FintypeBlockDiag

end HilbertBlockDiag

section HilbertCouplingAndEvolution

section CouplingDefs

variable {α : Type*} [Fintype α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inter-continuum exchange operator `\mathcal{Q}` on `PiLp 2 (fun _ : α ↦ H)` defined by
`(\mathcal{Q} u)_\alpha = \sum_{\beta \neq \alpha} \sigma_{\alpha\beta} (u_\alpha - u_\beta)`. -/
noncomputable def hilbertCouplingOp (σ : α → α → (H →L[ℝ] H)) :
    PiLp 2 (fun _ : α ↦ H) →L[ℝ] PiLp 2 (fun _ : α ↦ H) := by
  classical
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a ↦
      ∑ b ∈ Finset.univ.erase a,
        (σ a b).comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : α ↦ H) a - PiLp.proj (𝕜 := ℝ) 2 (fun _ : α ↦ H) b)

/-- Coupled multicontinuum operator `\mathcal{A} = \mathcal{D} + \mathcal{Q}` on
`PiLp 2 (fun _ : α ↦ H)`. -/
noncomputable def hilbertMulticontinuumOp (D : α → (H →L[ℝ] H)) (σ : α → α → (H →L[ℝ] H)) :
    PiLp 2 (fun _ : α ↦ H) →L[ℝ] PiLp 2 (fun _ : α ↦ H) :=
  hilbertBlockDiag D + hilbertCouplingOp σ

/-- Definitional unfolding of `hilbertMulticontinuumOp`. -/
theorem hilbertMulticontinuumOp_def (D : α → (H →L[ℝ] H)) (σ : α → α → (H →L[ℝ] H)) :
    hilbertMulticontinuumOp D σ = hilbertBlockDiag D + hilbertCouplingOp σ := rfl

section DecidableCoupling

variable [DecidableEq α]

/-- Explicit formula for `hilbertCouplingOp` over a decidable continuum index type. -/
theorem hilbertCouplingOp_def (σ : α → α → (H →L[ℝ] H)) :
    hilbertCouplingOp σ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun a ↦
          ∑ b ∈ Finset.univ.erase a,
            (σ a b).comp
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : α ↦ H) a -
                PiLp.proj (𝕜 := ℝ) 2 (fun _ : α ↦ H) b) := by
  dsimp only [hilbertCouplingOp]
  congr 1
  ext u a
  rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
    FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b
  simp only [Finset.mem_erase, Finset.mem_univ]

@[simp, grind =]
theorem hilbertCouplingOp_apply (σ : α → α → (H →L[ℝ] H))
    (u : PiLp 2 (fun _ : α ↦ H)) (a : α) :
    hilbertCouplingOp σ u a = ∑ b ∈ Finset.univ.erase a, σ a b (u a - u b) := by
  rw [hilbertCouplingOp_def]
  simp

/-- Block-matrix row decomposition of `\mathcal{Q}` matching the diagonal sum
`(\sum_{\beta \neq \alpha} \sigma_{\alpha\beta}) u_\alpha` minus off-diagonal terms
`\sum_{\beta \neq \alpha} \sigma_{\alpha\beta} u_\beta`. -/
theorem hilbertCouplingOp_apply_diag_sub_offDiag (σ : α → α → (H →L[ℝ] H))
    (u : PiLp 2 (fun _ : α ↦ H)) (a : α) :
    hilbertCouplingOp σ u a =
      (∑ b ∈ Finset.univ.erase a, σ a b) (u a) -
        ∑ b ∈ Finset.univ.erase a, σ a b (u b) := by
  rw [hilbertCouplingOp_apply, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ map_sub (σ a b) (u a) (u b)

@[simp, grind =]
theorem hilbertMulticontinuumOp_apply (D : α → (H →L[ℝ] H)) (σ : α → α → (H →L[ℝ] H))
    (u : PiLp 2 (fun _ : α ↦ H)) (a : α) :
    hilbertMulticontinuumOp D σ u a =
      D a (u a) + ∑ b ∈ Finset.univ.erase a, σ a b (u a - u b) := by
  rw [hilbertMulticontinuumOp_def]
  change (hilbertBlockDiag D u + hilbertCouplingOp σ u) a =
    D a (u a) + ∑ b ∈ Finset.univ.erase a, σ a b (u a - u b)
  rw [PiLp.add_apply, hilbertBlockDiag_apply, hilbertCouplingOp_apply]

private lemma sum_univ_sum_erase_swap {β : Type*} [AddCommMonoid β] (f : α → α → β) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a, f a b =
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, f b a := by
  have hfilter (c : α) : Finset.univ.erase c = Finset.univ.filter (· ≠ c) := by
    ext d
    simp [Finset.mem_erase]
  simp_rw [hfilter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

/-- Pairwise bilinear identity for `hilbertCouplingOp σ` under exchange symmetry
`\sigma_{\alpha\beta} = \sigma_{\beta\alpha}`. -/
theorem inner_hilbertCouplingOp (σ : α → α → (H →L[ℝ] H))
    (hσ_symm : ∀ a b, σ a b = σ b a) (u v : PiLp 2 (fun _ : α ↦ H)) :
    ⟪v, hilbertCouplingOp σ u⟫_ℝ =
      (1 / 2 : ℝ) * ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪v a - v b, σ a b (u a - u b)⟫_ℝ := by
  have h1 : ⟪v, hilbertCouplingOp σ u⟫_ℝ =
      ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪v a, σ a b (u a - u b)⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hilbertCouplingOp_apply, inner_sum]
  have h2 : ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪v a, σ a b (u a - u b)⟫_ℝ =
      ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪-v b, σ a b (u a - u b)⟫_ℝ := by
    rw [sum_univ_sum_erase_swap (fun a b ↦ ⟪v a, σ a b (u a - u b)⟫_ℝ)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : u b - u a = -(u a - u b) := by abel
    rw [hσ_symm b a, hsub, map_neg, inner_neg_right, inner_neg_left]
  have hsum : 2 * ⟪v, hilbertCouplingOp σ u⟫_ℝ =
      ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪v a - v b, σ a b (u a - u b)⟫_ℝ := by
    calc 2 * ⟪v, hilbertCouplingOp σ u⟫_ℝ
        = ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪v a, σ a b (u a - u b)⟫_ℝ +
            ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪-v b, σ a b (u a - u b)⟫_ℝ := by linarith [h1, h2]
      _ = ∑ a, ∑ b ∈ Finset.univ.erase a,
            (⟪v a, σ a b (u a - u b)⟫_ℝ + ⟪-v b, σ a b (u a - u b)⟫_ℝ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪v a - v b, σ a b (u a - u b)⟫_ℝ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← inner_add_left, ← sub_eq_add_neg]
  linarith

/-- Exact pairwise coupling energy identity
`⟪u, \mathcal{Q} u⟫ = (1 / 2) \sum_\alpha \sum_{\beta \neq \alpha}
⟪u_\alpha - u_\beta, \sigma_{\alpha\beta}(u_\alpha - u_\beta)⟫`. -/
theorem inner_hilbertCouplingOp_self (σ : α → α → (H →L[ℝ] H))
    (hσ_symm : ∀ a b, σ a b = σ b a) (u : PiLp 2 (fun _ : α ↦ H)) :
    ⟪u, hilbertCouplingOp σ u⟫_ℝ =
      (1 / 2 : ℝ) * ∑ a, ∑ b ∈ Finset.univ.erase a, ⟪u a - u b, σ a b (u a - u b)⟫_ℝ :=
  inner_hilbertCouplingOp σ hσ_symm u u

end DecidableCoupling

section CompleteCoupling

variable [CompleteSpace H]

/-- Under `\sigma_{\alpha\beta} = \sigma_{\beta\alpha}` and componentwise self-adjointness of
`\sigma_{\alpha\beta}`, the coupling operator `hilbertCouplingOp σ` is self-adjoint. -/
theorem isSelfAdjoint_hilbertCouplingOp {σ : α → α → (H →L[ℝ] H)}
    (hσ_symm : ∀ a b, σ a b = σ b a) (hσ_sa : ∀ a b, IsSelfAdjoint (σ a b)) :
    IsSelfAdjoint (hilbertCouplingOp σ) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [real_inner_comm, inner_hilbertCouplingOp σ hσ_symm u v,
    inner_hilbertCouplingOp σ hσ_symm v u]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hadj : (σ a b).adjoint = σ a b := ContinuousLinearMap.isSelfAdjoint_iff'.mp (hσ_sa a b)
  calc ⟪v a - v b, σ a b (u a - u b)⟫_ℝ
      = ⟪(σ a b).adjoint (v a - v b), u a - u b⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left (σ a b) (u a - u b) (v a - v b)).symm
    _ = ⟪σ a b (v a - v b), u a - u b⟫_ℝ := by rw [hadj]
    _ = ⟪u a - u b, σ a b (v a - v b)⟫_ℝ := real_inner_comm _ _

/-- Under `\sigma_{\alpha\beta} = \sigma_{\beta\alpha} \ge 0`, the coupling operator `\mathcal{Q}`
satisfies `0 ≤ hilbertCouplingOp σ`. -/
theorem nonneg_hilbertCouplingOp {σ : α → α → (H →L[ℝ] H)}
    (hσ_symm : ∀ a b, σ a b = σ b a) (hσ_pos : ∀ a b, 0 ≤ σ a b) :
    0 ≤ hilbertCouplingOp σ := by
  classical
  have hpos (a b : α) : (σ a b).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (hσ_pos a b)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hilbertCouplingOp hσ_symm (fun a b ↦ (hpos a b).isSelfAdjoint), fun u ↦ ?_⟩
  rw [real_inner_comm, inner_hilbertCouplingOp_self σ hσ_symm u]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
  exact (hpos a b).inner_nonneg_right (u a - u b)

/-- Under `0 ≤ D a` and `\sigma_{\alpha\beta} = \sigma_{\beta\alpha} \ge 0`, the coupled
multicontinuum operator `\mathcal{A} = \mathcal{D} + \mathcal{Q}` is self-adjoint and Loewner
non-negative (`0 ≤ hilbertMulticontinuumOp D σ`). -/
theorem nonneg_hilbertMulticontinuumOp {D : α → (H →L[ℝ] H)} {σ : α → α → (H →L[ℝ] H)}
    (hD : ∀ a, 0 ≤ D a) (hσ_symm : ∀ a b, σ a b = σ b a) (hσ_pos : ∀ a b, 0 ≤ σ a b) :
    0 ≤ hilbertMulticontinuumOp D σ :=
  add_nonneg (nonneg_hilbertBlockDiag_iff.mpr hD) (nonneg_hilbertCouplingOp hσ_symm hσ_pos)

/-- When each diffusion block `D a` is strictly positive (`k_\alpha \ge k_{0,\alpha} > 0` on
spaces with Poincaré inequality) and `\sigma_{\alpha\beta} = \sigma_{\beta\alpha} \ge 0`, the
coupled operator `\mathcal{A} = \mathcal{D} + \mathcal{Q}` is strictly positive. -/
theorem isStrictlyPositive_hilbertMulticontinuumOp {D : α → (H →L[ℝ] H)} {σ : α → α → (H →L[ℝ] H)}
    (hD : ∀ a, IsStrictlyPositive (D a)) (hσ_symm : ∀ a b, σ a b = σ b a)
    (hσ_pos : ∀ a b, 0 ≤ σ a b) :
    IsStrictlyPositive (hilbertMulticontinuumOp D σ) := by
  have hD_sp : IsStrictlyPositive (hilbertBlockDiag D) :=
    isStrictlyPositive_hilbertBlockDiag_iff.mpr hD
  obtain ⟨_, c, hc, hcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hD_sp
  have hQ_pos : (hilbertCouplingOp σ).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_hilbertCouplingOp hσ_symm hσ_pos)
  have hA_pos : (hilbertMulticontinuumOp D σ).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp
      (nonneg_hilbertMulticontinuumOp (fun a ↦ (hD a).nonneg) hσ_symm hσ_pos)
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hA_pos.isSelfAdjoint, c, hc, fun u ↦ ?_⟩
  have hQu : 0 ≤ ⟪u, hilbertCouplingOp σ u⟫_ℝ := hQ_pos.inner_nonneg_right u
  have hDu : c * ‖u‖ ^ 2 ≤ ⟪u, hilbertBlockDiag D u⟫_ℝ := by
    simpa only [RCLike.re_to_real] using hcoer u
  change c * ‖u‖ ^ 2 ≤ ⟪u, hilbertBlockDiag D u + hilbertCouplingOp σ u⟫_ℝ
  rw [inner_add_right]
  linarith

end CompleteCoupling

end CouplingDefs

end HilbertCouplingAndEvolution

section EvolutionAndPDE1D

/-- Abstract Hilbert-space evolution equation `\mathcal{C} \frac{du}{dt} + \mathcal{A} u = f(t)`
on `(0, T]` corresponding to the continuous/weak multicontinuum system. -/
def IsMulticontinuumEvolution {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C A : W →L[ℝ] W) (f : ℝ → W) (u : ℝ → W) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∃ u' : W, HasDerivAt u u' t ∧ C u' + A (u t) = f t

/-- Definitional unfolding of `IsMulticontinuumEvolution`. -/
theorem isMulticontinuumEvolution_def {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C A : W →L[ℝ] W) (f : ℝ → W) (u : ℝ → W) (T : ℝ) :
    IsMulticontinuumEvolution C A f u T ↔
      ∀ t ∈ Ioc 0 T, ∃ u' : W, HasDerivAt u u' t ∧ C u' + A (u t) = f t := Iff.rfl

@[simp, grind =]
theorem isMulticontinuumEvolution_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C A : W →L[ℝ] W} {f : ℝ → W} {u : ℝ → W} {T : ℝ} :
    IsMulticontinuumEvolution C A f u T ↔
      ∀ t ∈ Ioc 0 T, ∃ u' : W, HasDerivAt u u' t ∧ C u' + A (u t) = f t := Iff.rfl

/-- Homogeneous Neumann boundary conditions `- k_\alpha u_\alpha'(x_0) = 0` and
`- k_\alpha u_\alpha'(x_1) = 0` at the endpoints of a 1D computational interval `[x₀, x₁]` for
each continuum `\alpha`. -/
def IsHomogeneousNeumannBC1D {α : Type*} (k u : α → ℝ → ℝ) (x₀ x₁ : ℝ) : Prop :=
  ∀ a : α, -k a x₀ * deriv (u a) x₀ = 0 ∧ -k a x₁ * deriv (u a) x₁ = 0

/-- Definitional unfolding of `IsHomogeneousNeumannBC1D`. -/
theorem isHomogeneousNeumannBC1D_def {α : Type*} (k u : α → ℝ → ℝ) (x₀ x₁ : ℝ) :
    IsHomogeneousNeumannBC1D k u x₀ x₁ ↔
      ∀ a : α, -k a x₀ * deriv (u a) x₀ = 0 ∧ -k a x₁ * deriv (u a) x₁ = 0 := Iff.rfl

@[simp, grind =]
theorem isHomogeneousNeumannBC1D_iff {α : Type*} {k u : α → ℝ → ℝ} {x₀ x₁ : ℝ} :
    IsHomogeneousNeumannBC1D k u x₀ x₁ ↔
      ∀ a : α, -k a x₀ * deriv (u a) x₀ = 0 ∧ -k a x₁ * deriv (u a) x₁ = 0 := Iff.rfl

private lemma continuousOn_sum_finset {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) =
        fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **1D Multicontinuum PDE Integration-by-Parts Identity**: on `[x₀, x₁]` (`x₀ < x₁`), for states
`u` satisfying homogeneous Neumann boundary conditions `-k_\alpha u_\alpha' = 0` at `x₀, x₁` and
symmetric exchange coefficients `\sigma_{\alpha\beta} = \sigma_{\beta\alpha}`, testing the spatial
PDE operator `-(k_\alpha u_\alpha')' + \sum_{\beta \neq \alpha} \sigma_{\alpha\beta}(u_\alpha -
u_\beta)` against `v` equals the symmetric Dirichlet-plus-coupling bilinear form. -/
theorem pdeMulticontinuum1D_ibp {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (k : α → ℝ → ℝ) (σ : α → α → ℝ → ℝ) (u v : α → ℝ → ℝ)
    (hσ_symm : ∀ a b x, σ a b x = σ b a x)
    (hflux_diff : ∀ a, ∀ x ∈ Icc x₀ x₁, DifferentiableAt ℝ (fun y ↦ k a y * deriv (u a) y) x)
    (hflux_deriv_cont : ∀ a, ContinuousOn (deriv (fun y ↦ k a y * deriv (u a) y)) (Icc x₀ x₁))
    (hu_cont : ∀ a, ContinuousOn (u a) (Icc x₀ x₁))
    (hv_diff : ∀ a, ∀ x ∈ Icc x₀ x₁, DifferentiableAt ℝ (v a) x)
    (hv_deriv_cont : ∀ a, ContinuousOn (deriv (v a)) (Icc x₀ x₁))
    (hσ_cont : ∀ a b, ContinuousOn (σ a b) (Icc x₀ x₁))
    (hbc : IsHomogeneousNeumannBC1D k u x₀ x₁) :
    (∑ a : α, ∫ x in x₀..x₁,
        (-deriv (fun y ↦ k a y * deriv (u a) y) x +
          ∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x)) * v a x) =
      (∑ a : α, ∫ x in x₀..x₁, k a x * deriv (u a) x * deriv (v a) x) +
        (1 / 2 : ℝ) * ∑ a : α, ∑ b ∈ Finset.univ.erase a,
          ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * (v a x - v b x) := by
  have huIcc : uIcc x₀ x₁ = Icc x₀ x₁ := uIcc_of_le hx.le
  have hv_cont (a : α) : ContinuousOn (v a) (Icc x₀ x₁) :=
    fun x hxm ↦ (hv_diff a x hxm).continuousAt.continuousWithinAt
  have hdiff_ibp (a : α) :
      ∫ x in x₀..x₁, -deriv (fun y ↦ k a y * deriv (u a) y) x * v a x =
        ∫ x in x₀..x₁, k a x * deriv (u a) x * deriv (v a) x := by
    let q : ℝ → ℝ := fun y ↦ -k a y * deriv (u a) y
    have hq_eq : q = fun y ↦ -(k a y * deriv (u a) y) := by ext y; ring
    have hq_deriv : ∀ x ∈ uIcc x₀ x₁, HasDerivAt q (-deriv (fun y ↦ k a y * deriv (u a) y) x) x :=
      fun x hxm ↦ by
        rw [hq_eq]
        exact (hflux_diff a x (huIcc ▸ hxm)).hasDerivAt.neg
    have hv_has : ∀ x ∈ uIcc x₀ x₁, HasDerivAt (v a) (deriv (v a) x) x :=
      fun x hxm ↦ (hv_diff a x (huIcc ▸ hxm)).hasDerivAt
    have hq'_int : IntervalIntegrable (fun x ↦ -deriv (fun y ↦ k a y * deriv (u a) y) x)
        volume x₀ x₁ :=
      (ContinuousOn.intervalIntegrable (huIcc ▸ (hflux_deriv_cont a).neg))
    have hv'_int : IntervalIntegrable (deriv (v a)) volume x₀ x₁ :=
      ContinuousOn.intervalIntegrable (huIcc ▸ hv_deriv_cont a)
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub hq_deriv hv_has hq'_int hv'_int
    obtain ⟨hbc₀, hbc₁⟩ := hbc a
    have hq₀ : q x₀ = 0 := hbc₀
    have hq₁ : q x₁ = 0 := hbc₁
    rw [hq₀, hq₁, zero_mul, zero_mul, sub_self] at hibp
    have hq_int : IntervalIntegrable (fun x ↦ -deriv (fun y ↦ k a y * deriv (u a) y) x * v a x)
        volume x₀ x₁ := hq'_int.mul_continuousOn (huIcc ▸ hv_cont a)
    have hkv_int : IntervalIntegrable (fun x ↦ q x * deriv (v a) x) volume x₀ x₁ := by
      have hq_cont : ContinuousOn q (uIcc x₀ x₁) := fun x hxm ↦
        (hq_deriv x hxm).continuousAt.continuousWithinAt
      exact hv'_int.continuousOn_mul hq_cont
    rw [intervalIntegral.integral_add hq_int hkv_int] at hibp
    have hneg_int : ∫ x in x₀..x₁, q x * deriv (v a) x =
        -∫ x in x₀..x₁, k a x * deriv (u a) x * deriv (v a) x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [q]
      ring
    linarith
  have hsplit (a : α) :
      ∫ x in x₀..x₁,
        (-deriv (fun y ↦ k a y * deriv (u a) y) x +
          ∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x)) * v a x =
        (∫ x in x₀..x₁, -deriv (fun y ↦ k a y * deriv (u a) y) x * v a x) +
          ∑ b ∈ Finset.univ.erase a,
            ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x := by
    have h1_int : IntervalIntegrable
        (fun x ↦ -deriv (fun y ↦ k a y * deriv (u a) y) x * v a x) volume x₀ x₁ :=
      (ContinuousOn.intervalIntegrable (huIcc ▸ (hflux_deriv_cont a).neg)).mul_continuousOn
        (huIcc ▸ hv_cont a)
    have hterm_cont (b : α) :
        ContinuousOn (fun x ↦ σ a b x * (u a x - u b x) * v a x) (uIcc x₀ x₁) := by
      rw [huIcc]
      exact ((hσ_cont a b).mul ((hu_cont a).sub (hu_cont b))).mul (hv_cont a)
    have h2_int : IntervalIntegrable
        (fun x ↦ (∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x)) * v a x) volume x₀ x₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact (continuousOn_sum_finset fun b _ ↦
        (hσ_cont a b).mul ((hu_cont a).sub (hu_cont b))).mul (hv_cont a)
    have heq : (fun x ↦ (-deriv (fun y ↦ k a y * deriv (u a) y) x +
          ∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x)) * v a x) =
        fun x ↦ -deriv (fun y ↦ k a y * deriv (u a) y) x * v a x +
          (∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x)) * v a x := by
      ext x; ring
    rw [heq, intervalIntegral.integral_add h1_int h2_int]
    congr 1
    have hsum_mul : (fun x ↦ (∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x)) * v a x) =
        fun x ↦ ∑ b ∈ Finset.univ.erase a, σ a b x * (u a x - u b x) * v a x := by
      ext x; rw [Finset.sum_mul]
    rw [hsum_mul, intervalIntegral.integral_finsetSum]
    intro b _
    exact ContinuousOn.intervalIntegrable (hterm_cont b)
  simp_rw [hsplit, hdiff_ibp, Finset.sum_add_distrib]
  congr 1
  have hTermInt (a b : α) :
      IntervalIntegrable (fun x ↦ σ a b x * (u a x - u b x) * v a x) volume x₀ x₁ :=
    ContinuousOn.intervalIntegrable <| by
      rw [huIcc]
      exact ((hσ_cont a b).mul ((hu_cont a).sub (hu_cont b))).mul (hv_cont a)
  have hTermIntNeg (a b : α) :
      IntervalIntegrable (fun x ↦ -(σ a b x * (u a x - u b x) * v b x)) volume x₀ x₁ :=
    ContinuousOn.intervalIntegrable <| by
      rw [huIcc]
      exact (((hσ_cont a b).mul ((hu_cont a).sub (hu_cont b))).mul (hv_cont b)).neg
  have hswap :
      (∑ a : α, ∑ b ∈ Finset.univ.erase a, ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x) =
        ∑ a : α, ∑ b ∈ Finset.univ.erase a,
          ∫ x in x₀..x₁, -(σ a b x * (u a x - u b x) * v b x) := by
    rw [sum_univ_sum_erase_swap
      (fun a b ↦ ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hσ_symm b a x]
    ring
  have hdouble :
      2 * (∑ a : α, ∑ b ∈ Finset.univ.erase a,
          ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x) =
        ∑ a : α, ∑ b ∈ Finset.univ.erase a,
          ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * (v a x - v b x) := by
    calc 2 * (∑ a : α, ∑ b ∈ Finset.univ.erase a,
            ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x)
        = (∑ a : α, ∑ b ∈ Finset.univ.erase a,
            ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x) +
          (∑ a : α, ∑ b ∈ Finset.univ.erase a,
            ∫ x in x₀..x₁, -(σ a b x * (u a x - u b x) * v b x)) := by linarith [hswap]
      _ = ∑ a : α, ∑ b ∈ Finset.univ.erase a,
            ((∫ x in x₀..x₁, σ a b x * (u a x - u b x) * v a x) +
              (∫ x in x₀..x₁, -(σ a b x * (u a x - u b x) * v b x))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ a : α, ∑ b ∈ Finset.univ.erase a,
            ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * (v a x - v b x) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← intervalIntegral.integral_add (hTermInt a b) (hTermIntNeg a b)]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          ring
  linarith

/-- Non-negativity of the 1D multicontinuum spatial energy functional when `x₀ < x₁`,
`0 ≤ k_\alpha`, and `0 ≤ \sigma_{\alpha\beta}`. -/
theorem pdeMulticontinuum1D_energy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (k : α → ℝ → ℝ) (σ : α → α → ℝ → ℝ) (u : α → ℝ → ℝ)
    (hk_pos : ∀ a, ∀ x ∈ Icc x₀ x₁, 0 ≤ k a x)
    (hσ_pos : ∀ a b, ∀ x ∈ Icc x₀ x₁, 0 ≤ σ a b x) :
    0 ≤ (∑ a : α, ∫ x in x₀..x₁, k a x * deriv (u a) x * deriv (u a) x) +
      (1 / 2 : ℝ) * ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        ∫ x in x₀..x₁, σ a b x * (u a x - u b x) * (u a x - u b x) := by
  refine add_nonneg (Finset.sum_nonneg fun a _ ↦ ?_)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_))
  · refine intervalIntegral.integral_nonneg hx.le fun x hxm ↦ ?_
    have hsq : k a x * deriv (u a) x * deriv (u a) x = k a x * (deriv (u a) x) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (hk_pos a x hxm) (sq_nonneg _)
  · refine intervalIntegral.integral_nonneg hx.le fun x hxm ↦ ?_
    have hsq : σ a b x * (u a x - u b x) * (u a x - u b x) =
        σ a b x * (u a x - u b x) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (hσ_pos a b x hxm) (sq_nonneg _)

end EvolutionAndPDE1D

end Papers.arxiv_2404_16576
