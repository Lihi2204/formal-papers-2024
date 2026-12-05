module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v1), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Coordinate Chart Metrics and Levi-Civita Connection Formulas

This module develops coordinate-chart metric, vector-field, partial-derivative, and Levi-Civita
connection infrastructure on any open subset `U : TopologicalSpace.Opens (Fin n → ℝ)` modelled on
`𝓘(ℝ, Fin n → ℝ)`. It supports the explicit Minkowski, Gödel, Schwarzschild, and modified-gravity
spacetime examples in Blixt, Jiménez Cano, and Wojnar, *Foliation-generating observers under
Lorentz transformations* (`arXiv:2408.16513v1`), using the canonical
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, `g.leviCivitaConnection`,
`TauCeti.Manifold.divVec`, and `TauCeti.Manifold.IsLorentzianMetric` carriers under standard Lean
axioms.

## Main declarations

* `matrixBilinCLM`, `chartMetricOfMatrix`, `chartMetricOfDiag`: smooth symmetric nondegenerate
  metrics on open chart domains `U : TopologicalSpace.Opens (Fin n → ℝ)` built from smooth matrix
  or diagonal fields.
* `chartTangentEquiv`, `chartCoordBasis`: canonical identification of `TangentSpace` on `U` with
  `Fin n → ℝ` and its coordinate basis.
* `chartVecSection`, `chartCoordSection`, `mlieBracket_chartCoordSection`: smooth coordinate
  vector fields and vanishing Lie brackets of coordinate basis fields.
* `partialDeriv`, `mvfderiv_chart_eq_fderiv`, `mvfderiv_chart_basis`, `partialDeriv_eq_deriv`:
  coordinate partial derivatives and their bridge to `mvfderiv` and 1D `HasDerivAt`.
* `lowerVec`, `chartMetricOfMatrix_covDeriv_basis`, `chartMetricOfMatrix_covDeriv_sub_comm`,
  `chartMetricOfMatrix_covDeriv_add_comm`, `chartMetricOfMatrix_const_covDeriv`,
  `chartMetricOfMatrix_const_divVec`, `chartMetricOfMatrix_divVec`,
  `chartMetricOfMatrix_divVec_explicit`, `chartMetricOfMatrix_diag_covDeriv_basis`,
  `chartMetricOfMatrix_diag_divVec`, `chartMetricOfDiag_covDeriv_basis`,
  `chartMetricOfDiag_divVec`: master coordinate formulas for the Levi-Civita connection and
  divergence of `chartMetricOfMatrix` and `chartMetricOfDiag`.
* `minkowskiMatrix4`, `minkowskiMetric4`, `isLorentzianMetric_minkowskiMetric4`,
  `isLorentzianMetric_of_frame`, `isLorentzianMetric_of_tetrad4`,
  `isLorentzianMetric_chartMetricOfDiag`: 4D Minkowski metric and pointwise Lorentzian-signature
  criteria for general coordinate metrics.

## Source correspondence

Infrastructure supporting the coordinate-chart examples in
`mainv2.tex` (`arXiv:2408.16513v1`), Sections 2.2.1 and 4.1–4.4.

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### 1. Bilinear Forms from Matrices and Coordinate Tangent Trivializations -/

section MatrixBilin

variable {n : ℕ}

/-- The continuous bilinear form on `Fin n → ℝ` associated with an `n × n` real matrix `A`:
`(v, w) ↦ ∑ i, ∑ j, A i j * v i * w j`. -/
def matrixBilinCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    A i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)

/-- Evaluation of `matrixBilinCLM A` on vectors `v, w : Fin n → ℝ`. -/
@[simp]
theorem matrixBilinCLM_apply (A : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    matrixBilinCLM A v w = ∑ i : Fin n, ∑ j : Fin n, A i j * v i * w j := by
  simp only [matrixBilinCLM, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]

/-- Evaluation of `matrixBilinCLM A` on standard basis vectors recovers the matrix entry `A μ ν`. -/
theorem matrixBilinCLM_apply_single (A : Matrix (Fin n) (Fin n) ℝ) (μ ν : Fin n) :
    matrixBilinCLM A (Pi.single μ 1) (Pi.single ν 1) = A μ ν := by
  simp [Pi.single_apply]

/-- A symmetric matrix defines a symmetric bilinear form. -/
theorem matrixBilinCLM_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (matrixBilinCLM A).toBilinForm.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilinCLM_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j]
  ring

/-- A matrix with nonzero determinant defines a nondegenerate bilinear form. -/
theorem matrixBilinCLM_nondegenerate {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    (matrixBilinCLM A).toBilinForm.Nondegenerate := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hunitT : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hunit
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · have hmul : Aᵀ.mulVec v = 0 := by
      ext j
      have hj := hv (Pi.single j 1)
      simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilinCLM_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero] at hj
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hj
    have hinv := congrArg (fun u ↦ Aᵀ⁻¹.mulVec u) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Aᵀ hunitT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hinv
  · have hmul : A.mulVec w = 0 := by
      ext i
      have hi := hw (Pi.single i 1)
      simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilinCLM_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    have hinv := congrArg (fun u ↦ A⁻¹.mulVec u) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hinv

/-- A matrix-valued field with smooth entries induces a smooth field of continuous bilinear
forms. -/
theorem contDiffOn_matrixBilinCLM {s : Set (Fin n → ℝ)}
    {G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ matrixBilinCLM (G x)) s := by
  unfold matrixBilinCLM
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hG i j).smul contDiffOn_const

end MatrixBilin

section OpenChartTriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical continuous linear equivalence identifying the tangent space of an open subset
`U : TopologicalSpace.Opens E` at `x` with the model space `E`. -/
def openTangentEquiv (U : TopologicalSpace.Opens E) (x : U) :
    TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)

/-- Near any point `x₀` of an open subset `U` of a normed space `E`, the inverse canonical
tangent-bundle trivialization at `x₀` acts as the identity under `openTangentEquiv`. -/
private theorem eventually_openTangentEquiv_trivializationAt_symm
    (U : TopologicalSpace.Opens E) (x₀ : U) :
    ∀ᶠ y in 𝓝 x₀, ∀ v : E,
      openTangentEquiv U y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symm y v) = v := by
  filter_upwards [
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, E)) x₀] with y hy hsymm
  intro v
  rw [openTangentEquiv, ContinuousLinearEquiv.trans_apply]
  have h1 : tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symm y v) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x₀ : E)).symmL ℝ (y : E) v := by
    simpa only [Trivialization.symmL_apply _ hy] using hsymm v
  rw [h1, NormedSpace.fromTangentSpace_apply, TangentBundle.symmL_model_space]
  rfl

/-- Near any point `x₀` of an open subset `U` of a normed space `E`, the canonical tangent-bundle
trivialization at `x₀` reads every tangent vector via `openTangentEquiv`. -/
private theorem eventually_trivializationAt_openTangentEquiv
    (U : TopologicalSpace.Opens E) (x₀ : U) :
    ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀) ⟨y, v⟩).2 =
        openTangentEquiv U y v := by
  filter_upwards [
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀),
    eventually_openTangentEquiv_trivializationAt_symm U x₀] with y hy hsymm
  intro v
  let w : E := openTangentEquiv U y v
  have hvw : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symm y w = v :=
    (openTangentEquiv U y).injective (hsymm w)
  calc ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀) ⟨y, v⟩).2
      = ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀)
          ⟨y, (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symm y w⟩).2 := by
        rw [hvw]
    _ = w := congrArg Prod.snd
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).apply_mk_symm hy w)

end OpenChartTriv

/-! ### 2. Chart Tangent Identification, Coordinate Basis, and Metric Builders -/

section ChartMetricBuilder

variable {n : ℕ}

/-- Canonical continuous linear equivalence identifying the tangent space of an open subset
`U : TopologicalSpace.Opens (Fin n → ℝ)` at `x` with the model space `Fin n → ℝ`. -/
def chartTangentEquiv (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x ≃L[ℝ] (Fin n → ℝ) :=
  openTangentEquiv U x

/-- The derivative `mvfderiv` of the open inclusion `Subtype.val : U → (Fin n → ℝ)` agrees with
`chartTangentEquiv U x`. -/
theorem mvfderiv_subtype_val_eq_chartTangentEquiv
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : U → Fin n → ℝ) x v = chartTangentEquiv U x v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val]
  rfl

/-- The coordinate basis `e_μ = ∂_μ` of `TangentSpace 𝓘(ℝ, Fin n → ℝ) x` on an open subset `U`. -/
def chartCoordBasis (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U) :
    Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
  (Pi.basisFun ℝ (Fin n)).map (chartTangentEquiv U x).symm.toLinearEquiv

@[simp]
theorem chartTangentEquiv_chartCoordBasis (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (μ : Fin n) :
    chartTangentEquiv U x (chartCoordBasis U x μ) = Pi.single μ (1 : ℝ) := by
  simp [chartCoordBasis, Pi.basisFun_apply]

@[simp]
theorem chartTangentEquiv_symm_single (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (μ : Fin n) :
    (chartTangentEquiv U x).symm (Pi.single μ (1 : ℝ)) = chartCoordBasis U x μ := by
  apply (chartTangentEquiv U x).injective
  simp

@[simp]
theorem chartCoordBasis_repr (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) (μ : Fin n) :
    (chartCoordBasis U x).repr v μ = chartTangentEquiv U x v μ := by
  simp [chartCoordBasis]

/-- Expansion of any tangent vector at `x : U` in `chartCoordBasis U x`. -/
theorem tangent_eq_sum_chartCoordBasis (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    v = ∑ μ : Fin n, chartTangentEquiv U x v μ • chartCoordBasis U x μ := by
  simpa only [chartCoordBasis_repr] using ((chartCoordBasis U x).sum_repr v).symm

/-- Transport a matrix bilinear form on `Fin n → ℝ` to `TangentSpace 𝓘(ℝ, Fin n → ℝ) x`. -/
def chartMatrixBilin (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ :=
  let e := chartTangentEquiv U x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (matrixBilinCLM A)

@[simp]
theorem chartMatrixBilin_apply (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (A : Matrix (Fin n) (Fin n) ℝ) (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    chartMatrixBilin U x A v w =
      matrixBilinCLM A (chartTangentEquiv U x v) (chartTangentEquiv U x w) := by
  rfl

private theorem contMDiff_chartMatrixBilin (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) ∞
      (fun x : U ↦ TotalSpace.mk' ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
        (E := fun z : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ] ℝ)
        x (chartMatrixBilin U x (G x.1))) := by
  intro x₀
  let bAmb : Π z : Fin n → ℝ,
      TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ] ℝ :=
    fun z ↦
      let ez := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
      ez.symm.arrowCongr (ez.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
        (matrixBilinCLM (G z))
  have hbAmb : ContMDiffAt 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) ∞
      (fun z : Fin n → ℝ ↦ TotalSpace.mk' ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
        z (bAmb z)) x₀.1 := by
    rw [contMDiffAt_section_iff]
    have hG_at : ContDiffAt ℝ ∞ (fun z ↦ matrixBilinCLM (G z)) x₀.1 :=
      (contDiffOn_matrixBilinCLM hG_smooth).contDiffAt (U.isOpen.mem_nhds x₀.2)
    refine hG_at.contMDiffAt.congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hz : z ∈ (trivializationAt ((Fin n → ℝ) →L[ℝ] ℝ)
        (fun y : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) y →L[ℝ] ℝ) x₀.1).baseSet := by
      simp
    ext v w
    dsimp only
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space]
    let L : TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ] ℝ :=
      bAmb z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    change ((trivializationAt ((Fin n → ℝ) →L[ℝ] ℝ)
        (fun y : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) y →L[ℝ] ℝ) x₀.1).continuousLinearMapAt
          ℝ z L) w = matrixBilinCLM (G z) v w
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hz]
    dsimp only
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
    change bAmb z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = matrixBilinCLM (G z) v w
    simp [bAmb]
  have hrest := contMDiffAt_restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin n → ℝ))
    (U := U) (x := x₀) hbAmb
  refine hrest.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  have hfib : chartMatrixBilin U y (G y.1) = restrictOpenTangentSpaceBilinear bAmb U y := by
    ext v w
    rw [chartMatrixBilin_apply, restrictOpenTangentSpaceBilinear_apply]
    rfl
  dsimp only
  rw [hfib]

/-- Construct a smooth symmetric nondegenerate metric on an open chart domain
`U : TopologicalSpace.Opens (Fin n → ℝ)` from a smooth field of symmetric invertible matrices `G`.
-/
def chartMetricOfMatrix (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨fun x : U ↦ chartMatrixBilin U x (G x.1), contMDiff_chartMatrixBilin U G hG_smooth⟩
  symm x := by
    refine ⟨fun v w ↦ ?_⟩
    change chartMatrixBilin U x (G x.1) v w = chartMatrixBilin U x (G x.1) w v
    rw [chartMatrixBilin_apply, chartMatrixBilin_apply]
    exact (matrixBilinCLM_isSymm (hG_symm x.1 x.2)).eq
      (chartTangentEquiv U x v) (chartTangentEquiv U x w)
  nondegenerate x := by
    have hnd := matrixBilinCLM_nondegenerate (hG_nd x.1 x.2)
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · apply (chartTangentEquiv U x).injective
      rw [map_zero]
      exact hnd.1 (chartTangentEquiv U x v) fun u ↦ by
        have hu := hv ((chartTangentEquiv U x).symm u)
        change chartMatrixBilin U x (G x.1) v ((chartTangentEquiv U x).symm u) = 0 at hu
        simpa [chartMatrixBilin_apply] using hu
    · apply (chartTangentEquiv U x).injective
      rw [map_zero]
      exact hnd.2 (chartTangentEquiv U x w) fun u ↦ by
        have hu := hw ((chartTangentEquiv U x).symm u)
        change chartMatrixBilin U x (G x.1) ((chartTangentEquiv U x).symm u) w = 0 at hu
        simpa [chartMatrixBilin_apply] using hu

/-- Evaluation of `chartMetricOfMatrix` on tangent vectors. -/
@[simp]
theorem chartMetricOfMatrix_apply (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    chartMetricOfMatrix U G hG_smooth hG_symm hG_nd x v w =
      ∑ i : Fin n, ∑ j : Fin n,
        G x.1 i j * chartTangentEquiv U x v i * chartTangentEquiv U x w j := by
  change chartMatrixBilin U x (G x.1) v w = _
  rw [chartMatrixBilin_apply, matrixBilinCLM_apply]

/-- Evaluation of `chartMetricOfMatrix` on coordinate basis vectors recovers `G x.1 μ ν`. -/
theorem chartMetricOfMatrix_apply_basis (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (μ ν : Fin n) :
    chartMetricOfMatrix U G hG_smooth hG_symm hG_nd x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) = G x.1 μ ν := by
  change chartMatrixBilin U x (G x.1) (chartCoordBasis U x μ) (chartCoordBasis U x ν) = _
  rw [chartMatrixBilin_apply, chartTangentEquiv_chartCoordBasis,
    chartTangentEquiv_chartCoordBasis, matrixBilinCLM_apply_single]

/-- Raising an index with `(G x.1)⁻¹` recovers the `μ`-th coordinate of any tangent vector `w`
from its metric pairings with `chartCoordBasis U x`. -/
theorem chartMetricOfMatrix_coord_eq_sum_inv (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) (μ : Fin n) :
    chartTangentEquiv U x w μ =
      ∑ ν : Fin n, (G x.1)⁻¹ μ ν *
        chartMetricOfMatrix U G hG_smooth hG_symm hG_nd x w (chartCoordBasis U x ν) := by
  have hunit : IsUnit (G x.1).det := isUnit_iff_ne_zero.mpr (hG_nd x.1 x.2)
  have hmul : (G x.1)⁻¹ * G x.1 = 1 := Matrix.nonsing_inv_mul (G x.1) hunit
  have hpair (ν : Fin n) :
      chartMetricOfMatrix U G hG_smooth hG_symm hG_nd x w (chartCoordBasis U x ν) =
        ∑ α : Fin n, G x.1 ν α * chartTangentEquiv U x w α := by
    rw [chartMetricOfMatrix_apply, chartTangentEquiv_chartCoordBasis]
    have hsum :
        ∑ i : Fin n, ∑ j : Fin n,
          G x.1 i j * chartTangentEquiv U x w i * (Pi.single ν (1 : ℝ) : Fin n → ℝ) j =
          ∑ i : Fin n, G x.1 i ν * chartTangentEquiv U x w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.single_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [(hG_symm x.1 x.2).apply ν α]
  simp_rw [hpair, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (α : Fin n) :
      ∑ ν : Fin n, (G x.1)⁻¹ μ ν * (G x.1 ν α * chartTangentEquiv U x w α) =
        ((G x.1)⁻¹ * G x.1) μ α * chartTangentEquiv U x w α := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hterm, hmul, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp

/-- Convenience constructor for a diagonal coordinate metric `g = diag(d₀, ..., d_{n-1})` on an
open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def chartMetricOfDiag (U : TopologicalSpace.Opens (Fin n → ℝ))
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U) :=
  chartMetricOfMatrix U (fun x ↦ Matrix.diagonal (d x))
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simpa [Matrix.diagonal] using hd_smooth i
      · have : (fun x ↦ Matrix.diagonal (d x) i j) = fun _ ↦ 0 := by
          funext x; simp [Matrix.diagonal, hij]
        rw [this]
        exact contDiffOn_const)
    (fun x _ ↦ Matrix.isSymm_diagonal (d x))
    (fun x hx ↦ by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne x hx i)

/-- Evaluation of `chartMetricOfDiag` on tangent vectors. -/
@[simp]
theorem chartMetricOfDiag_apply (U : TopologicalSpace.Opens (Fin n → ℝ))
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (x : U) (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    chartMetricOfDiag U d hd_smooth hd_ne x v w =
      ∑ i : Fin n, d x.1 i * chartTangentEquiv U x v i * chartTangentEquiv U x w i := by
  simp [chartMetricOfDiag, Matrix.diagonal, ite_mul]

/-- Evaluation of `chartMetricOfDiag` on coordinate basis vectors. -/
theorem chartMetricOfDiag_apply_basis (U : TopologicalSpace.Opens (Fin n → ℝ))
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (x : U) (μ ν : Fin n) :
    chartMetricOfDiag U d hd_smooth hd_ne x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      if μ = ν then d x.1 μ else 0 := by
  rw [chartMetricOfDiag, chartMetricOfMatrix_apply_basis, Matrix.diagonal_apply]

end ChartMetricBuilder

/-! ### 3. Smooth Coordinate Vector Fields and Lie Brackets -/

section ChartVectorFields

variable {n : ℕ}

/-- Smooth tangent vector field on `U : TopologicalSpace.Opens (Fin n → ℝ)` constructed from a
componentwise smooth map `V : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def chartVecSection (U : TopologicalSpace.Opens (Fin n → ℝ))
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) :
    Cₛ^∞⟮𝓘(ℝ, Fin n → ℝ); Fin n → ℝ, fun x : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x⟯ where
  toFun x := (chartTangentEquiv U x).symm (V x.1)
  contMDiff_toFun x₀ := by
    rw [contMDiffAt_section_iff]
    have hV_cd : ContDiffOn ℝ ∞ V U := contDiffOn_pi.mpr hV
    have hV_at : ContDiffAt ℝ ∞ V x₀.1 := hV_cd.contDiffAt (U.isOpen.mem_nhds x₀.2)
    have hM : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y : U ↦ V y.1) x₀ :=
      hV_at.contMDiffAt.comp x₀ (contMDiff_subtype_val (U := U)).contMDiffAt
    refine hM.congr_of_eventuallyEq ?_
    filter_upwards [eventually_trivializationAt_openTangentEquiv U x₀] with y hy
    rw [hy]
    exact (chartTangentEquiv U y).apply_symm_apply (V y.1)

/-- Coordinates of `chartVecSection` at `x : U`. -/
@[simp]
theorem chartTangentEquiv_chartVecSection (U : TopologicalSpace.Opens (Fin n → ℝ))
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    chartTangentEquiv U x (chartVecSection U V hV x) = V x.1 :=
  (chartTangentEquiv U x).apply_symm_apply (V x.1)

/-- Differentiability of `chartVecSection` at every point of `U`. -/
theorem mdifferentiableAt_chartVecSection (U : TopologicalSpace.Opens (Fin n → ℝ))
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (fun y : U ↦ TotalSpace.mk' (Fin n → ℝ) y (chartVecSection U V hV y)) x :=
  ((chartVecSection U V hV).contMDiff.mdifferentiable (by simp)).mdifferentiableAt

/-- The `μ`-th coordinate basis vector field `∂_μ` on `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def chartCoordSection (U : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Fin n) :
    Cₛ^∞⟮𝓘(ℝ, Fin n → ℝ); Fin n → ℝ, fun x : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x⟯ :=
  chartVecSection U (fun _ ↦ Pi.single μ (1 : ℝ)) (fun _ ↦ contDiffOn_const)

@[simp]
theorem chartCoordSection_apply (U : TopologicalSpace.Opens (Fin n → ℝ)) (μ : Fin n) (x : U) :
    chartCoordSection U μ x = chartCoordBasis U x μ := by
  change (chartTangentEquiv U x).symm (Pi.single μ (1 : ℝ)) = chartCoordBasis U x μ
  exact chartTangentEquiv_symm_single U x μ

/-- Coordinate basis vector fields are differentiable at every point of `U`. -/
theorem mdifferentiableAt_chartCoordSection (U : TopologicalSpace.Opens (Fin n → ℝ))
    (μ : Fin n) (x : U) :
    MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      (fun y : U ↦ TotalSpace.mk' (Fin n → ℝ) y (chartCoordSection U μ y)) x :=
  mdifferentiableAt_chartVecSection U _ _ x

/-- Coordinate basis vector fields commute: `[∂_μ, ∂_ν] = 0`. -/
@[simp]
theorem mlieBracket_chartCoordSection (U : TopologicalSpace.Opens (Fin n → ℝ))
    (μ ν : Fin n) (x : U) :
    mlieBracket 𝓘(ℝ, Fin n → ℝ) (chartCoordSection U μ) (chartCoordSection U ν) x = 0 := by
  apply injective_mvfderiv_subtype_val x
  rw [map_zero]
  have hsub : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (Subtype.val : U → Fin n → ℝ) x :=
    (contMDiff_subtype_val (U := U)).contMDiffAt
  rw [mvfderiv_mlieBracket hsub (by simp)
    (mdifferentiableAt_chartCoordSection U μ x)
    (mdifferentiableAt_chartCoordSection U ν x)]
  have hconst (α : Fin n) :
      (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : U → Fin n → ℝ) y
        (chartCoordSection U α y)) = fun _ ↦ Pi.single α (1 : ℝ) := by
    funext y
    rw [mvfderiv_subtype_val_eq_chartTangentEquiv, chartCoordSection_apply,
      chartTangentEquiv_chartCoordBasis]
  rw [hconst ν, hconst μ, mvfderiv_const, mvfderiv_const]
  simp

end ChartVectorFields

/-! ### 4. Coordinate Partial Derivatives and `mvfderiv` Bridge -/

section PartialDeriv

variable {n : ℕ}

/-- The `μ`-th coordinate partial derivative `∂_μ f (x) = Df(x)(e_μ)` of a scalar function
`f : (Fin n → ℝ) → ℝ`. -/
def partialDeriv (f : (Fin n → ℝ) → ℝ) (μ : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ (1 : ℝ))

theorem partialDeriv_def (f : (Fin n → ℝ) → ℝ) (μ : Fin n) (x : Fin n → ℝ) :
    partialDeriv f μ x = fderiv ℝ f x (Pi.single μ (1 : ℝ)) := by
  rfl

/-- On an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`, the manifold derivative of
`y ↦ f y.1` agrees with `fderiv ℝ f x.1 ∘ chartTangentEquiv U x`. -/
theorem mvfderiv_chart_eq_fderiv (U : TopologicalSpace.Opens (Fin n → ℝ))
    {f : (Fin n → ℝ) → ℝ} {x : U} (hf : DifferentiableAt ℝ f x.1)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ f y.1) x v =
      fderiv ℝ f x.1 (chartTangentEquiv U x v) := by
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : U → Fin n → ℝ) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (U := U) :
      ContMDiff _ _ ∞ _).mdifferentiable (by simp)).mdifferentiableAt
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, Fin n → ℝ))
    (g := (Subtype.val : U → Fin n → ℝ)) (φ := f) hf hsub v
  rw [mvfderiv_subtype_val_eq_chartTangentEquiv] at h
  exact h

/-- Evaluating `mvfderiv` of `y ↦ f y.1` along `chartCoordBasis U x μ` gives
`partialDeriv f μ x.1`. -/
theorem mvfderiv_chart_basis (U : TopologicalSpace.Opens (Fin n → ℝ))
    {f : (Fin n → ℝ) → ℝ} {x : U} (hf : DifferentiableAt ℝ f x.1) (μ : Fin n) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ f y.1) x (chartCoordBasis U x μ) =
      partialDeriv f μ x.1 := by
  rw [mvfderiv_chart_eq_fderiv U hf, chartTangentEquiv_chartCoordBasis, partialDeriv_def]

/-- Computing `partialDeriv f μ x` from a 1-dimensional derivative along the `μ`-th coordinate
line `t ↦ f (Function.update x μ t)`. -/
theorem partialDeriv_eq_deriv {f : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hderiv : HasDerivAt (fun t : ℝ ↦ f (Function.update x μ t)) c (x μ)) :
    partialDeriv f μ x = c := by
  let eμ : Fin n → ℝ := Pi.single μ (1 : ℝ)
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ x + (t - x μ) • eμ
  have hγ_eq : ∀ t : ℝ, γ t = Function.update x μ t := by
    intro t
    ext i
    by_cases hi : i = μ
    · subst hi; simp [γ, eμ]
    · simp [γ, eμ, Function.update, hi]
  have hγ_deriv : HasDerivAt γ eμ (x μ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x μ) 1 (x μ) := (hasDerivAt_id (x μ)).sub_const (x μ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - x μ) • eμ) ((1 : ℝ) • eμ) (x μ) := h1.smul_const eμ
    simpa [γ, one_smul] using h2.const_add x
  have hγ_at : γ (x μ) = x := by simp [γ]
  have hf_at : HasFDerivAt f (fderiv ℝ f x) (γ (x μ)) := by
    rw [hγ_at]; exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Function.update x μ t))
      (fderiv ℝ f x eμ) (x μ) := by
    have h := hf_at.comp_hasDerivAt (x μ) hγ_deriv
    simpa only [Function.comp_def, hγ_eq] using h
  rw [partialDeriv_def]
  exact hcomp.unique hderiv

@[simp]
theorem partialDeriv_const (c : ℝ) (μ : Fin n) (x : Fin n → ℝ) :
    partialDeriv (fun _ ↦ c) μ x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add {f g : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ f y + g y) μ x = partialDeriv f μ x + partialDeriv g μ x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

theorem partialDeriv_sub {f g : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ f y - g y) μ x = partialDeriv f μ x - partialDeriv g μ x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

theorem partialDeriv_neg (f : (Fin n → ℝ) → ℝ) (μ : Fin n) (x : Fin n → ℝ) :
    partialDeriv (fun y ↦ -f y) μ x = -partialDeriv f μ x := by
  simp [partialDeriv, fderiv_fun_neg]

theorem partialDeriv_mul {f g : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ f y * g y) μ x =
      partialDeriv f μ x * g x + f x * partialDeriv g μ x := by
  simp only [partialDeriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_smul {c : ℝ} {f : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv (fun y ↦ c * f y) μ x = c * partialDeriv f μ x := by
  rw [partialDeriv_def, partialDeriv_def, fderiv_const_mul hf c, smul_apply, smul_eq_mul]

theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    {μ : Fin n} {x : Fin n → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv (fun y ↦ ∑ i ∈ s, f i y) μ x = ∑ i ∈ s, partialDeriv (f i) μ x := by
  simp only [partialDeriv, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

/-- Partial derivative of a coordinate projection `y ↦ y ν`. -/
@[simp]
theorem partialDeriv_proj (μ ν : Fin n) (x : Fin n → ℝ) :
    partialDeriv (fun y : Fin n → ℝ ↦ y ν) μ x = if ν = μ then 1 else 0 := by
  have h : (fun y : Fin n → ℝ ↦ y ν) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ν := rfl
  rw [partialDeriv, h, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

/-- Chain rule for a scalar function composed with a coordinate function:
`∂_μ (φ ∘ f) = φ'(f x) * ∂_μ f`. -/
theorem partialDeriv_comp_scalar {φ : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv (fun y ↦ φ (f y)) μ x = deriv φ (f x) * partialDeriv f μ x := by
  have h := (hφ.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ f) x (Pi.single μ (1 : ℝ)) = deriv φ (f x) * fderiv ℝ f x (Pi.single μ 1)
  rw [h]
  simp [smul_eq_mul]

/-- Partial derivative of a function depending only on a single coordinate `ν`. -/
theorem partialDeriv_comp_proj {φ : ℝ → ℝ} {ν μ : Fin n} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ (x ν)) :
    partialDeriv (fun y : Fin n → ℝ ↦ φ (y ν)) μ x = if ν = μ then deriv φ (x ν) else 0 := by
  have hproj : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y ν) x :=
    differentiableAt_pi.mp differentiableAt_id ν
  rw [partialDeriv_comp_scalar hφ hproj, partialDeriv_proj]
  split_ifs <;> simp

/-- If `f` agrees with `g` near `x`, their partial derivatives at `x` agree. -/
theorem partialDeriv_congr_of_eventuallyEq {f g : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hfg : f =ᶠ[𝓝 x] g) : partialDeriv f μ x = partialDeriv g μ x := by
  simp only [partialDeriv, hfg.fderiv_eq]

/-- If `f` does not depend on the `μ`-th coordinate near `x`, then `partialDeriv f μ x = 0`. -/
theorem partialDeriv_eq_zero_of_independent {f : (Fin n → ℝ) → ℝ} {μ : Fin n} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hind : ∀ᶠ t in 𝓝 (x μ), f (Function.update x μ t) = f x) :
    partialDeriv f μ x = 0 := by
  refine partialDeriv_eq_deriv hf ?_
  exact (hasDerivAt_const (x μ) (f x)).congr_of_eventuallyEq hind

end PartialDeriv

/-! ### 5. Master Coordinate Formulas for the Levi-Civita Connection and Divergence -/

section LeviCivitaCoords

variable {n : ℕ}

/-- The index-lowered covector components `V_μ(y) = ∑ α, G y μ α * V y α`. -/
def lowerVec (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Fin n) (y : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, G y μ α * V y α

@[simp]
theorem lowerVec_apply (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Fin n) (y : Fin n → ℝ) :
    lowerVec G V μ y = ∑ α : Fin n, G y μ α * V y α := by
  rfl

/-- Christoffel symbols of the first kind: for `g = chartMetricOfMatrix U G ...`,
`g_x(∇_{∂_ν} ∂_α, ∂_μ) = (1/2) (∂_ν G_{μα} + ∂_α G_{μν} - ∂_μ G_{να})`. -/
theorem chartMetricOfMatrix_covDeriv_coordSection
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (x : U) (ν α μ : Fin n) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    g x (g.leviCivitaConnection (chartCoordSection U α) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) =
      (2⁻¹ : ℝ) * (partialDeriv (fun y ↦ G y μ α) ν x.1 +
        partialDeriv (fun y ↦ G y μ ν) α x.1 -
        partialDeriv (fun y ↦ G y ν α) μ x.1) := by
  intro g
  have hkos := g.two_apply_leviCivitaConnection_eq_koszul
    (X := chartCoordSection U ν) (Y := chartCoordSection U α) (Z := chartCoordSection U μ)
    (mdifferentiableAt_chartCoordSection U ν x)
    (mdifferentiableAt_chartCoordSection U α x)
    (mdifferentiableAt_chartCoordSection U μ x)
  rw [g.koszul_apply] at hkos
  simp only [mlieBracket_chartCoordSection, map_zero, zero_apply, add_zero, sub_zero,
    chartCoordSection_apply] at hkos
  have hGdiff (a b : Fin n) : DifferentiableAt ℝ (fun y ↦ G y a b) x.1 :=
    ((hG_smooth a b).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hpair (a b : Fin n) :
      (fun y : U ↦ g y (chartCoordBasis U y a) (chartCoordBasis U y b)) =
        fun y : U ↦ G y.1 a b :=
    funext fun y ↦ chartMetricOfMatrix_apply_basis U G hG_smooth hG_symm hG_nd y a b
  rw [hpair α μ, hpair μ ν, hpair ν α,
    mvfderiv_chart_basis U (hGdiff α μ), mvfderiv_chart_basis U (hGdiff μ ν),
    mvfderiv_chart_basis U (hGdiff ν α)] at hkos
  have hsymm_eq : partialDeriv (fun y ↦ G y α μ) ν x.1 = partialDeriv (fun y ↦ G y μ α) ν x.1 := by
    refine partialDeriv_congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (hG_symm y hy).apply μ α
  rw [hsymm_eq] at hkos
  linarith

/-- **Master coordinate Levi-Civita formula** on basis vectors:
`g_x(∇_{∂_ν} V, ∂_μ) = ∑ α, G_{μα} ∂_ν V^α`
`  + (1/2) ∑ α, (∂_ν G_{μα} + ∂_α G_{μν} - ∂_μ G_{να}) V^α`. -/
theorem chartMetricOfMatrix_covDeriv_basis
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) =
      ∑ α : Fin n, G x.1 μ α * partialDeriv (fun y ↦ V y α) ν x.1 +
        (2⁻¹ : ℝ) * ∑ α : Fin n,
          (partialDeriv (fun y ↦ G y μ α) ν x.1 +
            partialDeriv (fun y ↦ G y μ ν) α x.1 -
            partialDeriv (fun y ↦ G y ν α) μ x.1) * V x.1 α := by
  intro g
  let f : Fin n → U → ℝ := fun α y ↦ V y.1 α
  have hf_diff (α : Fin n) : DifferentiableAt ℝ (fun y ↦ V y α) x.1 :=
    ((hV α).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : U → Fin n → ℝ) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (U := U) :
      ContMDiff _ _ ∞ _).mdifferentiable (by simp)).mdifferentiableAt
  have hf_mdiff (α : Fin n) :
      MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (f α) x :=
    (hf_diff α).mdifferentiableAt.comp x hsub
  have hV_eq : (⇑(chartVecSection U V hV) : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) y) =
      ∑ α : Fin n, f α • (⇑(chartCoordSection U α) : Π y : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) y) := by
    funext y
    rw [Finset.sum_apply]
    simpa [f, chartTangentEquiv_chartVecSection] using
      tangent_eq_sum_chartCoordBasis U y (chartVecSection U V hV y)
  have hterm_mdiff (α : Fin n) :
      MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))
        (fun y : U ↦ TotalSpace.mk' (Fin n → ℝ) y ((f α • ⇑(chartCoordSection U α)) y)) x :=
    (hf_mdiff α).smul_section (mdifferentiableAt_chartCoordSection U α x)
  rw [hV_eq, covariantDerivative_sum g.leviCivitaConnection.isCovariantDerivativeOnUniv
    (mem_univ x) (fun α _ ↦ hterm_mdiff α)]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  have hterm (α : Fin n) :
      g x (g.leviCivitaConnection (f α • ⇑(chartCoordSection U α)) x (chartCoordBasis U x ν))
          (chartCoordBasis U x μ) =
        G x.1 μ α * partialDeriv (fun y ↦ V y α) ν x.1 +
          (2⁻¹ : ℝ) *
            ((partialDeriv (fun y ↦ G y μ α) ν x.1 +
              partialDeriv (fun y ↦ G y μ ν) α x.1 -
              partialDeriv (fun y ↦ G y ν α) μ x.1) * V x.1 α) := by
    rw [g.leviCivitaConnection.covariantDerivative_smul_section_apply (hf_mdiff α)
      (mdifferentiableAt_chartCoordSection U α x), map_add, map_smul, map_smul,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [mvfderiv_chart_basis U (hf_diff α) ν]
    have hbasis : g x (chartCoordSection U α x) (chartCoordBasis U x μ) = G x.1 μ α := by
      rw [chartCoordSection_apply, chartMetricOfMatrix_apply_basis U G hG_smooth hG_symm hG_nd]
      exact (hG_symm x.1 x.2).apply μ α
    rw [hbasis, chartMetricOfMatrix_covDeriv_coordSection U G hG_smooth hG_symm hG_nd x ν α μ]
    simp only [f]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Christoffel-free antisymmetric covariant derivative formula** (exterior derivative of `V♭`):
`g_x(∇_{∂_ν} V, ∂_μ) - g_x(∇_{∂_μ} V, ∂_ν) = ∂_ν(V_μ) - ∂_μ(V_ν)`. -/
theorem chartMetricOfMatrix_covDeriv_sub_comm
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) -
      g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x μ))
        (chartCoordBasis U x ν) =
      partialDeriv (lowerVec G V μ) ν x.1 - partialDeriv (lowerVec G V ν) μ x.1 := by
  intro g
  have hGdiff (a b : Fin n) : DifferentiableAt ℝ (fun y ↦ G y a b) x.1 :=
    ((hG_smooth a b).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hVdiff (a : Fin n) : DifferentiableAt ℝ (fun y ↦ V y a) x.1 :=
    ((hV a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hlow (a b : Fin n) :
      partialDeriv (lowerVec G V a) b x.1 =
        ∑ α : Fin n, (partialDeriv (fun y ↦ G y a α) b x.1 * V x.1 α +
          G x.1 a α * partialDeriv (fun y ↦ V y α) b x.1) := by
    have hfn : lowerVec G V a = fun y ↦ ∑ α : Fin n, G y a α * V y α :=
      funext (lowerVec_apply G V a)
    rw [hfn, partialDeriv_sum (Finset.univ : Finset (Fin n))
      (f := fun α y ↦ G y a α * V y α) (fun α _ ↦ (hGdiff a α).mul (hVdiff α))]
    exact Finset.sum_congr rfl fun α _ ↦ partialDeriv_mul (hGdiff a α) (hVdiff α)
  have hsymm_d (α : Fin n) :
      partialDeriv (fun y ↦ G y ν μ) α x.1 = partialDeriv (fun y ↦ G y μ ν) α x.1 := by
    refine partialDeriv_congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (hG_symm y hy).apply μ ν
  rw [chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x ν μ,
    chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x μ ν,
    hlow μ ν, hlow ν μ]
  simp_rw [hsymm_d, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- **Symmetric covariant derivative formula** (Lie derivative `(ℒ_V g)_{μν}`):
`g_x(∇_{∂_ν} V, ∂_μ) + g_x(∇_{∂_μ} V, ∂_ν)`
`  = ∑ α, (G_{μα} ∂_ν V^α + G_{να} ∂_μ V^α + (∂_α G_{μν}) V^α)`. -/
theorem chartMetricOfMatrix_covDeriv_add_comm
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) +
      g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x μ))
        (chartCoordBasis U x ν) =
      ∑ α : Fin n, (G x.1 μ α * partialDeriv (fun y ↦ V y α) ν x.1 +
        G x.1 ν α * partialDeriv (fun y ↦ V y α) μ x.1 +
        partialDeriv (fun y ↦ G y μ ν) α x.1 * V x.1 α) := by
  intro g
  have hsymm_d (α : Fin n) :
      partialDeriv (fun y ↦ G y ν μ) α x.1 = partialDeriv (fun y ↦ G y μ ν) α x.1 := by
    refine partialDeriv_congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (hG_symm y hy).apply μ ν
  rw [chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x ν μ,
    chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x μ ν]
  simp_rw [hsymm_d, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- Bilinear expansion of `g_x(∇_v V, w)` in terms of basis evaluations. -/
theorem chartMetricOfMatrix_covDeriv_apply
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    g x (g.leviCivitaConnection (chartVecSection U V hV) x v) w =
      ∑ ν : Fin n, ∑ μ : Fin n,
        chartTangentEquiv U x v ν * chartTangentEquiv U x w μ *
          g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
            (chartCoordBasis U x μ) := by
  intro g
  conv_lhs =>
    rw [tangent_eq_sum_chartCoordBasis U x v, tangent_eq_sum_chartCoordBasis U x w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring

/-- **General divergence formula** for `g = chartMetricOfMatrix U G ...`:
`div(V) = ∑ μ, ∑ ν, (G x.1)⁻¹ μ ν * g_x(∇_{∂_μ} V, ∂_ν)`. -/
theorem chartMetricOfMatrix_divVec
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    divVec g.leviCivitaConnection (chartVecSection U V hV) x =
      ∑ μ : Fin n, ∑ ν : Fin n, (G x.1)⁻¹ μ ν *
        g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x μ))
          (chartCoordBasis U x ν) := by
  intro g
  rw [divVec_def, LinearMap.trace_eq_matrix_trace ℝ (chartCoordBasis U x), Matrix.trace]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, chartCoordBasis_repr,
    ContinuousLinearMap.coe_coe]
  exact chartMetricOfMatrix_coord_eq_sum_inv U G hG_smooth hG_symm hG_nd x
    (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x μ)) μ

/-- **Explicit Voss–Weyl divergence formula** for any symmetric coordinate metric `G`:
`div(V) = ∑ μ, ∂_μ V^μ + (1/2) ∑ μ, ∑ ν, ∑ α, (G⁻¹)_{μν} (∂_α G_{μν}) V^α`. -/
theorem chartMetricOfMatrix_divVec_explicit
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    divVec g.leviCivitaConnection (chartVecSection U V hV) x =
      ∑ μ : Fin n, partialDeriv (fun y ↦ V y μ) μ x.1 +
        (2⁻¹ : ℝ) * ∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n,
          (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y μ ν) α x.1 * V x.1 α := by
  intro g
  rw [chartMetricOfMatrix_divVec U G hG_smooth hG_symm hG_nd V hV x]
  have hunit : IsUnit (G x.1).det := isUnit_iff_ne_zero.mpr (hG_nd x.1 x.2)
  have hmul : (G x.1)⁻¹ * G x.1 = 1 := Matrix.nonsing_inv_mul (G x.1) hunit
  have hinv_symm : (G x.1)⁻¹.IsSymm := (hG_symm x.1 x.2).inv
  have hsymm_d (a b c : Fin n) :
      partialDeriv (fun y ↦ G y a b) c x.1 = partialDeriv (fun y ↦ G y b a) c x.1 := by
    refine partialDeriv_congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (hG_symm y hy).apply b a
  simp_rw [chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x,
    mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (α : Fin n) :
        ∑ ν : Fin n, (G x.1)⁻¹ μ ν * (G x.1 ν α * partialDeriv (fun y ↦ V y α) μ x.1) =
          ((G x.1)⁻¹ * G x.1) μ α * partialDeriv (fun y ↦ V y α) μ x.1 := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ (mul_assoc _ _ _).symm
    simp_rw [hterm, hmul, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp
  · have hcancel :
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n,
          (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y ν α) μ x.1 * V x.1 α =
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n,
          (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y μ α) ν x.1 * V x.1 α := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hinv_symm.apply ν μ]
    have hlhs :
        ∑ μ : Fin n, ∑ ν : Fin n, (G x.1)⁻¹ μ ν *
          ((2⁻¹ : ℝ) * ∑ α : Fin n,
            (partialDeriv (fun y ↦ G y ν α) μ x.1 +
              partialDeriv (fun y ↦ G y ν μ) α x.1 -
              partialDeriv (fun y ↦ G y μ α) ν x.1) * V x.1 α) =
        (2⁻¹ : ℝ) * ((∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n,
            (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y ν α) μ x.1 * V x.1 α) +
          (∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n,
            (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y μ ν) α x.1 * V x.1 α) -
          (∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n,
            (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y μ α) ν x.1 * V x.1 α)) := by
      have hinner (μ ν : Fin n) :
          (G x.1)⁻¹ μ ν *
            ((2⁻¹ : ℝ) * ∑ α : Fin n,
              (partialDeriv (fun y ↦ G y ν α) μ x.1 +
                partialDeriv (fun y ↦ G y ν μ) α x.1 -
                partialDeriv (fun y ↦ G y μ α) ν x.1) * V x.1 α) =
          (2⁻¹ : ℝ) * ∑ α : Fin n,
            ((G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y ν α) μ x.1 * V x.1 α +
              (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y μ ν) α x.1 * V x.1 α -
              (G x.1)⁻¹ μ ν * partialDeriv (fun y ↦ G y μ α) ν x.1 * V x.1 α) := by
        rw [← mul_left_comm (2⁻¹ : ℝ), Finset.mul_sum]
        refine congrArg ((2⁻¹ : ℝ) * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
        rw [hsymm_d ν μ α]
        ring
      simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlhs, hcancel, add_sub_cancel_left]

/-- **Flat / constant-matrix covariant derivative**: if `G` is constant on `U`, then
`∇_v V = Df(x)(v)` (the ordinary Fréchet derivative of `V`). -/
theorem chartMetricOfMatrix_const_covDeriv
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (hG_const : ∀ y ∈ U, ∀ z ∈ U, G y = G z)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    chartTangentEquiv U x (g.leviCivitaConnection (chartVecSection U V hV) x v) =
      fderiv ℝ V x.1 (chartTangentEquiv U x v) := by
  intro g
  have hV_diff : DifferentiableAt ℝ V x.1 :=
    ((contDiffOn_pi.mpr hV).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hdG (a b c : Fin n) : partialDeriv (fun y ↦ G y a b) c x.1 = 0 := by
    have hconst : (fun y ↦ G y a b) =ᶠ[𝓝 x.1] fun _ ↦ G x.1 a b := by
      filter_upwards [U.isOpen.mem_nhds x.2] with y hy
      rw [hG_const y hy x.1 x.2]
    rw [partialDeriv_congr_of_eventuallyEq hconst, partialDeriv_const]
  have hcoord (α ν : Fin n) :
      partialDeriv (fun y ↦ V y α) ν x.1 = fderiv ℝ V x.1 (Pi.single ν (1 : ℝ)) α := by
    have hproj : fderiv ℝ (fun y ↦ V y α) x.1 =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α).comp (fderiv ℝ V x.1) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α).hasFDerivAt).comp
        x.1 hV_diff.hasFDerivAt).fderiv
    simp [partialDeriv, hproj]
  let target : TangentSpace 𝓘(ℝ, Fin n → ℝ) x :=
    (chartTangentEquiv U x).symm (fderiv ℝ V x.1 (chartTangentEquiv U x v))
  suffices heq : g.leviCivitaConnection (chartVecSection U V hV) x v = target by
    rw [heq]
    exact (chartTangentEquiv U x).apply_symm_apply _
  have hpair_basis (ν μ : Fin n) :
      g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
          (chartCoordBasis U x μ) =
        g x ((chartTangentEquiv U x).symm (fderiv ℝ V x.1 (Pi.single ν (1 : ℝ))))
          (chartCoordBasis U x μ) := by
    rw [chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x ν μ]
    simp only [hdG, add_zero, sub_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [chartMetricOfMatrix_apply, (chartTangentEquiv U x).apply_symm_apply,
      chartTangentEquiv_chartCoordBasis]
    have hsum :
        ∑ i : Fin n, ∑ j : Fin n,
          G x.1 i j * fderiv ℝ V x.1 (Pi.single ν (1 : ℝ)) i *
            (Pi.single μ (1 : ℝ) : Fin n → ℝ) j =
          ∑ i : Fin n, G x.1 i μ * fderiv ℝ V x.1 (Pi.single ν (1 : ℝ)) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.single_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hcoord α ν, (hG_symm x.1 x.2).apply α μ]
  have htarget_sum :
      target = ∑ ν : Fin n, chartTangentEquiv U x v ν •
        (chartTangentEquiv U x).symm (fderiv ℝ V x.1 (Pi.single ν (1 : ℝ))) := by
    apply (chartTangentEquiv U x).injective
    simp only [target, ContinuousLinearEquiv.apply_symm_apply, map_sum, map_smul]
    have hv_eq : chartTangentEquiv U x v =
        ∑ ν : Fin n, chartTangentEquiv U x v ν • Pi.single ν (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv_eq, map_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ map_smul _ _ _
  have hpair_all (w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
      g x (g.leviCivitaConnection (chartVecSection U V hV) x v) w = g x target w := by
    conv_lhs => rw [tangent_eq_sum_chartCoordBasis U x v, tangent_eq_sum_chartCoordBasis U x w]
    conv_rhs => rw [htarget_sum, tangent_eq_sum_chartCoordBasis U x w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hpair_basis μ ν]
  apply sub_eq_zero.mp
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (g.leviCivitaConnection (chartVecSection U V hV) x v - target) w = 0
  rw [map_sub, sub_apply, hpair_all w, sub_self]

/-- **Flat / constant-matrix divergence**: if `G` is constant on `U`, then
`div(V) = ∑ μ, ∂_μ V^μ`. -/
theorem chartMetricOfMatrix_const_divVec
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (hG_const : ∀ y ∈ U, ∀ z ∈ U, G y = G z)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    divVec g.leviCivitaConnection (chartVecSection U V hV) x =
      ∑ μ : Fin n, partialDeriv (fun y ↦ V y μ) μ x.1 := by
  intro g
  rw [chartMetricOfMatrix_divVec_explicit U G hG_smooth hG_symm hG_nd V hV x]
  have hdG (a b c : Fin n) : partialDeriv (fun y ↦ G y a b) c x.1 = 0 := by
    have hconst : (fun y ↦ G y a b) =ᶠ[𝓝 x.1] fun _ ↦ G x.1 a b := by
      filter_upwards [U.isOpen.mem_nhds x.2] with y hy
      rw [hG_const y hy x.1 x.2]
    rw [partialDeriv_congr_of_eventuallyEq hconst, partialDeriv_const]
  simp [hdG]

/-- **Diagonal-metric covariant derivative** on coordinate basis vectors. -/
theorem chartMetricOfMatrix_diag_covDeriv_basis
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hG_diag : ∀ y ∈ U, G y = Matrix.diagonal (d y))
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) =
      d x.1 μ * partialDeriv (fun y ↦ V y μ) ν x.1 +
        (2⁻¹ : ℝ) * (partialDeriv (fun y ↦ d y μ) ν x.1 * V x.1 μ +
          (if μ = ν then ∑ α : Fin n, partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α else 0) -
          partialDeriv (fun y ↦ d y ν) μ x.1 * V x.1 ν) := by
  intro g
  have hG_entry (a b : Fin n) :
      (fun y ↦ G y a b) =ᶠ[𝓝 x.1] fun y ↦ if a = b then d y a else 0 := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [hG_diag y hy, Matrix.diagonal_apply]
  have hdG (a b c : Fin n) :
      partialDeriv (fun y ↦ G y a b) c x.1 =
        if a = b then partialDeriv (fun y ↦ d y a) c x.1 else 0 := by
    rw [partialDeriv_congr_of_eventuallyEq (hG_entry a b)]
    split_ifs
    · rfl
    · exact partialDeriv_const 0 c x.1
  rw [chartMetricOfMatrix_covDeriv_basis U G hG_smooth hG_symm hG_nd V hV x ν μ]
  have hsum1 :
      ∑ α : Fin n, G x.1 μ α * partialDeriv (fun y ↦ V y α) ν x.1 =
        d x.1 μ * partialDeriv (fun y ↦ V y μ) ν x.1 := by
    rw [hG_diag x.1 x.2]
    simp [Matrix.diagonal]
  have hsum2 :
      ∑ α : Fin n, (partialDeriv (fun y ↦ G y μ α) ν x.1 +
          partialDeriv (fun y ↦ G y μ ν) α x.1 -
          partialDeriv (fun y ↦ G y ν α) μ x.1) * V x.1 α =
        partialDeriv (fun y ↦ d y μ) ν x.1 * V x.1 μ +
          (if μ = ν then ∑ α : Fin n, partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α else 0) -
          partialDeriv (fun y ↦ d y ν) μ x.1 * V x.1 ν := by
    simp_rw [hdG, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ α : Fin n, (if μ = α then partialDeriv (fun y ↦ d y μ) ν x.1 else 0) * V x.1 α =
        partialDeriv (fun y ↦ d y μ) ν x.1 * V x.1 μ := by
      simp [ite_mul]
    have h2 : ∑ α : Fin n, (if μ = ν then partialDeriv (fun y ↦ d y μ) α x.1 else 0) * V x.1 α =
        if μ = ν then ∑ α : Fin n, partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α else 0 := by
      split_ifs <;> simp
    have h3 : ∑ α : Fin n, (if ν = α then partialDeriv (fun y ↦ d y ν) μ x.1 else 0) * V x.1 α =
        partialDeriv (fun y ↦ d y ν) μ x.1 * V x.1 ν := by
      simp [ite_mul]
    rw [h1, h2, h3]
  rw [hsum1, hsum2]

/-- **Diagonal-metric divergence formula**:
`div(V) = ∑ μ, (∂_μ V^μ + (1/2) ∑ α, (d_μ)⁻¹ (∂_α d_μ) V^α)`. -/
theorem chartMetricOfMatrix_diag_divVec
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hG_diag : ∀ y ∈ U, G y = Matrix.diagonal (d y))
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hG_symm : ∀ x ∈ U, (G x).IsSymm)
    (hG_nd : ∀ x ∈ U, (G x).det ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    let g := chartMetricOfMatrix U G hG_smooth hG_symm hG_nd
    divVec g.leviCivitaConnection (chartVecSection U V hV) x =
      ∑ μ : Fin n, (partialDeriv (fun y ↦ V y μ) μ x.1 +
        (2⁻¹ : ℝ) * ∑ α : Fin n,
          (d x.1 μ)⁻¹ * partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α) := by
  intro g
  rw [chartMetricOfMatrix_divVec_explicit U G hG_smooth hG_symm hG_nd V hV x]
  have hd_ne (μ : Fin n) : d x.1 μ ≠ 0 := by
    have hdet := hG_nd x.1 x.2
    rw [hG_diag x.1 x.2, Matrix.det_diagonal] at hdet
    exact Finset.prod_ne_zero_iff.mp hdet μ (Finset.mem_univ μ)
  have hmul : G x.1 * Matrix.diagonal (fun μ ↦ (d x.1 μ)⁻¹) = 1 := by
    rw [hG_diag x.1 x.2, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hd_ne i)]
    · simp [hij]
  have hinv : (G x.1)⁻¹ = Matrix.diagonal (fun μ ↦ (d x.1 μ)⁻¹) :=
    Matrix.inv_eq_right_inv hmul
  have hG_entry (μ : Fin n) : (fun y ↦ G y μ μ) =ᶠ[𝓝 x.1] fun y ↦ d y μ := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [hG_diag y hy, Matrix.diagonal_apply_eq]
  rw [hinv, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hdiag_sum :
      ∑ ν : Fin n, ∑ α : Fin n,
        Matrix.diagonal (fun k ↦ (d x.1 k)⁻¹) μ ν * partialDeriv (fun y ↦ G y μ ν) α x.1 *
          V x.1 α =
      ∑ α : Fin n, (d x.1 μ)⁻¹ * partialDeriv (fun y ↦ G y μ μ) α x.1 * V x.1 α := by
    rw [Finset.sum_eq_single μ]
    · simp [Matrix.diagonal_apply_eq]
    · intro ν _ hν
      simp [Matrix.diagonal_apply_ne' _ hν]
    · intro hμ
      exact (hμ (Finset.mem_univ μ)).elim
  rw [hdiag_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [partialDeriv_congr_of_eventuallyEq (hG_entry μ)]

/-- Specialization of `chartMetricOfMatrix_diag_covDeriv_basis` to `chartMetricOfDiag`. -/
theorem chartMetricOfDiag_covDeriv_basis
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    let g := chartMetricOfDiag U d hd_smooth hd_ne
    g x (g.leviCivitaConnection (chartVecSection U V hV) x (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) =
      d x.1 μ * partialDeriv (fun y ↦ V y μ) ν x.1 +
        (2⁻¹ : ℝ) * (partialDeriv (fun y ↦ d y μ) ν x.1 * V x.1 μ +
          (if μ = ν then ∑ α : Fin n, partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α else 0) -
          partialDeriv (fun y ↦ d y ν) μ x.1 * V x.1 ν) :=
  chartMetricOfMatrix_diag_covDeriv_basis U (fun y ↦ Matrix.diagonal (d y)) d
    (fun _ _ ↦ rfl) _ _ _ V hV x ν μ

/-- Specialization of `chartMetricOfMatrix_diag_divVec` to `chartMetricOfDiag`. -/
theorem chartMetricOfDiag_divVec
    (U : TopologicalSpace.Opens (Fin n → ℝ))
    (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    let g := chartMetricOfDiag U d hd_smooth hd_ne
    divVec g.leviCivitaConnection (chartVecSection U V hV) x =
      ∑ μ : Fin n, (partialDeriv (fun y ↦ V y μ) μ x.1 +
        (2⁻¹ : ℝ) * ∑ α : Fin n,
          (d x.1 μ)⁻¹ * partialDeriv (fun y ↦ d y μ) α x.1 * V x.1 α) :=
  chartMetricOfMatrix_diag_divVec U (fun y ↦ Matrix.diagonal (d y)) d
    (fun _ _ ↦ rfl) _ _ _ V hV x

end LeviCivitaCoords

/-! ### 6. Lorentzian Signature Criteria and 4D Minkowski Spacetime -/

section LorentzianAndMinkowski

/-- **Pointwise Lorentzian signature criterion** on an `(m + 1)`-dimensional open chart: a
nondegenerate metric has signature `(m, 1)` at `x` whenever there exist one timelike vector `e₀`
and `m` pairwise orthogonal spacelike vectors `e : Fin m → TangentSpace`. -/
theorem signature_eq_lorentzian_of_frame {m : ℕ}
    {U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := U)) (x : U)
    (e₀ : TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x) (he₀ : g x e₀ e₀ < 0)
    (e : Fin m → TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x)
    (he_pos : ∀ i, 0 < g x (e i) (e i))
    (he_ortho : ∀ i j, i ≠ j → g x (e i) (e j) = 0) :
    g.signature x = (m, 1) := by
  let B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x) := (g x).toBilinForm
  have hpos_le : m ≤ _root_.sigPos B.toQuadraticMap := by
    have h := LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B (v := e)
      (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ he_ortho i j hij) he_pos
    simpa only [Fintype.card_fin] using h
  have hneg_le : 1 ≤ _root_.sigNeg B.toQuadraticMap := by
    have h := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B
      (v := fun _ : Unit ↦ e₀)
      (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (fun _ ↦ he₀)
    simpa only [Fintype.card_unit] using h
  have hQnd : B.toQuadraticMap.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hQnd
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x) = m + 1 := by
    rw [(chartTangentEquiv U x).toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  rw [hdim] at hsum
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]
    change _root_.sigPos B.toQuadraticMap = m
    omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]
    change _root_.sigNeg B.toQuadraticMap = 1
    omega

/-- A smooth nondegenerate metric on an `(m + 1)`-dimensional open chart is Lorentzian of signature
`(m, 1)` if at every point `x : U` there exist one timelike vector and `m` pairwise orthogonal
spacelike vectors. -/
theorem isLorentzianMetric_of_frame {m : ℕ}
    {U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := U))
    (hframe : ∀ x : U,
      ∃ (e₀ : TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x)
        (e : Fin m → TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x),
        g x e₀ e₀ < 0 ∧ (∀ i, 0 < g x (e i) (e i)) ∧ (∀ i j, i ≠ j → g x (e i) (e j) = 0)) :
    IsLorentzianMetric m g := by
  rw [isLorentzianMetric_iff]
  intro x
  obtain ⟨e₀, e, he₀, hpos, hortho⟩ := hframe x
  exact signature_eq_lorentzian_of_frame g x e₀ he₀ e hpos hortho

/-- A diagonal coordinate metric `diag(d₀, d₁, ..., d_m)` on `U ⊆ ℝ^{m+1}` with `d₀ < 0` and
`d_{i+1} > 0` everywhere on `U` is Lorentzian of signature `(m, 1)`. -/
theorem isLorentzianMetric_chartMetricOfDiag {m : ℕ}
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ))
    (d : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U)
    (hd0 : ∀ x ∈ U, d x 0 < 0)
    (hdi : ∀ x ∈ U, ∀ i : Fin m, 0 < d x i.succ) :
    IsLorentzianMetric m (chartMetricOfDiag U d hd_smooth (fun x hx j ↦ by
      refine Fin.cases (hd0 x hx).ne (fun i ↦ (hdi x hx i).ne') j)) := by
  refine isLorentzianMetric_of_frame _ fun x ↦ ?_
  refine ⟨chartCoordBasis U x 0, fun i ↦ chartCoordBasis U x i.succ, ?_, ?_, ?_⟩
  · rw [chartMetricOfDiag_apply_basis]; simp [hd0 x.1 x.2]
  · intro i; rw [chartMetricOfDiag_apply_basis]; simp [hdi x.1 x.2 i]
  · intro i j hij
    rw [chartMetricOfDiag_apply_basis]
    simp [Fin.succ_inj.ne.mpr hij]

/-- The 4D Minkowski metric matrix `η = diag(-1, 1, 1, 1)` in `(-, +, +, +)` signature. -/
def minkowskiMatrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

theorem minkowskiMatrix4_isSymm : minkowskiMatrix4.IsSymm :=
  Matrix.isSymm_diagonal _

theorem minkowskiMatrix4_det : minkowskiMatrix4.det = -1 := by
  rw [minkowskiMatrix4, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

theorem minkowskiMatrix4_det_ne_zero : minkowskiMatrix4.det ≠ 0 := by
  rw [minkowskiMatrix4_det]
  norm_num

theorem minkowskiMatrix4_mul_self : minkowskiMatrix4 * minkowskiMatrix4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix4, Matrix.mul_apply, Fin.sum_univ_four]

theorem minkowskiMatrix4_inv : minkowskiMatrix4⁻¹ = minkowskiMatrix4 :=
  Matrix.inv_eq_right_inv minkowskiMatrix4_mul_self

/-- A 4D smooth nondegenerate metric on `U : TopologicalSpace.Opens (Fin 4 → ℝ)` admitting a
pointwise `minkowskiMatrix4`-orthonormal tetrad `E : U → Fin 4 → (Fin 4 → ℝ)` is Lorentzian of
signature `(3, 1)`. -/
theorem isLorentzianMetric_of_tetrad4 {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    (E : U → Fin 4 → (Fin 4 → ℝ))
    (hE : ∀ (x : U) (A B : Fin 4),
      g x ((chartTangentEquiv U x).symm (E x A)) ((chartTangentEquiv U x).symm (E x B)) =
        minkowskiMatrix4 A B) :
    IsLorentzianMetric 3 g := by
  refine isLorentzianMetric_of_frame g fun x ↦ ?_
  refine ⟨(chartTangentEquiv U x).symm (E x 0),
    fun i ↦ (chartTangentEquiv U x).symm (E x i.succ), ?_, ?_, ?_⟩
  · rw [hE x 0 0]; norm_num [minkowskiMatrix4]
  · intro i
    rw [hE x i.succ i.succ]
    fin_cases i <;> norm_num [minkowskiMatrix4]
  · intro i j hij
    rw [hE x i.succ j.succ]
    have hne : i.succ ≠ j.succ := Fin.succ_inj.ne.mpr hij
    simp [minkowskiMatrix4, Matrix.diagonal, hne]

/-- The canonical 4D Minkowski metric `η = diag(-1, 1, 1, 1)` on any open subset
`U : TopologicalSpace.Opens (Fin 4 → ℝ)`. -/
def minkowskiMetric4 (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) :=
  chartMetricOfMatrix U (fun _ ↦ minkowskiMatrix4)
    (fun _ _ ↦ contDiffOn_const)
    (fun _ _ ↦ minkowskiMatrix4_isSymm)
    (fun _ _ ↦ minkowskiMatrix4_det_ne_zero)

/-- Evaluation of `minkowskiMetric4 U` on tangent vectors in coordinates. -/
@[simp]
theorem minkowskiMetric4_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    minkowskiMetric4 U x v w =
      -chartTangentEquiv U x v 0 * chartTangentEquiv U x w 0 +
        chartTangentEquiv U x v 1 * chartTangentEquiv U x w 1 +
        chartTangentEquiv U x v 2 * chartTangentEquiv U x w 2 +
        chartTangentEquiv U x v 3 * chartTangentEquiv U x w 3 := by
  rw [minkowskiMetric4, chartMetricOfMatrix_apply]
  simp only [minkowskiMatrix4, Matrix.diagonal, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Evaluation of `minkowskiMetric4 U` on coordinate basis vectors. -/
theorem minkowskiMetric4_apply_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (μ ν : Fin 4) :
    minkowskiMetric4 U x (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      minkowskiMatrix4 μ ν :=
  chartMetricOfMatrix_apply_basis U (fun _ ↦ minkowskiMatrix4)
    (fun _ _ ↦ contDiffOn_const) (fun _ _ ↦ minkowskiMatrix4_isSymm)
    (fun _ _ ↦ minkowskiMatrix4_det_ne_zero) x μ ν

/-- The 4D Minkowski metric on any open subset `U ⊆ ℝ⁴` has Lorentzian signature `(3, 1)`. -/
theorem isLorentzianMetric_minkowskiMetric4 (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    IsLorentzianMetric 3 (minkowskiMetric4 U) := by
  refine isLorentzianMetric_of_tetrad4 (minkowskiMetric4 U)
    (fun _ A ↦ Pi.single A (1 : ℝ)) fun x A B ↦ ?_
  rw [chartTangentEquiv_symm_single, chartTangentEquiv_symm_single]
  exact minkowskiMetric4_apply_basis U x A B

/-- The Levi-Civita covariant derivative of a smooth vector field in 4D Minkowski space is its
ordinary Fréchet derivative. -/
theorem minkowskiMetric4_covDeriv (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (V : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    chartTangentEquiv U x
        ((minkowskiMetric4 U).leviCivitaConnection (chartVecSection U V hV) x v) =
      fderiv ℝ V x.1 (chartTangentEquiv U x v) :=
  chartMetricOfMatrix_const_covDeriv U (fun _ ↦ minkowskiMatrix4)
    (fun _ _ ↦ contDiffOn_const) (fun _ _ ↦ minkowskiMatrix4_isSymm)
    (fun _ _ ↦ minkowskiMatrix4_det_ne_zero) (fun _ _ _ _ ↦ rfl) V hV x v

/-- Coordinate basis pairing of the 4D Minkowski covariant derivative:
`η_x(∇_{∂_ν} V, ∂_μ) = η_{μμ} ∂_ν V^μ`. -/
theorem minkowskiMetric4_covDeriv_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (V : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin 4) :
    minkowskiMetric4 U x
        ((minkowskiMetric4 U).leviCivitaConnection (chartVecSection U V hV) x
          (chartCoordBasis U x ν))
        (chartCoordBasis U x μ) =
      minkowskiMatrix4 μ μ * partialDeriv (fun y ↦ V y μ) ν x.1 := by
  have h := chartMetricOfMatrix_diag_covDeriv_basis U (fun _ ↦ minkowskiMatrix4)
    (fun _ ↦ ![-1, 1, 1, 1]) (fun _ _ ↦ rfl)
    (fun _ _ ↦ contDiffOn_const) (fun _ _ ↦ minkowskiMatrix4_isSymm)
    (fun _ _ ↦ minkowskiMatrix4_det_ne_zero) V hV x ν μ
  simpa [minkowskiMetric4, minkowskiMatrix4] using h

/-- The divergence of a smooth vector field in 4D Minkowski space is `∑ μ, ∂_μ V^μ`. -/
theorem minkowskiMetric4_divVec (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (V : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U) (x : U) :
    divVec (minkowskiMetric4 U).leviCivitaConnection (chartVecSection U V hV) x =
      ∑ μ : Fin 4, partialDeriv (fun y ↦ V y μ) μ x.1 :=
  chartMetricOfMatrix_const_divVec U (fun _ ↦ minkowskiMatrix4)
    (fun _ _ ↦ contDiffOn_const) (fun _ _ ↦ minkowskiMatrix4_isSymm)
    (fun _ _ ↦ minkowskiMatrix4_det_ne_zero) (fun _ _ _ _ ↦ rfl) V hV x

end LorentzianAndMinkowski

end Papers.arxiv_2408_16513
