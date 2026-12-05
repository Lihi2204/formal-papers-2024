module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v1), https://arxiv.org/abs/2405.13392v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13392.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian

/-!
# Local-Coordinate Characterization and Metric Independence of DSE

Formalizes Appendix B (`app:localdefDSE`) and the metric-independence Fact of Section 2.1 of
`arXiv:2405.13392v1`:

* Coordinate gradient vectors (`chartGradXVec`, `chartGradYVec`), coordinate Hessian matrices
  (`chartNegHessYMatrix`, `chartHessXMatrix`, `chartCrossMatrix`), and `ChartDSE`.
* Canonical trivialization tangent basis `chartTangentBasis`.
* Coordinate Gram-matrix relations for partial gradients, Hessians, cross-gradients, and the
  Schur complement.
* Equivalence `isDSE_iff_chartDSE` and metric invariance `isDSE_iff_of_riemannianBundle`.

## Source correspondence

* Section 2.1 (`eqs. (5)–(7)`, metric-invariance Fact), Appendix B (`app:localdefDSE`,
  eqs. (14)–(25)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Manifold Module Optimization.RiemannianNewton Riemannian.Tensor
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Local-Coordinate Derivatives and `ChartDSE` -/

section ChartCoordinates

section ChartCoordX

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Coordinate gradient vector `∂_{u₁} f̄(u₁*, u₂*)` in `Module.finBasis ℝ E₁`. -/
def chartGradXVec (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    Fin (Module.finrank ℝ E₁) → ℝ :=
  fun i ↦ fderiv ℝ (fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y))
    (extChartAt I₁ x x) (Module.finBasis ℝ E₁ i)

@[simp]
theorem chartGradXVec_apply (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂)
    (i : Fin (Module.finrank ℝ E₁)) :
    chartGradXVec I₁ I₂ f x y i =
      fderiv ℝ (fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y))
        (extChartAt I₁ x x) (Module.finBasis ℝ E₁ i) := rfl

/-- Coordinate matrix `C = ∂²_{u₁ u₁} f̄(u₁*, u₂*)` (Equation (16)). -/
def chartHessXMatrix (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    Matrix (Fin (Module.finrank ℝ E₁)) (Fin (Module.finrank ℝ E₁)) ℝ :=
  Matrix.of fun i₁ i₂ ↦
    fderiv ℝ (fderiv ℝ (fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y)))
      (extChartAt I₁ x x) (Module.finBasis ℝ E₁ i₁) (Module.finBasis ℝ E₁ i₂)

@[simp]
theorem chartHessXMatrix_apply (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂)
    (i₁ i₂ : Fin (Module.finrank ℝ E₁)) :
    chartHessXMatrix I₁ I₂ f x y i₁ i₂ =
      fderiv ℝ (fderiv ℝ (fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y)))
        (extChartAt I₁ x x) (Module.finBasis ℝ E₁ i₁) (Module.finBasis ℝ E₁ i₂) := rfl

/-- Symmetry of `chartHessXMatrix` when `f` is `C²` at `(x, y)`. -/
theorem chartHessXMatrix_isHermitian [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    (chartHessXMatrix I₁ I₂ f x y).IsHermitian := by
  ext i₁ i₂
  simp only [Matrix.conjTranspose_apply, star_trivial, chartHessXMatrix_apply]
  have hF1 : ContDiffAt ℝ 2 (fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y))
      (extChartAt I₁ x x) :=
    ContDiffAt.comp (g := chartFun I₁ I₂ f x y) (extChartAt I₁ x x)
      (contDiffAt_chartFun I₁ I₂ hf) (contDiffAt_id.prodMk contDiffAt_const)
  exact hF1.isSymmSndFDerivAt (by simp) _ _

end ChartCoordX

section ChartCoordY

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Coordinate gradient vector `∂_{u₂} f̄(u₁*, u₂*)` in `Module.finBasis ℝ E₂`. -/
def chartGradYVec (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    Fin (Module.finrank ℝ E₂) → ℝ :=
  fun j ↦ fderiv ℝ (fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂))
    (extChartAt I₂ y y) (Module.finBasis ℝ E₂ j)

@[simp]
theorem chartGradYVec_apply (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂)
    (j : Fin (Module.finrank ℝ E₂)) :
    chartGradYVec I₁ I₂ f x y j =
      fderiv ℝ (fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂))
        (extChartAt I₂ y y) (Module.finBasis ℝ E₂ j) := rfl

/-- Coordinate matrix `A = -∂²_{u₂ u₂} f̄(u₁*, u₂*)` (Equation (16)). -/
def chartNegHessYMatrix (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    Matrix (Fin (Module.finrank ℝ E₂)) (Fin (Module.finrank ℝ E₂)) ℝ :=
  Matrix.of fun j₁ j₂ ↦
    -fderiv ℝ (fderiv ℝ (fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂)))
      (extChartAt I₂ y y) (Module.finBasis ℝ E₂ j₁) (Module.finBasis ℝ E₂ j₂)

@[simp]
theorem chartNegHessYMatrix_apply (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂)
    (j₁ j₂ : Fin (Module.finrank ℝ E₂)) :
    chartNegHessYMatrix I₁ I₂ f x y j₁ j₂ =
      -fderiv ℝ (fderiv ℝ (fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂)))
        (extChartAt I₂ y y) (Module.finBasis ℝ E₂ j₁) (Module.finBasis ℝ E₂ j₂) := rfl

/-- Symmetry of `chartNegHessYMatrix` when `f` is `C²` at `(x, y)`. -/
theorem chartNegHessYMatrix_isHermitian [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    (chartNegHessYMatrix I₁ I₂ f x y).IsHermitian := by
  ext j₁ j₂
  simp only [Matrix.conjTranspose_apply, star_trivial, chartNegHessYMatrix_apply, neg_inj]
  have hF2 : ContDiffAt ℝ 2 (fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂))
      (extChartAt I₂ y y) :=
    ContDiffAt.comp (g := chartFun I₁ I₂ f x y) (extChartAt I₂ y y)
      (contDiffAt_chartFun I₁ I₂ hf) (contDiffAt_const.prodMk contDiffAt_id)
  exact hF2.isSymmSndFDerivAt (by simp) _ _

end ChartCoordY

section ChartCoordCross

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Coordinate mixed-derivative matrix `B = ∂²_{u₂ u₁} f̄(u₁*, u₂*)` (Equation (16)), with
entry `(i, j) = ∂²_{u₁,ᵢ u₂,ⱼ} f̄(u₁*, u₂*)`. -/
def chartCrossMatrix (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    Matrix (Fin (Module.finrank ℝ E₁)) (Fin (Module.finrank ℝ E₂)) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (chartFun I₁ I₂ f x y)) (extChartAt I₁ x x, extChartAt I₂ y y)
      (Module.finBasis ℝ E₁ i, 0) (0, Module.finBasis ℝ E₂ j)

@[simp]
theorem chartCrossMatrix_apply (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂)
    (i : Fin (Module.finrank ℝ E₁)) (j : Fin (Module.finrank ℝ E₂)) :
    chartCrossMatrix I₁ I₂ f x y i j =
      fderiv ℝ (fderiv ℝ (chartFun I₁ I₂ f x y)) (extChartAt I₁ x x, extChartAt I₂ y y)
        (Module.finBasis ℝ E₁ i, 0) (0, Module.finBasis ℝ E₂ j) := rfl

/-- Local-coordinate characterization of a Differential Stackelberg Equilibrium (`eqs. (5)–(7)`
and Appendix B). This depends only on the smooth manifold structure and not on the Riemannian
metric. -/
structure ChartDSE (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : Prop where
  gradX_eq_zero : chartGradXVec I₁ I₂ f x y = 0
  gradY_eq_zero : chartGradYVec I₁ I₂ f x y = 0
  negHessY_posDef : (chartNegHessYMatrix I₁ I₂ f x y).PosDef
  schur_posDef : (chartHessXMatrix I₁ I₂ f x y +
    chartCrossMatrix I₁ I₂ f x y * (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ *
      (chartCrossMatrix I₁ I₂ f x y)ᵀ).PosDef

end ChartCoordCross

end ChartCoordinates

/-! ### 2. Chart Tangent Basis and Helper Identities -/

section ChartTangentBasis

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Canonical basis of `TangentSpace I x` induced by `Module.finBasis ℝ E` via the preferred
tangent trivialization at `x`. -/
def chartTangentBasis (x : M) : Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source H x)

theorem chartTangentBasis_apply (x : M) (i : Fin (Module.finrank ℝ E)) :
    chartTangentBasis I x i = chartLocalFrame (I := I) x i x :=
  (chartLocalFrame_apply_of_mem_chart_source (I := I) x (mem_chart_source H x) i).symm

private lemma tangentSpaceCastModel_chartTangentBasis (x : M) (i : Fin (Module.finrank ℝ E)) :
    tangentSpaceCastModel I x (chartTangentBasis I x i) = Module.finBasis ℝ E i := by
  rw [chartTangentBasis_apply, chartLocalFrame_eq_symmL,
    TauCeti.Manifold.symmL_trivializationAt_self]
  rfl

private lemma continuousLinearMapAt_chartTangentBasis (x : M) (i : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
      (chartTangentBasis I x i) = Module.finBasis ℝ E i := by
  rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self, chartTangentBasis_apply,
    chartLocalFrame_eq_symmL, TauCeti.Manifold.symmL_trivializationAt_self]

private lemma chartGramMatrix_self_apply [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    chartGramMatrix (I := I) x x i j =
      ⟪chartTangentBasis I x i, chartTangentBasis I x j⟫_ℝ := by
  rw [chartGramMatrix_apply, chartTangentBasis_apply, chartTangentBasis_apply]

private lemma inner_eq_dotProduct_chartGramMatrix
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) (u w : TangentSpace I x) :
    ⟪u, w⟫_ℝ =
      dotProduct ((chartTangentBasis I x).equivFun u)
        (chartGramMatrix (I := I) x x *ᵥ (chartTangentBasis I x).equivFun w) := by
  let b := chartTangentBasis I x
  conv_lhs => rw [← b.sum_repr u]
  rw [sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_lhs => rw [← b.sum_repr w]
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, chartGramMatrix_self_apply]
  change b.equivFun u i * (b.equivFun w j * ⟪b i, b j⟫_ℝ) = _
  ring

private lemma mvfderiv_chartTangentBasis [I.Boundaryless] (g : M → ℝ) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    mvfderiv I g x (chartTangentBasis I x i) =
      fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x) (Module.finBasis ℝ E i) := by
  by_cases hg : MDifferentiableAt I 𝓘(ℝ) g x
  · rw [chartTangentBasis_apply, mvfderiv_chartLocalFrame x (mem_chart_source H x) hg i]
  · have hfd : ¬ DifferentiableAt ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x) :=
      mt TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr hg
    rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg, ContinuousLinearMap.comp_zero,
      zero_apply, fderiv_zero_of_not_differentiableAt hfd, zero_apply]

end ChartTangentBasis

section MatrixHelpers

private lemma toMatrix_mulVec_equivFun {ι κ V₁ V₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (b₁ : Basis ι ℝ V₁) (b₂ : Basis κ ℝ V₂) (T : V₁ →L[ℝ] V₂) (v : V₁) :
    LinearMap.toMatrix b₁ b₂ T.toLinearMap *ᵥ b₁.equivFun v = b₂.equivFun (T v) := by
  classical
  let _ := Fintype.ofFinite κ
  ext j
  exact congrFun (LinearMap.toMatrix_mulVec_repr b₁ b₂ T.toLinearMap v) j

end MatrixHelpers

section Slices

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

private lemma contMDiffAt_sliceX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    ContMDiffAt I₁ 𝓘(ℝ) 2 (fun x' ↦ f (x', y)) x :=
  hf.comp x (contMDiffAt_id.prodMk contMDiffAt_const)

private lemma contMDiffAt_sliceY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    ContMDiffAt I₂ 𝓘(ℝ) 2 (fun y' ↦ f (x, y')) y :=
  hf.comp y (contMDiffAt_const.prodMk contMDiffAt_id)

end Slices

/-! ### 3. Local-Coordinate Gram-Matrix Identities -/

section LocalCoordinateEquivalence

section GradXSum

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {M₂ : Type*}

/-- On any chart neighborhood `(chartAt H₁ x₀).source`, `gradX` expands in `chartLocalFrame`
with coefficients `chartInvGramMatrix *ᵥ ...` (`eq:gradrelation1`). -/
theorem gradX_eq_sum_chartLocalFrame (f : M₁ × M₂ → ℝ) (x₀ : M₁) {x : M₁}
    (hx : x ∈ (chartAt H₁ x₀).source) (y : M₂) :
    gradX I₁ f x y =
      ∑ i, (chartInvGramMatrix (I := I₁) x₀ x *ᵥ
        fun j ↦ mvfderiv I₁ (fun z ↦ f (z, y)) x (chartLocalFrame (I := I₁) x₀ j x)) i •
          chartLocalFrame (I := I₁) x₀ i x := by
  rw [gradX_def, mgradient_def]
  exact rieszDual_eq_sum_chartLocalFrame (I := I₁) x₀ hx _

end GradXSum

section GradXCoords

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- At `(x, y)`, `chartGramMatrix I₁ x x *ᵥ (chartTangentBasis I₁ x).equivFun (gradX I₁ f x y)`
equals `chartGradXVec I₁ I₂ f x y` (`eq:gradrelation1` at `(x, y)`). -/
theorem chartGramMatrix_mulVec_gradX (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    chartGramMatrix (I := I₁) x x *ᵥ
        ((chartTangentBasis I₁ x).equivFun (gradX I₁ f x y)) =
      chartGradXVec I₁ I₂ f x y := by
  let b₁ := chartTangentBasis I₁ x
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hexp : ∑ j, chartGramMatrix (I := I₁) x x i j * b₁.equivFun (gradX I₁ f x y) j =
      ⟪b₁ i, gradX I₁ f x y⟫_ℝ := by
    conv_rhs => rw [← b₁.sum_repr (gradX I₁ f x y)]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, chartGramMatrix_self_apply, mul_comm]
    rfl
  rw [hexp, gradX_def, inner_mgradient_right, mvfderiv_chartTangentBasis]
  have hcomp : (fun z ↦ f (z, y)) ∘ (extChartAt I₁ x).symm =
      fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y) := by
    ext u₁
    simp [chartFun_def]
  rw [hcomp]
  rfl

theorem gradX_eq_zero_iff_chartGradXVec_eq_zero (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gradX I₁ f x y = 0 ↔ chartGradXVec I₁ I₂ f x y = 0 := by
  constructor
  · intro h
    rw [← chartGramMatrix_mulVec_gradX I₁ I₂ f x y, h, map_zero, Matrix.mulVec_zero]
  · intro h
    have hmul := chartGramMatrix_mulVec_gradX I₁ I₂ f x y
    rw [h] at hmul
    have hinv : chartInvGramMatrix (I := I₁) x x * chartGramMatrix (I := I₁) x x = 1 :=
      chartInvGramMatrix_mul_chartGramMatrix x (mem_chart_source H₁ x)
    have hcoeff : (chartTangentBasis I₁ x).equivFun (gradX I₁ f x y) = 0 := by
      calc (chartTangentBasis I₁ x).equivFun (gradX I₁ f x y)
          = (1 : Matrix _ _ ℝ) *ᵥ (chartTangentBasis I₁ x).equivFun (gradX I₁ f x y) :=
            (Matrix.one_mulVec _).symm
        _ = (chartInvGramMatrix (I := I₁) x x * chartGramMatrix (I := I₁) x x) *ᵥ
            (chartTangentBasis I₁ x).equivFun (gradX I₁ f x y) := by rw [hinv]
        _ = chartInvGramMatrix (I := I₁) x x *ᵥ
            (chartGramMatrix (I := I₁) x x *ᵥ
              (chartTangentBasis I₁ x).equivFun (gradX I₁ f x y)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact (chartTangentBasis I₁ x).equivFun.injective (by rw [hcoeff, map_zero])

end GradXCoords

section GradYSum

variable
  {M₁ : Type*}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- On any chart neighborhood `(chartAt H₂ y₀).source`, `gradY` expands in `chartLocalFrame`
with coefficients `chartInvGramMatrix *ᵥ ...` (`eq:gradrelation2`). -/
theorem gradY_eq_sum_chartLocalFrame (f : M₁ × M₂ → ℝ) (x : M₁) (y₀ : M₂) {y : M₂}
    (hy : y ∈ (chartAt H₂ y₀).source) :
    gradY I₂ f x y =
      ∑ j, (chartInvGramMatrix (I := I₂) y₀ y *ᵥ
        fun k ↦ mvfderiv I₂ (fun z ↦ f (x, z)) y (chartLocalFrame (I := I₂) y₀ k y)) j •
          chartLocalFrame (I := I₂) y₀ j y := by
  rw [gradY_def, mgradient_def]
  exact rieszDual_eq_sum_chartLocalFrame (I := I₂) y₀ hy _

end GradYSum

section GradYCoords

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- At `(x, y)`, `chartGramMatrix I₂ y y *ᵥ (chartTangentBasis I₂ y).equivFun (gradY I₂ f x y)`
equals `chartGradYVec I₁ I₂ f x y` (`eq:gradrelation2` at `(x, y)`). -/
theorem chartGramMatrix_mulVec_gradY (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    chartGramMatrix (I := I₂) y y *ᵥ
        ((chartTangentBasis I₂ y).equivFun (gradY I₂ f x y)) =
      chartGradYVec I₁ I₂ f x y := by
  let b₂ := chartTangentBasis I₂ y
  ext j
  rw [Matrix.mulVec, dotProduct]
  have hexp : ∑ k, chartGramMatrix (I := I₂) y y j k * b₂.equivFun (gradY I₂ f x y) k =
      ⟪b₂ j, gradY I₂ f x y⟫_ℝ := by
    conv_rhs => rw [← b₂.sum_repr (gradY I₂ f x y)]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, chartGramMatrix_self_apply, mul_comm]
    rfl
  rw [hexp, gradY_def, inner_mgradient_right, mvfderiv_chartTangentBasis]
  have hcomp : (fun z ↦ f (x, z)) ∘ (extChartAt I₂ y).symm =
      fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂) := by
    ext u₂
    simp [chartFun_def]
  rw [hcomp]
  rfl

theorem gradY_eq_zero_iff_chartGradYVec_eq_zero (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gradY I₂ f x y = 0 ↔ chartGradYVec I₁ I₂ f x y = 0 := by
  constructor
  · intro h
    rw [← chartGramMatrix_mulVec_gradY I₁ I₂ f x y, h, map_zero, Matrix.mulVec_zero]
  · intro h
    have hmul := chartGramMatrix_mulVec_gradY I₁ I₂ f x y
    rw [h] at hmul
    have hinv : chartInvGramMatrix (I := I₂) y y * chartGramMatrix (I := I₂) y y = 1 :=
      chartInvGramMatrix_mul_chartGramMatrix y (mem_chart_source H₂ y)
    have hcoeff : (chartTangentBasis I₂ y).equivFun (gradY I₂ f x y) = 0 := by
      calc (chartTangentBasis I₂ y).equivFun (gradY I₂ f x y)
          = (1 : Matrix _ _ ℝ) *ᵥ (chartTangentBasis I₂ y).equivFun (gradY I₂ f x y) :=
            (Matrix.one_mulVec _).symm
        _ = (chartInvGramMatrix (I := I₂) y y * chartGramMatrix (I := I₂) y y) *ᵥ
            (chartTangentBasis I₂ y).equivFun (gradY I₂ f x y) := by rw [hinv]
        _ = chartInvGramMatrix (I := I₂) y y *ᵥ
            (chartGramMatrix (I := I₂) y y *ᵥ
              (chartTangentBasis I₂ y).equivFun (gradY I₂ f x y)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact (chartTangentBasis I₂ y).equivFun.injective (by rw [hcoeff, map_zero])

end GradYCoords

section NegHessYMatrix

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Matrix relation `ḡ₂ * toMatrix (-Hess_y f) = A` at a `y`-critical point
(`eq:gradrelationG`). -/
theorem chartGramMatrix_mul_toMatrix_negHessY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (hgradY : gradY I₂ f x y = 0) :
    chartGramMatrix (I := I₂) y y *
        LinearMap.toMatrix (chartTangentBasis I₂ y) (chartTangentBasis I₂ y)
          (-hessY I₂ f x y).toLinearMap =
      chartNegHessYMatrix I₁ I₂ f x y := by
  let b₂ := chartTangentBasis I₂ y
  ext j₁ j₂
  rw [Matrix.mul_apply, chartNegHessYMatrix_apply]
  have hL : ∀ k, (LinearMap.toMatrix b₂ b₂ (-hessY I₂ f x y).toLinearMap) k j₂ =
      b₂.equivFun ((-hessY I₂ f x y) (b₂ j₂)) k := fun k ↦
    LinearMap.toMatrix_apply b₂ b₂ _ k j₂
  have hinner : ∑ k, chartGramMatrix (I := I₂) y y j₁ k *
        (LinearMap.toMatrix b₂ b₂ (-hessY I₂ f x y).toLinearMap) k j₂ =
      ⟪b₂ j₁, (-hessY I₂ f x y) (b₂ j₂)⟫_ℝ := by
    have hsum : ∑ k, chartGramMatrix (I := I₂) y y j₁ k *
          (LinearMap.toMatrix b₂ b₂ (-hessY I₂ f x y).toLinearMap) k j₂ =
        ∑ k, ⟪b₂ j₁, b₂ k⟫_ℝ * b₂.equivFun ((-hessY I₂ f x y) (b₂ j₂)) k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hL k, chartGramMatrix_self_apply]
    rw [hsum]
    conv_rhs => rw [← b₂.sum_repr ((-hessY I₂ f x y) (b₂ j₂))]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, mul_comm]
    rfl
  have hsym := isSymmetric_hessY I₂ (contMDiffAt_sliceY I₁ I₂ hf) (b₂ j₁) (b₂ j₂)
  change ⟪hessY I₂ f x y (b₂ j₁), b₂ j₂⟫_ℝ = ⟪b₂ j₁, hessY I₂ f x y (b₂ j₂)⟫_ℝ at hsym
  rw [hinner, neg_apply, inner_neg_right, ← hsym, hessY_def,
    inner_mhessianOp_eq_criticalHessian (contMDiffAt_sliceY I₁ I₂ hf) hgradY,
    criticalHessian_def]
  have hcomp : (fun z ↦ f (x, z)) ∘ (extChartAt I₂ y).symm =
      fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂) := by
    ext u₂
    simp [chartFun_def]
  rw [hcomp]
  change -((fderiv ℝ (fderiv ℝ fun u₂ ↦ chartFun I₁ I₂ f x y (extChartAt I₁ x x, u₂))
        (extChartAt I₂ y y)) (tangentSpaceCastModel I₂ y (chartTangentBasis I₂ y j₁)))
      (tangentSpaceCastModel I₂ y (chartTangentBasis I₂ y j₂)) = _
  rw [tangentSpaceCastModel_chartTangentBasis, tangentSpaceCastModel_chartTangentBasis]

/-- Coordinate quadratic-form identity for `-Hess_y f` (`eq:desHesspd_equiv`). -/
theorem inner_neg_hessY_eq_dotProduct {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (hgradY : gradY I₂ f x y = 0)
    (v : TangentSpace I₂ y) :
    ⟪v, (-hessY I₂ f x y) v⟫_ℝ =
      dotProduct ((chartTangentBasis I₂ y).equivFun v)
        (chartNegHessYMatrix I₁ I₂ f x y *ᵥ (chartTangentBasis I₂ y).equivFun v) := by
  let b₂ := chartTangentBasis I₂ y
  rw [inner_eq_dotProduct_chartGramMatrix (I := I₂) y v ((-hessY I₂ f x y) v),
    ← toMatrix_mulVec_equivFun b₂ b₂ (-hessY I₂ f x y) v, Matrix.mulVec_mulVec,
    chartGramMatrix_mul_toMatrix_negHessY I₁ I₂ hf hgradY]

end NegHessYMatrix

section HessXMatrix

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Matrix relation `ḡ₁ * toMatrix (Hess_x f) = C` at an `x`-critical point (`Appendix B`). -/
theorem chartGramMatrix_mul_toMatrix_hessX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (hgradX : gradX I₁ f x y = 0) :
    chartGramMatrix (I := I₁) x x *
        LinearMap.toMatrix (chartTangentBasis I₁ x) (chartTangentBasis I₁ x)
          (hessX I₁ f x y).toLinearMap =
      chartHessXMatrix I₁ I₂ f x y := by
  let b₁ := chartTangentBasis I₁ x
  ext i₁ i₂
  rw [Matrix.mul_apply, chartHessXMatrix_apply]
  have hL : ∀ k, (LinearMap.toMatrix b₁ b₁ (hessX I₁ f x y).toLinearMap) k i₂ =
      b₁.equivFun ((hessX I₁ f x y) (b₁ i₂)) k := fun k ↦
    LinearMap.toMatrix_apply b₁ b₁ _ k i₂
  have hinner : ∑ k, chartGramMatrix (I := I₁) x x i₁ k *
        (LinearMap.toMatrix b₁ b₁ (hessX I₁ f x y).toLinearMap) k i₂ =
      ⟪b₁ i₁, (hessX I₁ f x y) (b₁ i₂)⟫_ℝ := by
    have hsum : ∑ k, chartGramMatrix (I := I₁) x x i₁ k *
          (LinearMap.toMatrix b₁ b₁ (hessX I₁ f x y).toLinearMap) k i₂ =
        ∑ k, ⟪b₁ i₁, b₁ k⟫_ℝ * b₁.equivFun ((hessX I₁ f x y) (b₁ i₂)) k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hL k, chartGramMatrix_self_apply]
    rw [hsum]
    conv_rhs => rw [← b₁.sum_repr ((hessX I₁ f x y) (b₁ i₂))]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, mul_comm]
    rfl
  have hsym := isSymmetric_hessX I₁ (contMDiffAt_sliceX I₁ I₂ hf) (b₁ i₁) (b₁ i₂)
  change ⟪hessX I₁ f x y (b₁ i₁), b₁ i₂⟫_ℝ = ⟪b₁ i₁, hessX I₁ f x y (b₁ i₂)⟫_ℝ at hsym
  rw [hinner, ← hsym, hessX_def,
    inner_mhessianOp_eq_criticalHessian (contMDiffAt_sliceX I₁ I₂ hf) hgradX,
    criticalHessian_def]
  have hcomp : (fun z ↦ f (z, y)) ∘ (extChartAt I₁ x).symm =
      fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y) := by
    ext u₁
    simp [chartFun_def]
  rw [hcomp]
  change ((fderiv ℝ (fderiv ℝ fun u₁ ↦ chartFun I₁ I₂ f x y (u₁, extChartAt I₂ y y))
        (extChartAt I₁ x x)) (tangentSpaceCastModel I₁ x (chartTangentBasis I₁ x i₁)))
      (tangentSpaceCastModel I₁ x (chartTangentBasis I₁ x i₂)) = _
  rw [tangentSpaceCastModel_chartTangentBasis, tangentSpaceCastModel_chartTangentBasis]

/-- Coordinate quadratic-form identity for `Hess_x f` (`Appendix B`). -/
theorem inner_hessX_eq_dotProduct {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (hgradX : gradX I₁ f x y = 0)
    (u : TangentSpace I₁ x) :
    ⟪u, hessX I₁ f x y u⟫_ℝ =
      dotProduct ((chartTangentBasis I₁ x).equivFun u)
        (chartHessXMatrix I₁ I₂ f x y *ᵥ (chartTangentBasis I₁ x).equivFun u) := by
  let b₁ := chartTangentBasis I₁ x
  rw [inner_eq_dotProduct_chartGramMatrix (I := I₁) x u (hessX I₁ f x y u),
    ← toMatrix_mulVec_equivFun b₁ b₁ (hessX I₁ f x y) u, Matrix.mulVec_mulVec,
    chartGramMatrix_mul_toMatrix_hessX I₁ I₂ hf hgradX]

end HessXMatrix

section GradYXMatrix

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]

/-- Matrix relation `ḡ₁ * toMatrix (grad²_{yx} f) = B` (`eq:gradrelationGB`). -/
theorem chartGramMatrix_mul_toMatrix_gradYX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    chartGramMatrix (I := I₁) x x *
        LinearMap.toMatrix (chartTangentBasis I₂ y) (chartTangentBasis I₁ x)
          (gradYX I₁ I₂ f x y).toLinearMap =
      chartCrossMatrix I₁ I₂ f x y := by
  let b₁ := chartTangentBasis I₁ x
  let b₂ := chartTangentBasis I₂ y
  ext i j
  rw [Matrix.mul_apply, chartCrossMatrix_apply]
  have hL : ∀ k, (LinearMap.toMatrix b₂ b₁ (gradYX I₁ I₂ f x y).toLinearMap) k j =
      b₁.equivFun (gradYX I₁ I₂ f x y (b₂ j)) k := fun k ↦
    LinearMap.toMatrix_apply b₂ b₁ _ k j
  have hinner : ∑ k, chartGramMatrix (I := I₁) x x i k *
        (LinearMap.toMatrix b₂ b₁ (gradYX I₁ I₂ f x y).toLinearMap) k j =
      ⟪b₁ i, gradYX I₁ I₂ f x y (b₂ j)⟫_ℝ := by
    have hsum : ∑ k, chartGramMatrix (I := I₁) x x i k *
          (LinearMap.toMatrix b₂ b₁ (gradYX I₁ I₂ f x y).toLinearMap) k j =
        ∑ k, ⟪b₁ i, b₁ k⟫_ℝ * b₁.equivFun (gradYX I₁ I₂ f x y (b₂ j)) k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hL k, chartGramMatrix_self_apply]
    rw [hsum]
    conv_rhs => rw [← b₁.sum_repr (gradYX I₁ I₂ f x y (b₂ j))]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, mul_comm]
    rfl
  rw [hinner, inner_gradYX_eq_sndFDeriv_chartFun I₁ I₂ hf,
    continuousLinearMapAt_chartTangentBasis, tangentSpaceCastModel_chartTangentBasis]
  exact (contDiffAt_chartFun I₁ I₂ hf).isSymmSndFDerivAt (by simp) _ _

end GradYXMatrix

section GradXYMatrix

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Matrix relation `ḡ₂ * toMatrix (grad²_{xy} f) = Bᵀ` (`eq:gradrelationGBt`). -/
theorem chartGramMatrix_mul_toMatrix_gradXY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    chartGramMatrix (I := I₂) y y *
        LinearMap.toMatrix (chartTangentBasis I₁ x) (chartTangentBasis I₂ y)
          (gradXY I₁ I₂ f x y).toLinearMap =
      (chartCrossMatrix I₁ I₂ f x y)ᵀ := by
  let b₁ := chartTangentBasis I₁ x
  let b₂ := chartTangentBasis I₂ y
  ext j i
  rw [Matrix.mul_apply, Matrix.transpose_apply, chartCrossMatrix_apply]
  have hL : ∀ k, (LinearMap.toMatrix b₁ b₂ (gradXY I₁ I₂ f x y).toLinearMap) k i =
      b₂.equivFun (gradXY I₁ I₂ f x y (b₁ i)) k := fun k ↦
    LinearMap.toMatrix_apply b₁ b₂ _ k i
  have hinner : ∑ k, chartGramMatrix (I := I₂) y y j k *
        (LinearMap.toMatrix b₁ b₂ (gradXY I₁ I₂ f x y).toLinearMap) k i =
      ⟪b₂ j, gradXY I₁ I₂ f x y (b₁ i)⟫_ℝ := by
    have hsum : ∑ k, chartGramMatrix (I := I₂) y y j k *
          (LinearMap.toMatrix b₁ b₂ (gradXY I₁ I₂ f x y).toLinearMap) k i =
        ∑ k, ⟪b₂ j, b₂ k⟫_ℝ * b₂.equivFun (gradXY I₁ I₂ f x y (b₁ i)) k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hL k, chartGramMatrix_self_apply]
    rw [hsum]
    conv_rhs => rw [← b₂.sum_repr (gradXY I₁ I₂ f x y (b₁ i))]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, mul_comm]
    rfl
  rw [hinner, real_inner_comm, inner_gradXY_eq_sndFDeriv_chartFun I₁ I₂ hf,
    continuousLinearMapAt_chartTangentBasis, tangentSpaceCastModel_chartTangentBasis]

end GradXYMatrix

/-! ### 4. Coordinate Equivalence of DSE and Metric Independence -/

section ChartSchurForm

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Coordinate Schur-complement quadratic-form identity (`eq:desHessCross_equiv`). -/
theorem inner_neg_gradYX_hessY_inv_gradXY_eq_dotProduct {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (hgradY : gradY I₂ f x y = 0)
    (hnegY : IsOperatorPosDef (-hessY I₂ f x y))
    (u : TangentSpace I₁ x) :
    ⟪u, -(gradYX I₁ I₂ f x y ((hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u)))⟫_ℝ =
      dotProduct ((chartTangentBasis I₁ x).equivFun u)
        ((chartCrossMatrix I₁ I₂ f x y * (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ *
          (chartCrossMatrix I₁ I₂ f x y)ᵀ) *ᵥ (chartTangentBasis I₁ x).equivFun u) := by
  let b₁ := chartTangentBasis I₁ x
  let b₂ := chartTangentBasis I₂ y
  let A := chartNegHessYMatrix I₁ I₂ f x y
  let B := chartCrossMatrix I₁ I₂ f x y
  let c := b₁.equivFun u
  have hinv_neg : (hessY I₂ f x y).inverse = -(-hessY I₂ f x y).inverse := by
    simpa using inverse_neg_of_isInvertible hnegY.isInvertible
  let w : TangentSpace I₂ y := (-hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u)
  let d := b₂.equivFun w
  have hw_eq : (-hessY I₂ f x y) w = gradXY I₁ I₂ f x y u :=
    hnegY.isInvertible.self_apply_inverse _
  have hlhs_eq :
      ⟪u, -(gradYX I₁ I₂ f x y ((hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u)))⟫_ℝ =
        dotProduct c (B *ᵥ d) := by
    rw [hinv_neg, neg_apply, map_neg, neg_neg]
    change ⟪u, gradYX I₁ I₂ f x y w⟫_ℝ = dotProduct c (B *ᵥ d)
    rw [inner_eq_dotProduct_chartGramMatrix (I := I₁) x u (gradYX I₁ I₂ f x y w),
      ← toMatrix_mulVec_equivFun b₂ b₁ (gradYX I₁ I₂ f x y) w,
      Matrix.mulVec_mulVec, chartGramMatrix_mul_toMatrix_gradYX I₁ I₂ hf]
  have hAd : A *ᵥ d = Bᵀ *ᵥ c := by
    have hmatA := chartGramMatrix_mul_toMatrix_negHessY I₁ I₂ hf hgradY
    have hmatBt := chartGramMatrix_mul_toMatrix_gradXY I₁ I₂ hf
    dsimp only [A, B]
    rw [← hmatA, ← hmatBt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      toMatrix_mulVec_equivFun b₂ b₂ (-hessY I₂ f x y) w,
      toMatrix_mulVec_equivFun b₁ b₂ (gradXY I₁ I₂ f x y) u, hw_eq]
  have hA_pos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (chartNegHessYMatrix_isHermitian I₁ I₂ hf)
      fun v hv ↦ ?_
    let z : TangentSpace I₂ y := b₂.equivFun.symm v
    have hz0 : z ≠ 0 := by
      intro hz
      apply hv
      rw [← b₂.equivFun.apply_symm_apply v]
      change b₂.equivFun z = 0
      rw [hz, map_zero]
    have hz_eq := inner_neg_hessY_eq_dotProduct I₁ I₂ hf hgradY z
    have hbv : b₂.equivFun z = v := b₂.equivFun.apply_symm_apply v
    change ⟪z, (-hessY I₂ f x y) z⟫_ℝ = _ at hz_eq
    rw [hbv] at hz_eq
    dsimp only [A]
    rw [star_trivial, ← hz_eq]
    exact hnegY z hz0
  have hAinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_pos.det_pos.ne')
  have hd_eq : d = (A⁻¹ * Bᵀ) *ᵥ c := by
    calc d = (1 : Matrix _ _ ℝ) *ᵥ d := (Matrix.one_mulVec d).symm
      _ = (A⁻¹ * A) *ᵥ d := by rw [hAinv]
      _ = A⁻¹ *ᵥ (A *ᵥ d) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A⁻¹ *ᵥ (Bᵀ *ᵥ c) := by rw [hAd]
      _ = (A⁻¹ * Bᵀ) *ᵥ c := Matrix.mulVec_mulVec _ _ _
  rw [hlhs_eq, hd_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc B A⁻¹ Bᵀ]

end ChartSchurForm

section ChartDSEEquivalence

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Equivalence between intrinsic DSE (`Definition 2.1`) and local-coordinate DSE
(`Appendix B`, Equations (5)–(7)) for any `C²` payoff function `f`. -/
theorem isDSE_iff_chartDSE {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    IsDSE I₁ I₂ f x y ↔ ChartDSE I₁ I₂ f x y := by
  let b₁ := chartTangentBasis I₁ x
  let b₂ := chartTangentBasis I₂ y
  constructor
  · intro hdse
    have hgX := (gradX_eq_zero_iff_chartGradXVec_eq_zero I₁ I₂ f x y).mp hdse.gradX_eq_zero
    have hgY := (gradY_eq_zero_iff_chartGradYVec_eq_zero I₁ I₂ f x y).mp hdse.gradY_eq_zero
    have hA_pos : (chartNegHessYMatrix I₁ I₂ f x y).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (chartNegHessYMatrix_isHermitian I₁ I₂ hf) fun c hc ↦ ?_
      let v : TangentSpace I₂ y := b₂.equivFun.symm c
      have hv0 : v ≠ 0 := by
        intro hv
        apply hc
        rw [← b₂.equivFun.apply_symm_apply c]
        change b₂.equivFun v = 0
        rw [hv, map_zero]
      have heq := inner_neg_hessY_eq_dotProduct I₁ I₂ hf hdse.gradY_eq_zero v
      have hbc : b₂.equivFun v = c := b₂.equivFun.apply_symm_apply c
      change ⟪v, (-hessY I₂ f x y) v⟫_ℝ = _ at heq
      rw [hbc] at heq
      rw [star_trivial, ← heq]
      exact hdse.neg_hessY_posDef v hv0
    have hS_herm : (chartHessXMatrix I₁ I₂ f x y +
        chartCrossMatrix I₁ I₂ f x y * (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ *
          (chartCrossMatrix I₁ I₂ f x y)ᵀ).IsHermitian := by
      refine (chartHessXMatrix_isHermitian I₁ I₂ hf).add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rw [show (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ᵀ =
          (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_pos.inv.isHermitian.eq]
      rw [Matrix.mul_assoc]
    have hS_pos : (chartHessXMatrix I₁ I₂ f x y +
        chartCrossMatrix I₁ I₂ f x y * (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ *
          (chartCrossMatrix I₁ I₂ f x y)ᵀ).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun c hc ↦ ?_
      let u : TangentSpace I₁ x := b₁.equivFun.symm c
      have hu0 : u ≠ 0 := by
        intro hu
        apply hc
        rw [← b₁.equivFun.apply_symm_apply c]
        change b₁.equivFun u = 0
        rw [hu, map_zero]
      have heq1 := inner_hessX_eq_dotProduct I₁ I₂ hf hdse.gradX_eq_zero u
      have heq2 := inner_neg_gradYX_hessY_inv_gradXY_eq_dotProduct I₁ I₂ hf hdse.gradY_eq_zero
        hdse.neg_hessY_posDef u
      have hbc : b₁.equivFun u = c := b₁.equivFun.apply_symm_apply c
      change ⟪u, hessX I₁ f x y u⟫_ℝ = _ at heq1
      change ⟪u, -(gradYX I₁ I₂ f x y ((hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u)))⟫_ℝ =
        _ at heq2
      rw [hbc] at heq1 heq2
      have hadd := hdse.schur_posDef u hu0
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        inner_sub_right] at hadd
      have hsub : ⟪u, hessX I₁ f x y u⟫_ℝ -
          ⟪u, gradYX I₁ I₂ f x y ((hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u))⟫_ℝ =
          dotProduct c ((chartHessXMatrix I₁ I₂ f x y +
            chartCrossMatrix I₁ I₂ f x y * (chartNegHessYMatrix I₁ I₂ f x y)⁻¹ *
              (chartCrossMatrix I₁ I₂ f x y)ᵀ) *ᵥ c) := by
        rw [Matrix.add_mulVec, dotProduct_add, ← heq1, ← heq2, inner_neg_right, ← sub_eq_add_neg]
      rw [star_trivial, ← hsub]
      exact hadd
    exact ⟨hgX, hgY, hA_pos, hS_pos⟩
  · intro hcd
    have hgX := (gradX_eq_zero_iff_chartGradXVec_eq_zero I₁ I₂ f x y).mpr hcd.gradX_eq_zero
    have hgY := (gradY_eq_zero_iff_chartGradYVec_eq_zero I₁ I₂ f x y).mpr hcd.gradY_eq_zero
    have hnegY : IsOperatorPosDef (-hessY I₂ f x y) := by
      intro v hv
      have hc0 : b₂.equivFun v ≠ 0 := by
        intro hc
        apply hv
        exact b₂.equivFun.injective (by rw [hc, map_zero])
      rw [inner_neg_hessY_eq_dotProduct I₁ I₂ hf hgY v]
      have hpos := hcd.negHessY_posDef.dotProduct_mulVec_pos hc0
      rw [star_trivial] at hpos
      exact hpos
    refine ⟨hgX, hgY, hnegY, fun u hu ↦ ?_⟩
    have hc0 : b₁.equivFun u ≠ 0 := by
      intro hc
      apply hu
      exact b₁.equivFun.injective (by rw [hc, map_zero])
    have heq1 := inner_hessX_eq_dotProduct I₁ I₂ hf hgX u
    have heq2 := inner_neg_gradYX_hessY_inv_gradXY_eq_dotProduct I₁ I₂ hf hgY hnegY u
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
    have hpos := hcd.schur_posDef.dotProduct_mulVec_pos hc0
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, ← heq1, ← heq2, inner_neg_right,
      ← sub_eq_add_neg] at hpos
    exact hpos

end ChartDSEEquivalence

end LocalCoordinateEquivalence

section MetricIndependence

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]

/-- Metric invariance of Differential Stackelberg Equilibrium (`Section 2.1`, Fact):
whether `(x, y)` is a DSE of a `C²` function `f` is independent of the choice of `C¹` Riemannian
metrics on `M₁` and `M₂`. -/
theorem isDSE_iff_of_riemannianBundle
    (rb₁ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x))
    (hrb₁ : let _ := rb₁; IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (rb₂ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y))
    (hrb₂ : let _ := rb₂; IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y))
    (rb₁' : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x))
    (hrb₁' : let _ := rb₁'; IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x))
    (rb₂' : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y))
    (hrb₂' : let _ := rb₂'; IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y))
    {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    (let _ := rb₁; let _ := hrb₁; let _ := rb₂; let _ := hrb₂; IsDSE I₁ I₂ f x y) ↔
      (let _ := rb₁'; let _ := hrb₁'; let _ := rb₂'; let _ := hrb₂'; IsDSE I₁ I₂ f x y) := by
  have h₁ :=
    let _ := rb₁; let _ := hrb₁; let _ := rb₂; let _ := hrb₂
    isDSE_iff_chartDSE I₁ I₂ hf
  have h₂ :=
    let _ := rb₁'; let _ := hrb₁'; let _ := rb₂'; let _ := hrb₂'
    isDSE_iff_chartDSE I₁ I₂ hf
  exact h₁.trans h₂.symm

end MetricIndependence

end Papers.arxiv_2405_13392
