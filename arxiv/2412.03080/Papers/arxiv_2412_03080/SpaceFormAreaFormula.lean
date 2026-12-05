module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2412_03080.Hyperplanes

import PaperLib.Geometry.SpaceForm.RadialArea.Conformal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Parametric Volume Element and Unified Space-Form Area Formula

Parametric Jacobian matrices $D\mathbf{r}$, $J_{n+1}$-Gram matrices $(D\mathbf{r})^T J_{n+1}
D\mathbf{r}$, and submanifold volume element $\mathrm{d}V_k = \sqrt{|\det((D\mathbf{r})^T J_{n+1}
D\mathbf{r})|}$ in $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, together with the unified
Hausdorff area and Bochner change-of-variables formulas on `ModelSpace G n` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2412_03080.jacobianMatrix`, `Papers.arxiv_2412_03080.jacobianCol`,
  `Papers.arxiv_2412_03080.jacobianCol_mem_tangentSpaceAt`,
  `Papers.arxiv_2412_03080.paramGramMatrix`, `Papers.arxiv_2412_03080.paramVolumeElem`,
  `Papers.arxiv_2412_03080.det_paramGramMatrix_nonneg`,
  `Papers.arxiv_2412_03080.det_paramGramMatrix_pos_iff_linearIndependent`:
  parametric Jacobian $D\mathbf{r}$, $J_{n+1}$-Gram matrix, volume element $\mathrm{d}V_k$, and
  positive semidefiniteness / linear-independence criterion on tangent spaces.
* `Papers.arxiv_2412_03080.spatialCoordsCLM`:
  continuous linear projection onto the first $n$ spatial coordinates of `Ambient n`.
* `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_image_modelSpace_eq`,
  `Papers.arxiv_2412_03080.lintegral_image_modelSpace_eq`,
  `Papers.arxiv_2412_03080.integrableOn_image_modelSpace_iff`,
  `Papers.arxiv_2412_03080.setIntegral_image_modelSpace_eq`,
  `Papers.arxiv_2412_03080.setIntegral_image_modelSpace_eq_of_null`,
  `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith`:
  unified area and Bochner change-of-variables formulas for `μHE[k]` across all three geometries,
  including almost-everywhere regular parametrizations with null singular sets.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection 2.2
  (lines 208–256).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Parametric Jacobian, $J_{n+1}$-Gram Matrix, and Tangent Positivity -/

/-- The $(n + 1) \times k$ Jacobian matrix $D\mathbf{r}(u) = (\mathbf{r}_{s_0}, \dots,
\mathbf{r}_{s_{k-1}})$ of an ambient map `r : (Fin k → ℝ) → Ambient n` at `u : Fin k → ℝ`
(Subsection 2.2, lines 252–255). -/
def jacobianMatrix {n k : ℕ} (r : (Fin k → ℝ) → Ambient n) (u : Fin k → ℝ) :
    Matrix (Fin (n + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (r ∘ WithLp.ofLp) (WithLp.toLp 2 u) (EuclideanSpace.single j 1) i

theorem jacobianMatrix_def {n k : ℕ} (r : (Fin k → ℝ) → Ambient n) (u : Fin k → ℝ) :
    jacobianMatrix r u = Matrix.of fun i j ↦
      fderiv ℝ (r ∘ WithLp.ofLp) (WithLp.toLp 2 u) (EuclideanSpace.single j 1) i := by rfl

@[simp, grind =] theorem jacobianMatrix_apply {n k : ℕ} (r : (Fin k → ℝ) → Ambient n)
    (u : Fin k → ℝ) (i : Fin (n + 1)) (j : Fin k) :
    jacobianMatrix r u i j =
      fderiv ℝ (r ∘ WithLp.ofLp) (WithLp.toLp 2 u) (EuclideanSpace.single j 1) i := by rfl

/-- Column `j` of an $(n + 1) \times k$ Jacobian matrix `Dr` viewed as a vector in `Ambient n`. -/
def jacobianCol {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) (j : Fin k) : Ambient n :=
  WithLp.toLp 2 (fun i ↦ Dr i j)

theorem jacobianCol_def {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) (j : Fin k) :
    jacobianCol Dr j = WithLp.toLp 2 (fun i ↦ Dr i j) := by rfl

@[simp, grind =] theorem jacobianCol_apply {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ)
    (j : Fin k) (i : Fin (n + 1)) : jacobianCol Dr j i = Dr i j := by rfl

@[simp, grind =] theorem jacobianCol_jacobianMatrix {n k : ℕ} (r : (Fin k → ℝ) → Ambient n)
    (u : Fin k → ℝ) (j : Fin k) :
    jacobianCol (jacobianMatrix r u) j =
      fderiv ℝ (r ∘ WithLp.ofLp) (WithLp.toLp 2 u) (EuclideanSpace.single j 1) := by ext i; rfl

private lemma fderiv_comp_ofLp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (r : (Fin k → ℝ) → E) (u : Fin k → ℝ) :
    fderiv ℝ (r ∘ WithLp.ofLp) (WithLp.toLp 2 u) = (fderiv ℝ r u).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).toContinuousLinearMap := by
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  change fderiv ℝ (r ∘ e) (e.symm u) = (fderiv ℝ r u).comp e.toContinuousLinearMap
  rw [e.comp_right_fderiv, e.apply_symm_apply]

private lemma differentiableAt_comp_ofLp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {r : (Fin k → ℝ) → E} {u : Fin k → ℝ} :
    DifferentiableAt ℝ (r ∘ WithLp.ofLp) (WithLp.toLp 2 u) ↔ DifferentiableAt ℝ r u := by
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  change DifferentiableAt ℝ (r ∘ e) (e.symm u) ↔ DifferentiableAt ℝ r u
  rw [e.comp_right_differentiableAt_iff, e.apply_symm_apply]

/-- Equivalence of `jacobianCol (jacobianMatrix r u) j` with `fderiv ℝ r u (Pi.single j 1)`. -/
theorem jacobianCol_jacobianMatrix_eq_fderiv_single {n k : ℕ} (r : (Fin k → ℝ) → Ambient n)
    (u : Fin k → ℝ) (j : Fin k) :
    jacobianCol (jacobianMatrix r u) j = fderiv ℝ r u (Pi.single j 1) := by
  rw [jacobianCol_jacobianMatrix, fderiv_comp_ofLp_eq]; rfl

/-- Directional coordinate derivative along `Pi.single j 1` equals `(jacobianMatrix r u) i j`. -/
theorem hasDerivAt_coord_jacobianMatrix {n k : ℕ} {r : (Fin k → ℝ) → Ambient n}
    {u : Fin k → ℝ} (hd : DifferentiableAt ℝ r u) (i : Fin (n + 1)) (j : Fin k) :
    HasDerivAt (fun t : ℝ ↦ r (u + t • Pi.single j 1) i) (jacobianMatrix r u i j) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add u
  have hvec : HasDerivAt (fun t : ℝ ↦ r (u + t • Pi.single j 1))
      (fderiv ℝ r u (Pi.single j 1)) 0 :=
    (by simpa using hd.hasFDerivAt : HasFDerivAt r _ _).comp_hasDerivAt 0 hline
  have hcol : jacobianMatrix r u i j = fderiv ℝ r u (Pi.single j 1) i := by
    rw [← jacobianCol_apply (jacobianMatrix r u) j i, jacobianCol_jacobianMatrix_eq_fderiv_single]
  rw [hcol]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i : Ambient n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hvec

/-- For any map `r : (Fin k → ℝ) → ModelSpace G n` whose ambient position map is differentiable at
`u`, every column of `jacobianMatrix (fun v ↦ (r v).val) u` lies in `tangentSpaceAt (r u)`. -/
theorem jacobianCol_mem_tangentSpaceAt {G : GeometryKind} {n k : ℕ}
    {r : (Fin k → ℝ) → ModelSpace G n} {u : Fin k → ℝ}
    (hd : DifferentiableAt ℝ (fun v ↦ (r v).val) u) (j : Fin k) :
    jacobianCol (jacobianMatrix (fun v ↦ (r v).val) u) j ∈ tangentSpaceAt (r u) := by
  have hcoord := fun i : Fin (n + 1) ↦ hasDerivAt_coord_jacobianMatrix hd i j
  have hsq_coord : ∀ i : Fin (n + 1),
      HasDerivAt (fun t : ℝ ↦ (r (u + t • Pi.single j 1)).val i ^ 2)
        (2 * (r u).val i * jacobianMatrix (fun v ↦ (r v).val) u i j) 0 := fun i ↦ by
    convert (hcoord i).pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_smul, add_zero]
  cases G
  · rw [mem_tangentSpaceAt_euclidean, jacobianCol_apply]
    exact (hcoord (Fin.last n)).unique
      (by simpa [(r _).last_val_euclidean] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
  · rw [mem_tangentSpaceAt_spherical, ambientBilin_spherical, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, jacobianCol_apply]
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin (n + 1), (r (u + t • Pi.single j 1)).val i ^ 2)
        (∑ i : Fin (n + 1), 2 * (r u).val i * jacobianMatrix (fun v ↦ (r v).val) u i j) 0 := by
      convert HasDerivAt.sum (u := Finset.univ) (fun (i : Fin (n + 1)) _ ↦ hsq_coord i) using 1
      ext t; simp only [Finset.sum_apply]
    have hconst : HasDerivAt (fun t : ℝ ↦
        ∑ i : Fin (n + 1), (r (u + t • Pi.single j 1)).val i ^ 2) 0 0 := by
      have heq : (fun t : ℝ ↦ ∑ i : Fin (n + 1), (r (u + t • Pi.single j 1)).val i ^ 2) =
          fun _ ↦ 1 := by
        ext t
        have hb := (r (u + t • Pi.single j 1)).ambientBilin_val_self_spherical
        rw [ambientBilin_spherical, PiLp.inner_apply] at hb
        simpa [pow_two] using hb
      rw [heq]; exact hasDerivAt_const 0 1
    have hzero := hsum.unique hconst
    have h2 : ∑ i : Fin (n + 1), 2 * (r u).val i * jacobianMatrix (fun v ↦ (r v).val) u i j =
        2 * ∑ i : Fin (n + 1), (r u).val i * jacobianMatrix (fun v ↦ (r v).val) u i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  · rw [mem_tangentSpaceAt_hyperbolic, ambientBilin_apply, deltaSign_hyperbolic]
    simp only [jacobianCol_apply]
    have hsum : HasDerivAt (fun t : ℝ ↦
        (∑ i : Fin n, (r (u + t • Pi.single j 1)).val i.castSucc ^ 2) -
          (r (u + t • Pi.single j 1)).val (Fin.last n) ^ 2)
        ((∑ i : Fin n, 2 * (r u).val i.castSucc *
            jacobianMatrix (fun v ↦ (r v).val) u i.castSucc j) -
          2 * (r u).val (Fin.last n) * jacobianMatrix (fun v ↦ (r v).val) u (Fin.last n) j) 0 := by
      refine HasDerivAt.sub ?_ (hsq_coord (Fin.last n))
      convert HasDerivAt.sum (u := Finset.univ)
        (fun (i : Fin n) _ ↦ hsq_coord i.castSucc) using 1
      ext t; simp only [Finset.sum_apply]
    have hconst : HasDerivAt (fun t : ℝ ↦
        (∑ i : Fin n, (r (u + t • Pi.single j 1)).val i.castSucc ^ 2) -
          (r (u + t • Pi.single j 1)).val (Fin.last n) ^ 2) 0 0 := by
      have heq : (fun t : ℝ ↦ (∑ i : Fin n, (r (u + t • Pi.single j 1)).val i.castSucc ^ 2) -
          (r (u + t • Pi.single j 1)).val (Fin.last n) ^ 2) = fun _ ↦ -1 := by
        ext t
        have hb := (r (u + t • Pi.single j 1)).ambientBilin_val_self_hyperbolic
        rw [ambientBilin_apply, deltaSign_hyperbolic] at hb
        simpa [pow_two, sub_eq_add_neg] using hb
      rw [heq]; exact hasDerivAt_const 0 (-1)
    have hzero := hsum.unique hconst
    have hrew : (∑ i : Fin n, 2 * (r u).val i.castSucc *
        jacobianMatrix (fun v ↦ (r v).val) u i.castSucc j) =
        2 * ∑ i : Fin n, jacobianMatrix (fun v ↦ (r v).val) u i.castSucc j *
          (r u).val i.castSucc := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlast : (r u).val (Fin.last n) * jacobianMatrix (fun v ↦ (r v).val) u (Fin.last n) j =
        jacobianMatrix (fun v ↦ (r v).val) u (Fin.last n) j * (r u).val (Fin.last n) :=
      mul_comm _ _
    linarith

/-- The $k \times k$ induced metric Gram matrix $(D\mathbf{r})^T J_{n+1} D\mathbf{r}$ of a
Jacobian matrix `Dr` (Subsection 2.2, line 250). -/
def paramGramMatrix (G : GeometryKind) {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := Drᵀ * gramMatrix G n * Dr

theorem paramGramMatrix_def (G : GeometryKind) {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    paramGramMatrix G Dr = Drᵀ * gramMatrix G n * Dr := by rfl

/-- Entrywise characterization: `(paramGramMatrix G Dr) i j = ⟨col_i(Dr), col_j(Dr)⟩`. -/
theorem paramGramMatrix_apply (G : GeometryKind) {n k : ℕ}
    (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) (i j : Fin k) :
    paramGramMatrix G Dr i j = ambientBilin G n (jacobianCol Dr i) (jacobianCol Dr j) := by
  rw [paramGramMatrix_def, ambientBilin_comm, ambientBilin_eq_dotProduct_mulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, jacobianCol_def,
    WithLp.ofLp_toLp]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem transpose_paramGramMatrix (G : GeometryKind) {n k : ℕ}
    (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    (paramGramMatrix G Dr)ᵀ = paramGramMatrix G Dr := by
  ext i j
  rw [Matrix.transpose_apply, paramGramMatrix_apply, paramGramMatrix_apply, ambientBilin_comm]

/-- Left multiplication by a $J_{n+1}$-orthonormal frame preserves `paramGramMatrix`. -/
theorem paramGramMatrix_mul_of_isJOrthonormal {G : GeometryKind} {n k : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F)
    (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    paramGramMatrix G (F * Dr) = paramGramMatrix G Dr := by
  rw [paramGramMatrix_def, paramGramMatrix_def, Matrix.transpose_mul]
  calc Drᵀ * Fᵀ * gramMatrix G n * (F * Dr)
      = Drᵀ * (Fᵀ * gramMatrix G n * F) * Dr := by simp only [Matrix.mul_assoc]
    _ = Drᵀ * gramMatrix G n * Dr := by rw [(isJOrthonormal_def G F).mp hF]

/-- Parametric $k$-dimensional volume element $\sqrt{|\det((D\mathbf{r})^T J_{n+1} D\mathbf{r})|}$
(Subsection 2.2, line 250). -/
def paramVolumeElem (G : GeometryKind) {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) : ℝ :=
  Real.sqrt |(paramGramMatrix G Dr).det|

theorem paramVolumeElem_def (G : GeometryKind) {n k : ℕ} (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    paramVolumeElem G Dr = Real.sqrt |(paramGramMatrix G Dr).det| := by rfl

theorem paramVolumeElem_nonneg (G : GeometryKind) {n k : ℕ}
    (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) : 0 ≤ paramVolumeElem G Dr := Real.sqrt_nonneg _

/-- Left multiplication by a $J_{n+1}$-orthonormal frame preserves `paramVolumeElem`. -/
theorem paramVolumeElem_mul_of_isJOrthonormal {G : GeometryKind} {n k : ℕ}
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : IsJOrthonormal G F)
    (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    paramVolumeElem G (F * Dr) = paramVolumeElem G Dr := by
  rw [paramVolumeElem_def, paramVolumeElem_def, paramGramMatrix_mul_of_isJOrthonormal hF]

private lemma dotProduct_paramGramMatrix_mulVec (G : GeometryKind) {n k : ℕ}
    (Dr : Matrix (Fin (n + 1)) (Fin k) ℝ) (x : Fin k → ℝ) :
    dotProduct x (paramGramMatrix G Dr *ᵥ x) =
      ambientBilin G n (∑ i : Fin k, x i • jacobianCol Dr i)
        (∑ j : Fin k, x j • jacobianCol Dr j) := by
  simp only [dotProduct, Matrix.mulVec, paramGramMatrix_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [ambientBilin_comm]; ring

/-- When every column of `Dr` lies in `tangentSpaceAt c`, `paramGramMatrix G Dr` is positive
semidefinite. -/
theorem posSemidef_paramGramMatrix {G : GeometryKind} {n k : ℕ} {c : ModelSpace G n}
    {Dr : Matrix (Fin (n + 1)) (Fin k) ℝ} (hc : ∀ j : Fin k, jacobianCol Dr j ∈ tangentSpaceAt c) :
    (paramGramMatrix G Dr).PosSemidef := by
  have hH : (paramGramMatrix G Dr).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_paramGramMatrix]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [star_trivial, dotProduct_paramGramMatrix_mulVec]
  exact ambientBilin_tangent_nonneg c (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hc i))

/-- When every column of `Dr` lies in `tangentSpaceAt c`, `0 ≤ (paramGramMatrix G Dr).det`. -/
theorem det_paramGramMatrix_nonneg {G : GeometryKind} {n k : ℕ} {c : ModelSpace G n}
    {Dr : Matrix (Fin (n + 1)) (Fin k) ℝ} (hc : ∀ j : Fin k, jacobianCol Dr j ∈ tangentSpaceAt c) :
    0 ≤ (paramGramMatrix G Dr).det :=
  (posSemidef_paramGramMatrix hc).det_nonneg

/-- When every column of `Dr` lies in `tangentSpaceAt c`, `paramVolumeElem G Dr` equals
`√((paramGramMatrix G Dr).det)`. -/
theorem paramVolumeElem_eq_sqrt_det {G : GeometryKind} {n k : ℕ} {c : ModelSpace G n}
    {Dr : Matrix (Fin (n + 1)) (Fin k) ℝ} (hc : ∀ j : Fin k, jacobianCol Dr j ∈ tangentSpaceAt c) :
    paramVolumeElem G Dr = Real.sqrt (paramGramMatrix G Dr).det := by
  rw [paramVolumeElem_def, abs_of_nonneg (det_paramGramMatrix_nonneg hc)]

/-- When every column of `Dr` lies in `tangentSpaceAt c`, `0 < (paramGramMatrix G Dr).det` if and
only if the columns of `Dr` are linearly independent over $\mathbb{R}$. -/
theorem det_paramGramMatrix_pos_iff_linearIndependent {G : GeometryKind} {n k : ℕ}
    {c : ModelSpace G n} {Dr : Matrix (Fin (n + 1)) (Fin k) ℝ}
    (hc : ∀ j : Fin k, jacobianCol Dr j ∈ tangentSpaceAt c) :
    0 < (paramGramMatrix G Dr).det ↔
      LinearIndependent ℝ (fun j : Fin k ↦ WithLp.toLp 2 (fun i ↦ Dr i j)) := by
  change 0 < (paramGramMatrix G Dr).det ↔ LinearIndependent ℝ (jacobianCol Dr)
  have hpsd := posSemidef_paramGramMatrix hc
  constructor
  · intro hpos
    have hpd : (paramGramMatrix G Dr).PosDef := hpsd.posDef_iff_det_ne_zero.mpr hpos.ne'
    rw [Fintype.linearIndependent_iff]; intro x hx; by_contra hx_ne
    have hdot := hpd.dotProduct_mulVec_pos (fun h0 ↦ hx_ne (congrFun h0))
    rw [star_trivial, dotProduct_paramGramMatrix_mulVec, hx, map_zero] at hdot
    exact lt_irrefl 0 hdot
  · intro hli
    have hH : (paramGramMatrix G Dr).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        transpose_paramGramMatrix]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_).det_pos
    rw [star_trivial, dotProduct_paramGramMatrix_mulVec]
    exact ambientBilin_tangent_pos_of_ne_zero c
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hc i))
      fun hsum ↦ hx (funext (Fintype.linearIndependent_iff.mp hli x hsum))

private lemma measurable_paramVolumeElem_jacobianMatrix (G : GeometryKind) {n k : ℕ}
    (f : (Fin k → ℝ) → Ambient n) :
    Measurable fun u : Fin k → ℝ ↦ paramVolumeElem G (jacobianMatrix f u) := by
  have hentry : ∀ (i : Fin (n + 1)) (j : Fin k),
      Measurable fun u : Fin k → ℝ ↦ jacobianMatrix f u i j := fun i j ↦ by
    have heq : (fun u : Fin k → ℝ ↦ jacobianMatrix f u i j) =
        (fun A : (Fin k → ℝ) →L[ℝ] Ambient n ↦ A (Pi.single j 1) i) ∘ fderiv ℝ f := by
      ext u; simp only [Function.comp_apply]
      rw [← jacobianCol_apply (jacobianMatrix f u) j i, jacobianCol_jacobianMatrix_eq_fderiv_single]
    rw [heq]
    exact ((PiLp.continuous_apply 2 _ i).comp
      (ContinuousLinearMap.apply ℝ (Ambient n) (Pi.single j 1)).continuous).measurable.comp
      (measurable_fderiv ℝ f)
  have hg : ∀ i j : Fin k,
      Measurable fun u : Fin k → ℝ ↦ paramGramMatrix G (jacobianMatrix f u) i j := fun i j ↦ by
    simp only [paramGramMatrix_apply, ambientBilin_apply, jacobianCol_apply]
    exact (Finset.measurable_sum _ fun a _ ↦ (hentry a.castSucc i).mul (hentry a.castSucc j)).add
      (measurable_const.mul ((hentry (Fin.last n) i).mul (hentry (Fin.last n) j)))
  have hdet : Measurable fun u : Fin k → ℝ ↦ (paramGramMatrix G (jacobianMatrix f u)).det := by
    simp only [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ ↦
      measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hg (σ i) i)
  simpa only [paramVolumeElem_def, Function.comp_def] using
    (Real.continuous_sqrt.comp continuous_abs).measurable.comp hdet

/-! ### 2. Unified Space-Form Area & Bochner Change-of-Variables Formula -/

private lemma normDet_fderiv_eq_paramVolumeElem_of_ne_hyperbolic {G : GeometryKind}
    (hG : G ≠ .hyperbolic) {n k : ℕ} (f : (Fin k → ℝ) → Ambient n) (u : Fin k → ℝ) :
    (fderiv ℝ (f ∘ WithLp.ofLp) (WithLp.toLp 2 u)).normDet =
      paramVolumeElem G (jacobianMatrix f u) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have hb : ∀ j : Fin k, b j = EuclideanSpace.single j 1 := fun j ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hsq := (fderiv ℝ (f ∘ WithLp.ofLp) (WithLp.toLp 2 u)).toLinearMap.normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
  have hgram : Matrix.gram ℝ (fun j ↦ fderiv ℝ (f ∘ WithLp.ofLp) (WithLp.toLp 2 u) (b j)) =
      paramGramMatrix G (jacobianMatrix f u) := by
    ext i j
    rw [Matrix.gram_apply, hb i, hb j, paramGramMatrix_apply, jacobianCol_jacobianMatrix,
      jacobianCol_jacobianMatrix, ambientBilin_eq_inner_of_ne_hyperbolic hG]
  rw [hgram] at hsq
  rw [paramVolumeElem_def, abs_of_nonneg (hsq ▸ sq_nonneg _), ← hsq,
    Real.sqrt_sq (LinearMap.normDet_nonneg _)]

private def poincareAmb {n : ℕ} (v : Ambient n) : EuclideanSpace ℝ (Fin n) :=
  (1 + v (Fin.last n))⁻¹ • spatialCoords v

private def poincareModelInv {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ModelSpace .hyperbolic n :=
  if hw : ‖w‖ < 1 then
    (hyperbolicSpaceEquiv n).symm
      ⟨PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm
        (Metric.PoincareBall.ofBall ⟨w, mem_ball_zero_iff.mpr hw⟩)⟩
  else ModelSpace.basePoint .hyperbolic n

private lemma poincareAmb_mem_ball {n : ℕ} (p : ModelSpace .hyperbolic n) :
    ‖poincareAmb p.val‖ < 1 := by
  have hp : poincareAmb p.val =
      (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare (hyperbolicSpaceEquiv n p).val).1 := by
    rw [poincareAmb, PaperLib.Geometry.Hyperbolic.val_hyperboloidToPoincare]
    have h := coe_toHyperboloid_hyperbolicSpaceEquiv_apply p
    rw [SpaceForm.HyperbolicSpace.toHyperboloid_def, Prod.ext_iff] at h
    rw [h.1, h.2]
  rw [hp]
  exact (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare
    (hyperbolicSpaceEquiv n p).val).norm_lt_one

private lemma poincareModelInv_poincareAmb {n : ℕ} (p : ModelSpace .hyperbolic n) :
    poincareModelInv (poincareAmb p.val) = p := by
  have hw := poincareAmb_mem_ball p
  simp only [poincareModelInv, hw, ↓reduceDIte]
  apply (hyperbolicSpaceEquiv n).injective; rw [(hyperbolicSpaceEquiv n).apply_symm_apply]
  apply SpaceForm.HyperbolicSpace.ext
  have h1 : Metric.PoincareBall.ofBall ⟨poincareAmb p.val, mem_ball_zero_iff.mpr hw⟩ =
      PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare (hyperbolicSpaceEquiv n p).val := by
    apply Metric.PoincareBall.toBall.injective; apply Subtype.ext
    rw [Metric.PoincareBall.toBall_ofBall, Metric.PoincareBall.val_toBall,
      PaperLib.Geometry.Hyperbolic.val_hyperboloidToPoincare]
    have h := coe_toHyperboloid_hyperbolicSpaceEquiv_apply p
    rw [SpaceForm.HyperbolicSpace.toHyperboloid_def, Prod.ext_iff] at h
    simp only [poincareAmb, h.1, h.2]
  rw [h1, PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm_apply_apply]

private lemma poincareAmb_poincareModelInv {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ < 1) :
    poincareAmb (poincareModelInv w).val = w := by
  simp only [poincareModelInv, hw, ↓reduceDIte]
  have h := coe_toHyperboloid_hyperbolicSpaceEquiv_apply ((hyperbolicSpaceEquiv n).symm
    ⟨PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm
      (Metric.PoincareBall.ofBall ⟨w, mem_ball_zero_iff.mpr hw⟩)⟩)
  rw [(hyperbolicSpaceEquiv n).apply_symm_apply, SpaceForm.HyperbolicSpace.toHyperboloid_def,
    PaperLib.Geometry.Hyperbolic.val_hyperboloidToPoincare_symm,
    Metric.PoincareBall.toBall_ofBall, Prod.ext_iff] at h
  dsimp only at h
  rw [poincareAmb, ← h.1, ← h.2, smul_smul]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [show (1 + (1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2))⁻¹ * (2 / (1 - ‖w‖ ^ 2)) = 1 by
    field_simp [h1w.ne']; ring, one_smul]

private lemma dist_poincareModelInv {n : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    dist (poincareModelInv w₁) (poincareModelInv w₂) =
      2 * Real.arsinh (dist w₁ w₂ / Real.sqrt ((1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2))) := by
  simp only [poincareModelInv, h₁, h₂, ↓reduceDIte]
  rw [(hyperbolicSpaceEquiv n).symm.isometry.dist_eq,
    SpaceForm.HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one,
    div_one]
  set u₁ := Metric.PoincareBall.ofBall ⟨w₁, mem_ball_zero_iff.mpr h₁⟩
  set u₂ := Metric.PoincareBall.ofBall ⟨w₂, mem_ball_zero_iff.mpr h₂⟩
  have hd : dist (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm u₁)
      (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm u₂) = 2 * dist u₁ u₂ := by
    simpa only [Equiv.apply_symm_apply] using
      PaperLib.Geometry.Hyperbolic.dist_hyperboloidToPoincare
        (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm u₁)
        (PaperLib.Geometry.Hyperbolic.hyperboloidToPoincare.symm u₂)
  rw [hd, Metric.PoincareBall.dist_eq]; rfl

private lemma arsinh_le_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) : Real.arsinh z ≤ z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hpos
      Real.continuous_sinh.continuousOn fun v _ ↦ Real.hasDerivAt_sinh v
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hξ
    simpa only [Real.arsinh_sinh] using
      Real.arsinh_le_arsinh.mpr (by nlinarith [Real.one_le_cosh ξ] : z ≤ Real.sinh z)

private lemma lipschitzOnWith_poincareModelInv_closedBall {n : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) :
    LipschitzOnWith ⟨2 / (1 - R ^ 2), div_nonneg zero_le_two (by nlinarith)⟩
      (poincareModelInv (n := n)) (Metric.closedBall 0 R) := by
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  have hx2 : 1 - R ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy2 : 1 - R ^ 2 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hden : 1 - R ^ 2 ≤ Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
    rw [← Real.sqrt_sq h1R.le, sq]
    exact Real.sqrt_le_sqrt (mul_le_mul hx2 hy2 h1R.le (h1R.le.trans hx2))
  rw [dist_poincareModelInv (hxR.trans_lt hR1) (hyR.trans_lt hR1)]
  change 2 * Real.arsinh (dist x y / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) ≤
    (2 / (1 - R ^ 2)) * dist x y
  have hle1 := arsinh_le_self_of_nonneg (div_nonneg (dist_nonneg (x := x) (y := y))
    (Real.sqrt_nonneg ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))))
  have hle2 := div_le_div_of_nonneg_left (dist_nonneg (x := x) (y := y)) h1R hden
  calc 2 * Real.arsinh (dist x y / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)))
      ≤ 2 * (dist x y / (1 - R ^ 2)) := by linarith
    _ = (2 / (1 - R ^ 2)) * dist x y := by ring

private lemma euclideanHausdorffMeasure_poincareModelInv_compact {n : ℕ} (k : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (hS_ball : S ⊆ Metric.ball 0 1) :
    μHE[k] (poincareModelInv '' S) =
      ∫⁻ w in S, ENNReal.ofReal ((2 / (1 - ‖w‖ ^ 2)) ^ k) ∂μHE[k] := by
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have hinj : InjOn (poincareModelInv (n := n)) S := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have h1 := congrArg (fun p ↦ poincareAmb p.val) h
    rwa [poincareAmb_poincareModelInv (mem_ball_zero_iff.mp (hS_ball hw₁)),
      poincareAmb_poincareModelInv (mem_ball_zero_iff.mp (hS_ball hw₂))] at h1
  have hcont : ContinuousOn (poincareModelInv (n := n)) S := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact continuousOn_empty _
    · obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hmax⟩ := (hS.image continuous_norm).exists_isMaxOn
        (hne.image _) continuousOn_id
      exact (lipschitzOnWith_poincareModelInv_closedBall (norm_nonneg w₀)
        (mem_ball_zero_iff.mp (hS_ball hw₀))).continuousOn.mono
        fun w hw ↦ mem_closedBall_zero_iff.mpr (hmax (mem_image_of_mem _ hw))
  have hlam_cont : ContinuousOn (fun w : EuclideanSpace ℝ (Fin n) ↦ 2 / (1 - ‖w‖ ^ 2)) S :=
    continuousOn_const.div (continuous_const.sub (continuous_norm.pow 2)).continuousOn
      fun w hw ↦ (h1m w hw).ne'
  have htend_arsinh : Tendsto (fun z : ℝ ↦ Real.arsinh z / z) (𝓝[>] 0) (𝓝 1) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arsinh 0)).mono_left
      (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (_ : 0 < z)
    simp [slope, Real.arsinh_zero, div_eq_inv_mul]
  refine SpaceForm.euclideanHausdorffMeasure_conformal_eq_lintegral k hS hinj hcont hlam_cont
    (fun w hw ↦ div_pos zero_lt_two (h1m w hw)) fun ε hε p hp ↦ ?_
  have h1p : 0 < 1 - ‖p‖ ^ 2 := h1m p hp
  let lp := 2 / (1 - ‖p‖ ^ 2)
  have hden_p : 0 < lp + ε / 2 := add_pos (div_pos zero_lt_two h1p) (half_pos hε)
  let η := ε / (2 * (lp + ε / 2))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₂, hδ₂, ha_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend_arsinh) η hη_pos
  let d : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ Real.sqrt ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2))
  have hd_pp : d (p, p) = 1 - ‖p‖ ^ 2 := by dsimp only [d]; rw [← sq, Real.sqrt_sq h1p.le]
  have hd_c : ContinuousAt d (p, p) :=
    (((continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)).mul
      (continuous_const.sub ((continuous_norm.comp continuous_snd).pow 2))).sqrt).continuousAt
  have h2d_c : ContinuousAt (fun q ↦ 2 / d q) (p, p) :=
    continuousAt_const.div hd_c (by rw [hd_pp]; exact h1p.ne')
  have hzd_c : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      dist q.1 q.2 / d q) (p, p) :=
    (continuous_fst.dist continuous_snd).continuousAt.div hd_c (by rw [hd_pp]; exact h1p.ne')
  obtain ⟨δ₁, hδ₁, hG_spec⟩ := Metric.continuousAt_iff.mp h2d_c (ε / 2) (half_pos hε)
  obtain ⟨δ₃, hδ₃, hz_spec⟩ := Metric.continuousAt_iff.mp hzd_c δ₂ hδ₂
  refine ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun x hx y hy ↦ ?_⟩
  have hdist_prod : dist (x, y) (p, p) = max (dist x p) (dist y p) := rfl
  have hG_bd := hG_spec (by
    rw [hdist_prod]
    exact max_lt ((mem_ball.mp hx.2).trans_le (min_le_left _ _))
      ((mem_ball.mp hy.2).trans_le (min_le_left _ _)))
  rw [show 2 / d (p, p) = lp by rw [hd_pp], Real.dist_eq, abs_lt] at hG_bd
  rw [dist_poincareModelInv (mem_ball_zero_iff.mp (hS_ball hx.1))
    (mem_ball_zero_iff.mp (hS_ball hy.1))]
  by_cases hxy : x = y
  · subst hxy; simp only [dist_self, zero_div, Real.arsinh_zero, mul_zero, le_refl, and_self]
  · let z := dist x y / d (x, y)
    have hz_pos : 0 < z :=
      div_pos (dist_pos.mpr hxy) (Real.sqrt_pos.mpr (mul_pos (h1m x hx.1) (h1m y hy.1)))
    have hz_lt : z < δ₂ := by
      have h := hz_spec (by
        rw [hdist_prod]
        exact max_lt ((mem_ball.mp hx.2).trans_le (min_le_right _ _))
          ((mem_ball.mp hy.2).trans_le (min_le_right _ _)))
      simp only [dist_self, zero_div, Real.dist_eq, sub_zero] at h; rwa [abs_of_pos hz_pos] at h
    have ha_bd := ha_spec hz_pos (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
      using hz_lt)
    rw [Real.dist_eq, abs_lt] at ha_bd
    have ha_ge : (1 - η) * z ≤ Real.arsinh z := by
      linarith [(lt_div_iff₀ hz_pos).mp (by linarith [ha_bd.1] : 1 - η < Real.arsinh z / z)]
    have hGz : 2 * z = (2 / d (x, y)) * dist x y := by dsimp only [z]; ring
    have hη_mul : η * (2 / d (x, y)) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [hG_bd.2] : 2 / d (x, y) ≤ lp + ε / 2)
        hη_pos.le).trans_eq
        (by dsimp only [η]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hden_p.ne'])
    exact ⟨calc (lp - ε) * dist x y ≤ ((1 - η) * (2 / d (x, y))) * dist x y :=
          mul_le_mul_of_nonneg_right (by linarith [hG_bd.1, hη_mul]) dist_nonneg
      _ = 2 * ((1 - η) * z) := by rw [← mul_assoc, mul_assoc (1 - η), ← hGz]; ring
      _ ≤ 2 * Real.arsinh z := by linarith,
      calc 2 * Real.arsinh z ≤ 2 * z := by linarith [arsinh_le_self_of_nonneg hz_pos.le]
      _ = (2 / d (x, y)) * dist x y := hGz
      _ ≤ (lp + ε) * dist x y := mul_le_mul_of_nonneg_right (by linarith [hG_bd.2]) dist_nonneg⟩

/-- Continuous linear projection onto the first `n` spatial coordinates of `Ambient n`. -/
def spatialCoordsCLM (n : ℕ) : Ambient n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := spatialCoords,
      map_add' := fun x y ↦ by ext i; simp only [spatialCoords_apply, PiLp.add_apply]
      map_smul' := fun c x ↦ by
        ext i; simp only [spatialCoords_apply, PiLp.smul_apply, RingHom.id_apply] }

theorem spatialCoordsCLM_def (n : ℕ) : spatialCoordsCLM n =
    LinearMap.toContinuousLinearMap
      { toFun := spatialCoords,
        map_add' := fun x y ↦ by ext i; simp only [spatialCoords_apply, PiLp.add_apply]
        map_smul' := fun c x ↦ by
          ext i; simp only [spatialCoords_apply, PiLp.smul_apply, RingHom.id_apply] } := by rfl

@[simp, grind =] theorem spatialCoordsCLM_apply (n : ℕ) (v : Ambient n) :
    spatialCoordsCLM n v = spatialCoords v := by rfl

private lemma hasFDerivAt_poincareAmb {n : ℕ} {v : Ambient n} (hv : 0 < 1 + v (Fin.last n)) :
    HasFDerivAt poincareAmb
      ((1 + v (Fin.last n))⁻¹ • spatialCoordsCLM n -
        (((1 + v (Fin.last n)) ^ 2)⁻¹ •
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) : Ambient n →L[ℝ] ℝ)).smulRight
          (spatialCoords v)) v := by
  let lastL : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
  have h1 : HasFDerivAt (fun x : Ambient n ↦ 1 + x (Fin.last n)) lastL v :=
    lastL.hasFDerivAt.const_add 1
  have hinv : HasFDerivAt (fun x : Ambient n ↦ (1 + x (Fin.last n))⁻¹)
      (-(((1 + v (Fin.last n)) ^ 2)⁻¹ • lastL)) v :=
    ((hasDerivAt_inv hv.ne').comp_hasFDerivAt v h1).congr_fderiv (neg_smul _ _)
  refine (hinv.smul (spatialCoordsCLM n).hasFDerivAt).congr_fderiv ?_
  ext w i
  change (1 + v (Fin.last n))⁻¹ * spatialCoords w i +
      (-(((1 + v (Fin.last n)) ^ 2)⁻¹ * lastL w)) * spatialCoords v i =
    (1 + v (Fin.last n))⁻¹ * spatialCoords w i -
      (((1 + v (Fin.last n)) ^ 2)⁻¹ * lastL w) * spatialCoords v i
  ring

private lemma inner_fderiv_poincareAmb_tangent {n : ℕ} (p : ModelSpace .hyperbolic n)
    {w₁ w₂ : Ambient n} (hw₁ : w₁ ∈ tangentSpaceAt p) (hw₂ : w₂ ∈ tangentSpaceAt p) :
    ⟪fderiv ℝ poincareAmb p.val w₁, fderiv ℝ poincareAmb p.val w₂⟫ =
      ((1 + p.val (Fin.last n))⁻¹) ^ 2 * ambientBilin .hyperbolic n w₁ w₂ := by
  set p₀ := p.val (Fin.last n)
  have hp₀_pos : 0 < 1 + p₀ := by linarith [p.last_val_pos_hyperbolic]
  rw [(hasFDerivAt_poincareAmb hp₀_pos).fderiv]
  have ht₁ := (mem_tangentSpaceAt_hyperbolic p w₁).mp hw₁
  have ht₂ := (mem_tangentSpaceAt_hyperbolic p w₂).mp hw₂
  rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_apply] at ht₁ ht₂
  have hp_sq : ‖spatialCoords p.val‖ ^ 2 = p₀ ^ 2 - 1 := by
    have hs := p.ambientBilin_val_self_hyperbolic
    rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
      TauCeti.minkowskiNormSq_def] at hs; linarith
  have heval : ∀ w : Ambient n,
      (((1 + p₀)⁻¹ • spatialCoordsCLM n -
        (((1 + p₀) ^ 2)⁻¹ •
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) : Ambient n →L[ℝ] ℝ)).smulRight
          (spatialCoords p.val)) w) =
      (1 + p₀)⁻¹ • spatialCoords w -
        (((1 + p₀) ^ 2)⁻¹ * w (Fin.last n)) • spatialCoords p.val := fun _ ↦ rfl
  rw [heval w₁, heval w₂, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (spatialCoords w₂) (spatialCoords p.val),
    ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_apply]
  rw [show ⟪spatialCoords w₁, spatialCoords p.val⟫ = w₁ (Fin.last n) * p₀ by linarith,
    show ⟪spatialCoords w₂, spatialCoords p.val⟫ = w₂ (Fin.last n) * p₀ by linarith, hp_sq]
  field_simp [hp₀_pos.ne']; ring

private lemma normDet_poincare_comp_eq {n k : ℕ} {r : (Fin k → ℝ) → ModelSpace .hyperbolic n}
    {u : Fin k → ℝ} (hd : DifferentiableAt ℝ (fun v ↦ (r v).val) u) :
    (fderiv ℝ (poincareAmb ∘ (fun v ↦ (r v).val) ∘ WithLp.ofLp) (WithLp.toLp 2 u)).normDet =
      ((1 + (r u).val (Fin.last n))⁻¹) ^ k *
        paramVolumeElem .hyperbolic (jacobianMatrix (fun v ↦ (r v).val) u) ∧
    (Injective (fderiv ℝ (poincareAmb ∘ (fun v ↦ (r v).val) ∘ WithLp.ofLp) (WithLp.toLp 2 u)) ↔
      Injective (fderiv ℝ (fun v ↦ (r v).val) u)) := by
  set f := fun v : Fin k → ℝ ↦ (r v).val; set w := WithLp.toLp 2 u; set p₀ := (r u).val (Fin.last n)
  have hp₀ : 0 < 1 + p₀ := by linarith [(r u).last_val_pos_hyperbolic]
  have hdfL : DifferentiableAt ℝ (f ∘ WithLp.ofLp) w := differentiableAt_comp_ofLp_iff.mpr hd
  have hchain : fderiv ℝ (poincareAmb ∘ f ∘ WithLp.ofLp) w =
      (fderiv ℝ poincareAmb (f u)).comp (fderiv ℝ (f ∘ WithLp.ofLp) w) :=
    fderiv_comp w (hasFDerivAt_poincareAmb hp₀).differentiableAt hdfL
  have htan := jacobianCol_mem_tangentSpaceAt hd
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have hb : ∀ j : Fin k, b j = EuclideanSpace.single j 1 := fun j ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  refine ⟨?_, ?_⟩
  · have hsq := (fderiv ℝ (poincareAmb ∘ f ∘ WithLp.ofLp) w).toLinearMap.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe] at hsq
    have hgram : Matrix.gram ℝ (fun j ↦ fderiv ℝ (poincareAmb ∘ f ∘ WithLp.ofLp) w (b j)) =
        (((1 + p₀)⁻¹) ^ 2) • paramGramMatrix .hyperbolic (jacobianMatrix f u) := by
      ext i j
      rw [Matrix.gram_apply, hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hb i, hb j, ← jacobianCol_jacobianMatrix, ← jacobianCol_jacobianMatrix,
        inner_fderiv_poincareAmb_tangent (r u) (htan i) (htan j), Matrix.smul_apply, smul_eq_mul,
        paramGramMatrix_apply]
    rw [hgram, Matrix.det_smul, Fintype.card_fin] at hsq
    refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hp₀.le) _) (paramVolumeElem_nonneg _ _))).mp ?_
    rw [hsq, mul_pow, paramVolumeElem_eq_sqrt_det htan,
      Real.sq_sqrt (det_paramGramMatrix_nonneg htan), ← pow_mul, mul_comm 2 k, pow_mul]
  · rw [hchain, fderiv_comp_ofLp_eq]
    let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
    refine ⟨fun hinj x₁ x₂ hx ↦ e.symm.injective (hinj ?_), fun hinj ξ₁ ξ₂ hξ ↦ ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact congrArg (fderiv ℝ poincareAmb (f u)) hx
    · have hsub_tan : fderiv ℝ f u (e (ξ₁ - ξ₂)) ∈ tangentSpaceAt (r u) := by
        rw [show e (ξ₁ - ξ₂) = ∑ j : Fin k, e (ξ₁ - ξ₂) j • Pi.single j 1 by
          ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul, ← jacobianCol_jacobianMatrix_eq_fderiv_single]
        exact Submodule.smul_mem _ _ (htan j)
      have h0 : fderiv ℝ poincareAmb (f u) (fderiv ℝ f u (e (ξ₁ - ξ₂))) = 0 := by
        simpa [map_sub] using sub_eq_zero.mpr hξ
      have hinn := inner_fderiv_poincareAmb_tangent (r u) hsub_tan hsub_tan
      rw [h0, inner_zero_left] at hinn
      have hbil0 := (mul_eq_zero.mp hinn.symm).resolve_left (pow_ne_zero 2 (inv_ne_zero hp₀.ne'))
      have hv0 : fderiv ℝ f u (e (ξ₁ - ξ₂)) = 0 :=
        by_contra fun hne ↦ (ambientBilin_tangent_pos_of_ne_zero (r u) hsub_tan hne).ne' hbil0
      have he0 : e (ξ₁ - ξ₂) = e 0 := hinj (by rw [hv0, map_zero, map_zero])
      exact sub_eq_zero.mp (e.injective he0)

private lemma exists_monotone_isCompact_exhaustion {k : ℕ} {E : Set (EuclideanSpace ℝ (Fin k))}
    (hE : MeasurableSet E) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin k)),
      Monotone K ∧ (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ E) ∧ volume (E \ ⋃ m, K m) = 0 := by
  have hpiece : ∀ m : ℕ, ∃ C : Set (EuclideanSpace ℝ (Fin k)),
      C ⊆ E ∩ Metric.closedBall 0 m ∧ IsCompact C ∧
        volume ((E ∩ Metric.closedBall 0 m) \ C) < (1 : ℝ≥0∞) / (m + 1) := fun m ↦
    (hE.inter measurableSet_closedBall).exists_isCompact_sdiff_lt
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne (by simp)
  choose C hC_sub hC_cpt hC_lt using hpiece
  let K : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun m ↦ ⋃ i ∈ Finset.range (m + 1), C i
  refine ⟨K, fun a b hab ↦ biUnion_mono (Finset.range_mono (by omega)) fun _ _ ↦ Subset.rfl,
    fun m ↦ Finset.isCompact_biUnion _ fun i _ ↦ hC_cpt i,
    fun m ↦ iUnion₂_subset fun i _ ↦ (hC_sub i).trans inter_subset_left, ?_⟩
  have hcov : E \ ⋃ m, K m ⊆ ⋃ j : ℕ, (E ∩ Metric.closedBall 0 j) \ ⋃ m, K m := fun x hx ↦ by
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨j, ⟨hx.1, mem_closedBall_zero_iff.mpr hj⟩, hx.2⟩
  refine measure_mono_null hcov (measure_iUnion_null fun j ↦ le_antisymm ?_ bot_le)
  have htend0 : Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend0 ?_
  filter_upwards [Filter.eventually_ge_atTop j] with m hm
  have hsub : (E ∩ Metric.closedBall 0 j) \ (⋃ l, K l) ⊆ (E ∩ Metric.closedBall 0 m) \ C m :=
    fun x hx ↦ ⟨⟨hx.1.1, mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx.1.2).trans (Nat.cast_le.mpr hm))⟩,
      fun hxC ↦ hx.2 (mem_iUnion.mpr ⟨m, mem_biUnion (Finset.mem_range.mpr (by omega)) hxC⟩)⟩
  simpa [one_div] using (measure_mono hsub).trans (hC_lt m).le

/-- **Unified Space-Form Area Formula** (Subsection 2.2, line 250): for any geometry `G`,
measurable domain `D ⊆ Fin k → ℝ`, and injective regular parametrization `r : (Fin k → ℝ) →
ModelSpace G n` on `D`, `μHE[k] (r '' D)` equals the Lebesgue integral of `paramVolumeElem`. -/
theorem euclideanHausdorffMeasure_image_modelSpace_eq (G : GeometryKind) {n k : ℕ}
    {D : Set (Fin k → ℝ)} (hD : MeasurableSet D) {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r D) :
    μHE[k] (r '' D) =
      ∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u)) := by
  set f := fun v : Fin k → ℝ ↦ (r v).val
  set s : Set (EuclideanSpace ℝ (Fin k)) := (MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' D
  have hs : MeasurableSet s := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableSet_image.mpr hD
  have hs_iff : ∀ w : EuclideanSpace ℝ (Fin k), w ∈ s ↔ WithLp.ofLp w ∈ D := fun w ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hw ↦ ⟨WithLp.ofLp w, hw, rfl⟩⟩
  have hrhs : ∫⁻ w in s, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix f (WithLp.ofLp w))) =
      ∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix f u)) := by
    have hemb := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding
    have hg_meas : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦
        ENNReal.ofReal (paramVolumeElem G (jacobianMatrix f (WithLp.ofLp w)))) :=
      ((measurable_paramVolumeElem_jacobianMatrix G f).comp
        (WithLp.measurable_ofLp 2 _)).ennreal_ofReal
    rw [← (PiLp.volume_preserving_toLp (Fin k)).map_eq, ← MeasurableEquiv.coe_toLp,
      setLIntegral_map hs hg_meas hemb.measurable]
    congr 1; ext u; simp [s]
  rw [← hrhs]
  have hdfL : ∀ w ∈ s, DifferentiableAt ℝ (f ∘ WithLp.ofLp) w := fun w hw ↦
    differentiableAt_comp_ofLp_iff.mpr (hd _ ((hs_iff w).mp hw))
  have hinj_fL : ∀ w ∈ s, Injective (fderiv ℝ (f ∘ WithLp.ofLp) w) := fun w hw ↦ by
    rw [fderiv_comp_ofLp_eq]
    exact (hinj_d _ ((hs_iff w).mp hw)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).injective
  have hinj_on_fL : InjOn (f ∘ WithLp.ofLp) s := fun w₁ hw₁ w₂ hw₂ h ↦
    WithLp.ofLp_injective 2 (hinj ((hs_iff w₁).mp hw₁) ((hs_iff w₂).mp hw₂) (ModelSpace.ext h))
  have himg_fL : (f ∘ WithLp.ofLp) '' s = ModelSpace.val '' (r '' D) := by
    ext v; simp only [mem_image, hs_iff]; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨r (WithLp.ofLp w), ⟨WithLp.ofLp w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨WithLp.toLp 2 u, hu, rfl⟩
  cases G
  · have hiso : Isometry (ModelSpace.val : ModelSpace .euclidean n → Ambient n) :=
      Isometry.of_dist_eq fun p q ↦ by rw [dist_eq_norm, ModelSpace.dist_euclidean_eq]
    have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      hs hdfL hinj_fL hinj_on_fL
    rw [finrank_euclideanSpace_fin] at harea
    rw [← hiso.euclideanHausdorffMeasure_image (r '' D), ← himg_fL, ← harea]
    exact setLIntegral_congr_fun hs fun w _ ↦ by
      simpa using congrArg ENNReal.ofReal
        (normDet_fderiv_eq_paramVolumeElem_of_ne_hyperbolic (by decide) f (WithLp.ofLp w))
  · have hcomp : ModelSpace.val '' (r '' D) = Subtype.val ''
        (SpaceForm.SphereSpace.toScaledSphere zero_lt_one '' (sphereSpaceEquiv n '' (r '' D))) := by
      ext v; simp only [mem_image]; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩; exact ⟨p, hp, by simp⟩
    have hval_img : μHE[k] (ModelSpace.val '' (r '' D)) = μHE[k] (r '' D) := by
      rw [hcomp, isometry_subtype_coe.euclideanHausdorffMeasure_image,
        SpaceForm.euclideanHausdorffMeasure_sphereSpace_eq zero_lt_one k,
        (sphereSpaceEquiv n).isometry.euclideanHausdorffMeasure_image]
    have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      hs hdfL hinj_fL hinj_on_fL
    rw [finrank_euclideanSpace_fin] at harea
    rw [← hval_img, ← himg_fL, ← harea]
    exact setLIntegral_congr_fun hs fun w _ ↦ by
      simpa using congrArg ENNReal.ofReal
        (normDet_fderiv_eq_paramVolumeElem_of_ne_hyperbolic (by decide) f (WithLp.ofLp w))
  · set φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := poincareAmb ∘ f ∘ WithLp.ofLp
    have hdφ : ∀ w ∈ s, DifferentiableAt ℝ φ w := fun w hw ↦
      (hasFDerivAt_poincareAmb (by
        dsimp only [f, Function.comp_apply]
        linarith [(r (WithLp.ofLp w)).last_val_pos_hyperbolic]))
        |>.differentiableAt.comp w (hdfL w hw)
    have hinj_dφ : ∀ w ∈ s, Injective (fderiv ℝ φ w) := fun w hw ↦
      (normDet_poincare_comp_eq (hd _ ((hs_iff w).mp hw))).2.mpr (hinj_d _ ((hs_iff w).mp hw))
    have hinj_φ : InjOn φ s := fun w₁ hw₁ w₂ hw₂ h ↦ by
      have h1 := congrArg poincareModelInv h
      simp only [φ, f, Function.comp_apply, poincareModelInv_poincareAmb] at h1
      exact WithLp.ofLp_injective 2 (hinj ((hs_iff w₁).mp hw₁) ((hs_iff w₂).mp hw₂) h1)
    have hlam_eq : ∀ p : ModelSpace .hyperbolic n,
        2 / (1 - ‖poincareAmb p.val‖ ^ 2) = 1 + p.val (Fin.last n) := fun p ↦ by
      set p₀ := p.val (Fin.last n)
      have hp₀ : 0 < 1 + p₀ := by linarith [p.last_val_pos_hyperbolic]
      have hsp : ‖spatialCoords p.val‖ ^ 2 = p₀ ^ 2 - 1 := by
        have h := p.ambientBilin_val_self_hyperbolic
        rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
          TauCeti.minkowskiNormSq_def] at h; linarith
      rw [show ‖poincareAmb p.val‖ ^ 2 = (p₀ - 1) / (1 + p₀) by
        rw [poincareAmb, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp₀.le), mul_pow, inv_pow,
          hsp]; field_simp [hp₀.ne']; ring]; field_simp [hp₀.ne']; ring
    obtain ⟨K, hK_mono, hK_cpt, hK_sub, hK_null⟩ := exists_monotone_isCompact_exhaustion hs
    have hKcpt_eq : ∀ m : ℕ, μHE[k] ((r ∘ WithLp.ofLp) '' K m) =
        ∫⁻ w in K m, ENNReal.ofReal
          (paramVolumeElem .hyperbolic (jacobianMatrix f (WithLp.ofLp w))) := fun m ↦ by
      have hKm_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
      have hSm_cpt : IsCompact (φ '' K m) := (hK_cpt m).image_of_continuousOn
        fun w hw ↦ (hdφ w (hK_sub m hw)).continuousAt.continuousWithinAt
      have hSm_ball : φ '' K m ⊆ Metric.ball 0 1 := by
        rintro _ ⟨w, _, rfl⟩; exact mem_ball_zero_iff.mpr (poincareAmb_mem_ball _)
      have himg_eq : poincareModelInv '' (φ '' K m) = (r ∘ WithLp.ofLp) '' K m := by
        ext p; simp only [φ, f, Function.comp_apply, mem_image]
        exact ⟨by
          rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (poincareModelInv_poincareAmb _).symm⟩,
          by rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, poincareModelInv_poincareAmb _⟩⟩
      have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hKm_meas
        (fun w hw ↦ hdφ w (hK_sub m hw)) (fun w hw ↦ hinj_dφ w (hK_sub m hw))
        (hinj_φ.mono (hK_sub m)) (fun w ↦ ENNReal.ofReal ((2 / (1 - ‖w‖ ^ 2)) ^ k))
      rw [finrank_euclideanSpace_fin] at harea
      rw [← himg_eq, euclideanHausdorffMeasure_poincareModelInv_compact k hSm_cpt hSm_ball, harea]
      refine setLIntegral_congr_fun hKm_meas fun w hw ↦ ?_
      have hnd := (normDet_poincare_comp_eq (hd _ ((hs_iff w).mp (hK_sub m hw)))).1
      have hp₀ : 0 < 1 + (r (WithLp.ofLp w)).val (Fin.last n) := by
        linarith [(r (WithLp.ofLp w)).last_val_pos_hyperbolic]
      change ENNReal.ofReal (fderiv ℝ φ w).normDet * ENNReal.ofReal ((2 / (1 - ‖φ w‖ ^ 2)) ^ k) = _
      rw [hnd, show φ w = poincareAmb (r (WithLp.ofLp w)).val from rfl, hlam_eq,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (inv_nonneg.mpr hp₀.le) _)
          (paramVolumeElem_nonneg _ _))]
      congr 1; rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hp₀.ne', one_pow, one_mul]
    set U := ⋃ m, K m; set N := s \ U
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun m ↦ (hK_cpt m).isClosed.measurableSet
    have hN_meas : MeasurableSet N := hs.diff hU_meas
    have hU_eq : μHE[k] ((r ∘ WithLp.ofLp) '' U) = ∫⁻ w in U,
        ENNReal.ofReal (paramVolumeElem .hyperbolic (jacobianMatrix f (WithLp.ofLp w))) := by
      have hK_img_mono : Monotone (fun m ↦ (r ∘ WithLp.ofLp) '' K m) :=
        fun a b hab ↦ image_mono (hK_mono hab)
      rw [image_iUnion, hK_img_mono.measure_iUnion, iSup_congr hKcpt_eq]
      symm
      rw [← lintegral_indicator hU_meas,
        iSup_congr fun m ↦ (lintegral_indicator (hK_cpt m).isClosed.measurableSet _).symm]
      have hg_hyp : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦
          ENNReal.ofReal (paramVolumeElem .hyperbolic (jacobianMatrix f (WithLp.ofLp w)))) :=
        ((measurable_paramVolumeElem_jacobianMatrix .hyperbolic f).comp
          (WithLp.measurable_ofLp 2 _)).ennreal_ofReal
      rw [← lintegral_iSup (fun m ↦ hg_hyp.indicator (hK_cpt m).isClosed.measurableSet)
        (fun a b hab w ↦ indicator_le_indicator_of_subset (hK_mono hab) (fun _ ↦ bot_le) w)]
      congr 1; ext w
      by_cases hw : w ∈ U
      · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hw
        exact le_antisymm
          (le_iSup_of_le m₀ (by simp [Set.indicator, hw, hm₀]))
          (iSup_le fun m ↦ by by_cases hm : w ∈ K m <;> simp [Set.indicator, hw, hm])
      · have hnot : ∀ m, w ∉ K m := fun m hm ↦ hw (mem_iUnion.mpr ⟨m, hm⟩)
        simp [Set.indicator, hw, hnot]
    have hφN_zero : μHE[k] (φ '' N) = 0 := by
      have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
        hN_meas (fun w hw ↦ hdφ w hw.1) (fun w hw ↦ hinj_dφ w hw.1) (hinj_φ.mono sdiff_subset)
      rw [finrank_euclideanSpace_fin] at harea
      rw [← harea]
      exact setLIntegral_measure_zero N _ hK_null
    have hrN_zero : μHE[k] ((r ∘ WithLp.ofLp) '' N) = 0 := by
      have hcov : (r ∘ WithLp.ofLp) '' N ⊆ ⋃ m : ℕ, poincareModelInv ''
          (φ '' N ∩ Metric.closedBall 0 (1 - 1 / ((m : ℝ) + 2))) := by
        rintro _ ⟨w, hw, rfl⟩
        have hlt : ‖φ w‖ < 1 := poincareAmb_mem_ball (r (WithLp.ofLp w))
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - ‖φ w‖))
        have hrad : ‖φ w‖ ≤ 1 - 1 / ((m : ℝ) + 2) := by
          rw [le_sub_comm, div_le_iff₀ (by positivity)]
          have h1 : 1 < ((m : ℝ) + 2) * (1 - ‖φ w‖) :=
            (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hm.trans (by linarith : (m : ℝ) < (m : ℝ) + 2))
          nlinarith
        exact mem_iUnion.mpr ⟨m, φ w,
          ⟨mem_image_of_mem φ hw, mem_closedBall_zero_iff.mpr hrad⟩, poincareModelInv_poincareAmb _⟩
      refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
      have hR0 : 0 ≤ 1 - 1 / ((m : ℝ) + 2) :=
        sub_nonneg.mpr
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
      have hlip := (lipschitzOnWith_poincareModelInv_closedBall (n := n) hR0
        (sub_lt_self 1 (by positivity))).mono (inter_subset_right : φ '' N ∩ _ ⊆ _)
      exact le_antisymm ((hlip.euclideanHausdorffMeasure_image_le k).trans
        (by rw [measure_mono_null inter_subset_left hφN_zero, mul_zero])) bot_le
    have hs_split : s = U ∪ N := (union_sdiff_cancel (iUnion_subset hK_sub)).symm
    have hr_img : r '' D = (r ∘ WithLp.ofLp) '' U ∪ (r ∘ WithLp.ofLp) '' N := by
      rw [← image_union, ← hs_split]; ext p; simp only [mem_image, hs_iff, Function.comp_apply]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨WithLp.toLp 2 u, hu, rfl⟩,
        by rintro ⟨w, hw, rfl⟩; exact ⟨WithLp.ofLp w, hw, rfl⟩⟩
    have hunion : μHE[k] ((r ∘ WithLp.ofLp) '' U ∪ (r ∘ WithLp.ofLp) '' N) =
        μHE[k] ((r ∘ WithLp.ofLp) '' U) :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hrN_zero, add_zero]))
        (measure_mono subset_union_left)
    rw [hr_img, hunion, hU_eq]
    conv_rhs => rw [hs_split]
    rw [lintegral_union hN_meas disjoint_sdiff_self_right,
      setLIntegral_measure_zero N _ hK_null, add_zero]

/-- Measure-pushforward form of the unified area formula on `ModelSpace G n`. -/
theorem restrict_map_withDensity_paramVolumeElem_eq (G : GeometryKind) {n k : ℕ}
    {D : Set (Fin k → ℝ)} (hD : MeasurableSet D) {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r D) :
    Measure.map (D.domRestrict r)
        (Measure.comap (↑) (volume.withDensity fun u ↦
          ENNReal.ofReal (paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u)))) =
      (μHE[k] : Measure (ModelSpace G n)).restrict (r '' D) := by
  have hcont : ContinuousOn r D :=
    ModelSpace.isInducing_val.continuousOn_iff.mpr
      fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  have he := hcont.measurableEmbedding hD hinj
  have hc := MeasurableEmbedding.subtype_coe hD
  refine Measure.ext fun t ht ↦ ?_
  have hr : MeasurableSet (((↑) : D → Fin k → ℝ) '' (D.domRestrict r ⁻¹' t)) :=
    hc.measurableSet_image.mpr (he.measurable ht)
  rw [Measure.map_apply he.measurable ht,
    Measure.comap_apply _ hc.injective (fun _ h ↦ hc.measurableSet_image.mpr h) _
      (he.measurable ht),
    withDensity_apply _ hr,
    ← euclideanHausdorffMeasure_image_modelSpace_eq G hr
      (fun u hu ↦ hd u (Subtype.coe_image_subset D _ hu))
      (fun u hu ↦ hinj_d u (Subtype.coe_image_subset D _ hu))
      (hinj.mono (Subtype.coe_image_subset D _)),
    Measure.restrict_apply ht]
  congr 1; ext y; simp only [mem_image, mem_preimage, domRestrict_apply, mem_inter_iff]; aesop

/-- **Weighted `ENNReal` Area Formula on `ModelSpace G n`**: for any nonnegative weight
`g : ModelSpace G n → ℝ≥0∞`, integrating `g` with respect to `μHE[k]` over `r '' D` pulls back
with Jacobian factor `paramVolumeElem`. -/
theorem lintegral_image_modelSpace_eq (G : GeometryKind) {n k : ℕ}
    {D : Set (Fin k → ℝ)} (hD : MeasurableSet D) {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r D) (g : ModelSpace G n → ℝ≥0∞) :
    ∫⁻ x in r '' D, g x ∂μHE[k] =
      ∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u)) *
        g (r u) := by
  have hcont : ContinuousOn r D :=
    ModelSpace.isInducing_val.continuousOn_iff.mpr
      fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  rw [← restrict_map_withDensity_paramVolumeElem_eq G hD hd hinj_d hinj,
    (hcont.measurableEmbedding hD hinj).lintegral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := g)]
  rw [← (MeasurableEmbedding.subtype_coe hD).lintegral_map, map_comap_subtype_coe hD,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
      (measurable_paramVolumeElem_jacobianMatrix G _).ennreal_ofReal (g ∘ r) hD
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; rfl

/-- Bochner integrability equivalence on `r '' D ⊆ ModelSpace G n`. -/
theorem integrableOn_image_modelSpace_iff (G : GeometryKind) {n k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin k → ℝ)} (hD : MeasurableSet D) {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r D) (g : ModelSpace G n → F) :
    IntegrableOn g (r '' D) μHE[k] ↔ IntegrableOn
      (fun u ↦ paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) • g (r u)) D := by
  have hcont : ContinuousOn r D :=
    ModelSpace.isInducing_val.continuousOn_iff.mpr
      fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  rw [IntegrableOn, ← restrict_map_withDensity_paramVolumeElem_eq G hD hd hinj_d hinj,
    (hcont.measurableEmbedding hD hinj).integrable_map_iff]
  simp only [domRestrict_eq, ← Function.comp_assoc]
  rw [← (MeasurableEmbedding.subtype_coe hD).integrable_map_iff, map_comap_subtype_coe hD,
    restrict_withDensity hD, integrable_withDensity_iff_integrable_smul₀'
      (measurable_paramVolumeElem_jacobianMatrix G _).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (paramVolumeElem_nonneg _ _), Function.comp_apply, IntegrableOn]

/-- **Bochner Change-of-Variables Formula on `ModelSpace G n`** (Subsection 2.2, line 250): for any
normed space `F` and `g : ModelSpace G n → F`, integrating `g` over `r '' D` with respect to
`μHE[k]` pulls back with scalar factor `paramVolumeElem`. -/
theorem setIntegral_image_modelSpace_eq (G : GeometryKind) {n k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin k → ℝ)} (hD : MeasurableSet D) {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r D) (g : ModelSpace G n → F) :
    ∫ x in r '' D, g x ∂μHE[k] =
      ∫ u in D, paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) • g (r u) := by
  have hcont : ContinuousOn r D :=
    ModelSpace.isInducing_val.continuousOn_iff.mpr
      fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  rw [← restrict_map_withDensity_paramVolumeElem_eq G hD hd hinj_d hinj,
    (hcont.measurableEmbedding hD hinj).integral_map]
  simp only [domRestrict_apply, ← Function.comp_apply (f := g)]
  rw [← (MeasurableEmbedding.subtype_coe hD).integral_map, map_comap_subtype_coe hD,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_paramVolumeElem_jacobianMatrix G _).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g ∘ r) hD]
  simp only [ENNReal.toReal_ofReal (paramVolumeElem_nonneg _ _), Function.comp_apply]

private lemma dist_modelSpace_le_pi_div_two_mul_norm_sub {G : GeometryKind} {n : ℕ}
    (p q : ModelSpace G n) : dist p q ≤ (Real.pi / 2) * ‖p.val - q.val‖ := by
  have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  cases G
  · rw [ModelSpace.dist_euclidean_eq]; exact le_mul_of_one_le_left (norm_nonneg _) hpi
  · rw [← (sphereSpaceEquiv n).dist_eq]
    set x := sphereSpaceEquiv n p; set y := sphereSpaceEquiv n q
    have hchord : ‖p.val - q.val‖ = 2 * Real.sin (dist x y / 2) := by
      have h := SpaceForm.SphereSpace.norm_sub_val_eq_two_mul_sin (n := n) (c := 1)
        (sphereSpaceEquiv n p) (sphereSpaceEquiv n q)
      rwa [SpaceForm.SphereSpace.scale_of_pos zero_lt_one, Real.sqrt_one, one_mul,
        coe_val_sphereSpaceEquiv_apply, coe_val_sphereSpaceEquiv_apply] at h
    have hj := Real.mul_le_sin (div_nonneg (dist_nonneg (x := x) (y := y)) zero_le_two)
      (by linarith [(ModelSpace.dist_spherical_mem_Icc p q).2, (sphereSpaceEquiv n).dist_eq p q])
    rw [hchord]
    have hcalc : (Real.pi / 2) * (2 * (2 / Real.pi * (dist x y / 2))) = dist x y := by
      field_simp [Real.pi_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (Real.pi / 2) * 2)]
  · refine (?_ : dist p q ≤ ‖p.val - q.val‖).trans (le_mul_of_one_le_left (norm_nonneg _) hpi)
    have hcosh := ModelSpace.cosh_dist_hyperbolic p q
    rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_apply] at hcosh
    have hp_sq : p.val (Fin.last n) ^ 2 - ‖spatialCoords p.val‖ ^ 2 = 1 := by
      have h := p.ambientBilin_val_self_hyperbolic
      rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
        TauCeti.minkowskiNormSq_def] at h; linarith
    have hq_sq : q.val (Fin.last n) ^ 2 - ‖spatialCoords q.val‖ ^ 2 = 1 := by
      have h := q.ambientBilin_val_self_hyperbolic
      rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
        TauCeti.minkowskiNormSq_def] at h; linarith
    have hsp_sub : spatialCoords (p.val - q.val) = spatialCoords p.val - spatialCoords q.val := by
      ext i; simp only [spatialCoords_apply, PiLp.sub_apply]
    have hnorm : ‖p.val - q.val‖ ^ 2 =
        2 * (p.val (Fin.last n) - q.val (Fin.last n)) ^ 2 + 2 * (Real.cosh (dist p q) - 1) := by
      rw [norm_sq_ambient_eq, hsp_sub, norm_sub_sq_real, PiLp.sub_apply]; linarith
    have hs_ge : dist p q / 2 ≤ Real.sinh (dist p q / 2) := by
      simpa only [Real.arsinh_sinh] using arsinh_le_self_of_nonneg
        (Real.sinh_nonneg_iff.mpr (div_nonneg dist_nonneg zero_le_two))
    have h2c := Real.cosh_two_mul (dist p q / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2c
    exact (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mp (by
      nlinarith [Real.cosh_sq_sub_sinh_sq (dist p q / 2),
        pow_le_pow_left₀ (div_nonneg dist_nonneg zero_le_two) hs_ge 2,
        sq_nonneg (p.val (Fin.last n) - q.val (Fin.last n))])

/-- If `u ↦ (r u).val` is Lipschitz on `D` and `volume Z = 0` with `Z ⊆ D`, then
`μHE[k] (r '' Z) = 0` automatically across all three geometries. -/
theorem euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith
    {G : GeometryKind} {n k : ℕ} {K : ℝ≥0} {D Z : Set (Fin k → ℝ)}
    {r : (Fin k → ℝ) → ModelSpace G n}
    (hlip : LipschitzOnWith K (fun v ↦ (r v).val) D) (hZD : Z ⊆ D) (hZ : volume Z = 0) :
    μHE[k] (r '' Z) = 0 := by
  let C : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩ * K
  have hlip_euc : LipschitzOnWith C (r ∘ WithLp.ofLp)
      ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' Z) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    have hnorm_le : dist u₁ u₂ ≤ dist (WithLp.toLp 2 u₁) (WithLp.toLp 2 u₂) :=
      dist_pi_le_iff dist_nonneg |>.mpr fun i ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (WithLp.toLp 2 (u₁ - u₂)) i
    calc dist (r u₁) (r u₂)
        ≤ (Real.pi / 2) * ‖(r u₁).val - (r u₂).val‖ :=
          dist_modelSpace_le_pi_div_two_mul_norm_sub _ _
      _ ≤ (Real.pi / 2) * (K * dist u₁ u₂) := mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using hlip.dist_le_mul u₁ (hZD hu₁) u₂ (hZD hu₂)) (by positivity)
      _ ≤ (C : ℝ) * dist (WithLp.toLp 2 u₁) (WithLp.toLp 2 u₂) := by
          dsimp only [C]
          calc (Real.pi / 2) * ((K : ℝ) * dist u₁ u₂)
              = ((Real.pi / 2) * (K : ℝ)) * dist u₁ u₂ := by ring
            _ ≤ ((Real.pi / 2) * (K : ℝ)) * dist (WithLp.toLp 2 u₁) (WithLp.toLp 2 u₂) :=
                mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  have hvol_Z : μHE[k] ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' Z) = 0 := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← (PiLp.volume_preserving_toLp (Fin k)).map_eq, ← MeasurableEquiv.coe_toLp,
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding.map_apply,
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).preimage_image, hZ]
  rw [show r '' Z = (r ∘ WithLp.ofLp) '' ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' Z) by
    ext; simp [mem_image]]
  exact le_antisymm ((hlip_euc.euclideanHausdorffMeasure_image_le k).trans
    (by rw [hvol_Z, mul_zero])) bot_le

/-- If `u ↦ (r u).val` is globally $C^1$ (`ContDiff ℝ 1`) and `volume Z = 0`, then
`μHE[k] (r '' Z) = 0` automatically. -/
theorem euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_contDiff
    {G : GeometryKind} {n k : ℕ} {Z : Set (Fin k → ℝ)} {r : (Fin k → ℝ) → ModelSpace G n}
    (hr : ContDiff ℝ 1 (fun v ↦ (r v).val)) (hZ : volume Z = 0) :
    μHE[k] (r '' Z) = 0 := by
  have hcov : r '' Z = ⋃ m : ℕ, r '' (Z ∩ Metric.closedBall 0 m) := by
    ext p; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨by
      rintro ⟨u, hu, rfl⟩; obtain ⟨m, hm⟩ := exists_nat_ge ‖u‖; exact ⟨m, u, ⟨hu, hm⟩, rfl⟩,
      by rintro ⟨_, u, ⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩⟩
  rw [hcov]; refine measure_iUnion_null fun m ↦ ?_
  obtain ⟨M, hM⟩ := isCompact_closedBall (x := (0 : Fin k → ℝ)) (r := m)
    |>.exists_bound_of_continuousOn (hr.continuous_fderiv one_ne_zero).continuousOn
  have hlip : LipschitzOnWith (Real.toNNReal M) (fun v ↦ (r v).val) (Metric.closedBall 0 m) :=
    (convex_closedBall (0 : Fin k → ℝ) m).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun u _ ↦ (hr.differentiable one_ne_zero u)) fun u hu ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hM u hu).trans (le_max_left _ _)
  exact euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith hlip
    inter_subset_right (measure_mono_null inter_subset_left hZ)

/-- **Almost-everywhere regular `ENNReal` area formula** allowing a measurable singular subset `Z`
with `volume (D ∩ Z) = 0` and `μHE[k] (r '' (D ∩ Z)) = 0`. -/
theorem lintegral_image_modelSpace_eq_of_null (G : GeometryKind) {n k : ℕ}
    {D Z : Set (Fin k → ℝ)} (hD : MeasurableSet D) (hZ : MeasurableSet Z)
    {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r (D \ Z))
    (hZ_vol : volume (D ∩ Z) = 0) (hZ_img : μHE[k] (r '' (D ∩ Z)) = 0)
    (g : ModelSpace G n → ℝ≥0∞) :
    ∫⁻ x in r '' D, g x ∂μHE[k] =
      ∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u)) *
        g (r u) := by
  have hD_eq : D = (D \ Z) ∪ (D ∩ Z) := (Set.sdiff_union_inter D Z).symm
  have himg_ae : (r '' D : Set (ModelSpace G n)) =ᵐ[μHE[k]] r '' (D \ Z) := by
    conv_lhs => rw [hD_eq, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ_img)
  have hdom_ae : (D : Set (Fin k → ℝ)) =ᵐ[volume] D \ Z := by
    conv_lhs => rw [hD_eq]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ_vol)
  rw [setLIntegral_congr himg_ae, setLIntegral_congr hdom_ae]
  exact lintegral_image_modelSpace_eq G (hD.diff hZ) hd hinj_d hinj g

/-- **Almost-everywhere regular Hausdorff measure formula** allowing a singular null set `Z`. -/
theorem euclideanHausdorffMeasure_image_modelSpace_eq_of_null (G : GeometryKind) {n k : ℕ}
    {D Z : Set (Fin k → ℝ)} (hD : MeasurableSet D) (hZ : MeasurableSet Z)
    {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r (D \ Z))
    (hZ_vol : volume (D ∩ Z) = 0) (hZ_img : μHE[k] (r '' (D ∩ Z)) = 0) :
    μHE[k] (r '' D) =
      ∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u)) := by
  simpa using lintegral_image_modelSpace_eq_of_null G hD hZ hd hinj_d hinj hZ_vol hZ_img 1

/-- **Almost-everywhere regular Bochner change-of-variables formula** on `ModelSpace G n` allowing
a singular null set `Z`. -/
theorem setIntegral_image_modelSpace_eq_of_null (G : GeometryKind) {n k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D Z : Set (Fin k → ℝ)} (hD : MeasurableSet D) (hZ : MeasurableSet Z)
    {r : (Fin k → ℝ) → ModelSpace G n}
    (hd : ∀ u ∈ D \ Z, DifferentiableAt ℝ (fun v ↦ (r v).val) u)
    (hinj_d : ∀ u ∈ D \ Z, Injective (fderiv ℝ (fun v ↦ (r v).val) u))
    (hinj : InjOn r (D \ Z))
    (hZ_vol : volume (D ∩ Z) = 0) (hZ_img : μHE[k] (r '' (D ∩ Z)) = 0)
    (g : ModelSpace G n → F) :
    ∫ x in r '' D, g x ∂μHE[k] =
      ∫ u in D, paramVolumeElem G (jacobianMatrix (fun v ↦ (r v).val) u) • g (r u) := by
  have hD_eq : D = (D \ Z) ∪ (D ∩ Z) := (Set.sdiff_union_inter D Z).symm
  have himg_ae : (r '' D : Set (ModelSpace G n)) =ᵐ[μHE[k]] r '' (D \ Z) := by
    conv_lhs => rw [hD_eq, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ_img)
  have hdom_ae : (D : Set (Fin k → ℝ)) =ᵐ[volume] D \ Z := by
    conv_lhs => rw [hD_eq]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hZ_vol)
  rw [setIntegral_congr_set himg_ae, setIntegral_congr_set hdom_ae]
  exact setIntegral_image_modelSpace_eq G (hD.diff hZ) hd hinj_d hinj g

end Papers.arxiv_2412_03080
