module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.CurvatureFlow.LagrangianQuadraticPotential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Hessian

/-!
# Graphical Volume Element and Linearized Parabolic Operator for Potential LMCF

Formalization of the first part of Section 2 (*Jacobi Inequality*) of Arunima Bhattacharya,
Micah Warren, and Daniel Weser, *A Liouville type theorem for ancient Lagrangian Mean Curvature
flows* (`arXiv:2407.12733`, `arxiv.tex`, lines 213–231), under
standard Lean axioms: graphical volume element $V(M) = \sqrt{\det g(M)}$, volume root
$b(M) = V(M)^{1/n}$, linearized operator $L_u f = \partial_t f - \mathrm{tr}(g^{-1} D^2_x f)$,
metric gradient norm squared $\lvert \nabla_g f \rvert^2$, product and critical-point identities,
orthogonal coordinate invariance, spatial `ConvexOn` to `PosSemidef` bridge, and $L_u u_k = 0$.

## Main declarations
- `Papers.arxiv_2407_12733.lagrangianVolumeElement`, `lagrangianVolumeRoot`,
  `lagrangianPotentialVolumeRoot`, `one_add_eigenvalue_sq_le_lagrangianVolumeRoot_pow`,
  `contDiffAt_lagrangianPotentialVolumeRoot`.
- `Papers.arxiv_2407_12733.lagrangianParabolicOp`, `lagrangianGradNormSq`,
  `lagrangianParabolicOp_mul`, `lagrangianParabolicOp_mul_of_gradient_eq_zero`,
  `spatialHessianMatrix_posSemidef_of_convexOn`, `orthoCoordCLM`,
  `spatialHessianMatrix_comp_orthoCoordCLM`, `lagrangianParabolicOp_comp_orthoCoordCLM`,
  `lagrangianGradNormSq_comp_orthoCoordCLM`.
- `Papers.arxiv_2407_12733.timeFDeriv`, `coordFDeriv`,
  `lagrangianParabolicOp_partialDeriv_eq_zero_c3`, `lagrangianParabolicOp_partialDeriv_eq_zero`,
  `lagrangianParabolicOp_gradient_coord_eq_zero`,
  `lagrangianParabolicOp_partialDeriv_eq_zero_of_nhds`,
  `lagrangianParabolicOp_gradient_coord_eq_zero_of_nhds`.

## Source correspondence
Section 2 (`lines 213–231`) of `arxiv.tex`: `\label{Lu_k}`
(`lagrangianParabolicOp_partialDeriv_eq_zero`) and $V, b$ (`lagrangianVolumeElement`,
`lagrangianVolumeRoot`, `lagrangianPotentialVolumeRoot`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Set Topology TauCeti
open scoped ContDiff Gradient Matrix.Norms.Elementwise MatrixOrder RealInnerProductSpace

/-! ### Graphical Lagrangian volume element and $n$-th root -/
section VolumeElement
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Graphical Lagrangian volume element $V(M) = \sqrt{\det(I + M^{\mathsf{T}} M)}$. -/
def lagrangianVolumeElement (M : Matrix ι ι ℝ) : ℝ := Real.sqrt (graphicalLagrangianMetric M).det
/-- Definitional unfolding of `lagrangianVolumeElement`. -/
theorem lagrangianVolumeElement_def (M : Matrix ι ι ℝ) :
    lagrangianVolumeElement M = Real.sqrt (graphicalLagrangianMetric M).det := by
  rw [lagrangianVolumeElement]
/-- At the zero matrix, `lagrangianVolumeElement` equals `1`. -/
@[simp, grind =] theorem lagrangianVolumeElement_zero :
    lagrangianVolumeElement (0 : Matrix ι ι ℝ) = 1 := by simp [lagrangianVolumeElement_def]
/-- `lagrangianVolumeElement` is even: $V(-M) = V(M)$. -/
@[simp, grind =] theorem lagrangianVolumeElement_neg (M : Matrix ι ι ℝ) :
    lagrangianVolumeElement (-M) = lagrangianVolumeElement M := by
  simp [lagrangianVolumeElement_def]
/-- The volume element satisfies $1 \le V(M)$. -/
theorem one_le_lagrangianVolumeElement (M : Matrix ι ι ℝ) : 1 ≤ lagrangianVolumeElement M :=
  Real.one_le_sqrt.mpr (one_le_det_graphicalLagrangianMetric M)
/-- The volume element is strictly positive. -/
theorem lagrangianVolumeElement_pos (M : Matrix ι ι ℝ) : 0 < lagrangianVolumeElement M :=
  lt_of_lt_of_le zero_lt_one (one_le_lagrangianVolumeElement M)
/-- Squaring `lagrangianVolumeElement M` recovers `(graphicalLagrangianMetric M).det`. -/
theorem lagrangianVolumeElement_sq (M : Matrix ι ι ℝ) :
    (lagrangianVolumeElement M) ^ 2 = (graphicalLagrangianMetric M).det :=
  Real.sq_sqrt (det_graphicalLagrangianMetric_pos M).le
/-- Spectral formula for the volume element of a real Hermitian matrix $S$. -/
theorem lagrangianVolumeElement_of_isHermitian {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    lagrangianVolumeElement S = Real.sqrt (∏ i : ι, (1 + (hS.eigenvalues i) ^ 2)) := by
  rw [lagrangianVolumeElement_def, det_graphicalLagrangianMetric_of_isHermitian hS]
/-- Orthogonal conjugation equivariance of `graphicalLagrangianMetric`. -/
theorem graphicalLagrangianMetric_conj_orthogonal {U : Matrix ι ι ℝ} (hUU : U * Uᵀ = 1)
    (M : Matrix ι ι ℝ) :
    graphicalLagrangianMetric (Uᵀ * M * U) = Uᵀ * graphicalLagrangianMetric M * U := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  simp only [graphicalLagrangianMetric_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUtU]; congr 1
  calc Uᵀ * (Mᵀ * U) * (Uᵀ * M * U) = Uᵀ * Mᵀ * (U * Uᵀ) * M * U := by simp only [Matrix.mul_assoc]
    _ = Uᵀ * (Mᵀ * M) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
/-- Orthogonal conjugation equivariance of `(graphicalLagrangianMetric M)⁻¹`. -/
theorem inv_graphicalLagrangianMetric_conj_orthogonal {U : Matrix ι ι ℝ} (hUU : U * Uᵀ = 1)
    (M : Matrix ι ι ℝ) :
    (graphicalLagrangianMetric (Uᵀ * M * U))⁻¹ = Uᵀ * (graphicalLagrangianMetric M)⁻¹ * U := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  rw [graphicalLagrangianMetric_conj_orthogonal hUU]; apply Matrix.inv_eq_right_inv
  have hdet : IsUnit (graphicalLagrangianMetric M).det :=
    isUnit_iff_ne_zero.mpr (det_graphicalLagrangianMetric_pos M).ne'
  calc (Uᵀ * graphicalLagrangianMetric M * U) * (Uᵀ * (graphicalLagrangianMetric M)⁻¹ * U)
      = Uᵀ * (graphicalLagrangianMetric M * (U * Uᵀ) * (graphicalLagrangianMetric M)⁻¹) * U := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUU, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, hUtU]
/-- `lagrangianVolumeElement` is invariant under orthogonal conjugation. -/
theorem lagrangianVolumeElement_conj_orthogonal {U : Matrix ι ι ℝ} (hUU : U * Uᵀ = 1)
    (M : Matrix ι ι ℝ) : lagrangianVolumeElement (Uᵀ * M * U) = lagrangianVolumeElement M := by
  rw [lagrangianVolumeElement_def, lagrangianVolumeElement_def,
    graphicalLagrangianMetric_conj_orthogonal hUU, det_mul, det_mul, mul_right_comm, ← det_mul,
    mul_eq_one_comm.mp hUU, det_one, one_mul]
/-- The $n$-th root $b(M) = V(M)^{1/\lvert \iota \rvert}$ of the volume element. -/
def lagrangianVolumeRoot (M : Matrix ι ι ℝ) : ℝ :=
  (lagrangianVolumeElement M) ^ (1 / (Fintype.card ι : ℝ))
/-- Definitional unfolding of `lagrangianVolumeRoot`. -/
theorem lagrangianVolumeRoot_def (M : Matrix ι ι ℝ) :
    lagrangianVolumeRoot M = (lagrangianVolumeElement M) ^ (1 / (Fintype.card ι : ℝ)) := by
  rw [lagrangianVolumeRoot]
/-- At the zero matrix, `lagrangianVolumeRoot` equals `1`. -/
@[simp, grind =] theorem lagrangianVolumeRoot_zero :
    lagrangianVolumeRoot (0 : Matrix ι ι ℝ) = 1 := by simp [lagrangianVolumeRoot_def]
/-- `lagrangianVolumeRoot` is even: $b(-M) = b(M)$. -/
@[simp, grind =] theorem lagrangianVolumeRoot_neg (M : Matrix ι ι ℝ) :
    lagrangianVolumeRoot (-M) = lagrangianVolumeRoot M := by simp [lagrangianVolumeRoot_def]
/-- The volume root satisfies $1 \le b(M)$. -/
theorem one_le_lagrangianVolumeRoot (M : Matrix ι ι ℝ) : 1 ≤ lagrangianVolumeRoot M :=
  Real.one_le_rpow (one_le_lagrangianVolumeElement M) (by positivity)
/-- The volume root is strictly positive. -/
theorem lagrangianVolumeRoot_pos (M : Matrix ι ι ℝ) : 0 < lagrangianVolumeRoot M :=
  lt_of_lt_of_le zero_lt_one (one_le_lagrangianVolumeRoot M)
/-- Determinant power representation $b(M) = (\det g(M))^{1 / (2 \lvert \iota \rvert)}$. -/
theorem lagrangianVolumeRoot_eq_det_rpow (M : Matrix ι ι ℝ) : lagrangianVolumeRoot M =
    (graphicalLagrangianMetric M).det ^ (1 / (2 * (Fintype.card ι : ℝ))) := by
  rw [lagrangianVolumeRoot_def, lagrangianVolumeElement_def, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (det_graphicalLagrangianMetric_pos M).le]; congr 1; ring
/-- Absolute-determinant power representation of `lagrangianVolumeRoot`. -/
theorem lagrangianVolumeRoot_eq_abs_det_rpow (M : Matrix ι ι ℝ) : lagrangianVolumeRoot M =
    |(graphicalLagrangianMetric M).det| ^ (1 / (2 * (Fintype.card ι : ℝ))) := by
  rw [lagrangianVolumeRoot_eq_det_rpow, abs_of_pos (det_graphicalLagrangianMetric_pos M)]
/-- Spectral product identity: $b(S)^{2 \lvert \iota \rvert} = \prod_i (1 + \lambda_i(S)^2)$. -/
theorem lagrangianVolumeRoot_pow_two_mul_of_isHermitian {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    lagrangianVolumeRoot S ^ (2 * Fintype.card ι) = ∏ i : ι, (1 + (hS.eigenvalues i) ^ 2) := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard; simp
  · have hc_pos : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by positivity
    rw [lagrangianVolumeRoot_eq_det_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (det_graphicalLagrangianMetric_pos S).le,
      show 1 / (2 * (Fintype.card ι : ℝ)) * ((2 * Fintype.card ι : ℕ) : ℝ) = 1 by
        push_cast; field_simp [hc_pos.ne'],
      Real.rpow_one, det_graphicalLagrangianMetric_of_isHermitian hS]
/-- Each eigenvalue factor $1 + \lambda_i(S)^2$ is dominated by $b(S)^{2 \lvert \iota \rvert}$. -/
theorem one_add_eigenvalue_sq_le_lagrangianVolumeRoot_pow {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (i : ι) : 1 + (hS.eigenvalues i) ^ 2 ≤ lagrangianVolumeRoot S ^ (2 * Fintype.card ι) := by
  rw [lagrangianVolumeRoot_pow_two_mul_of_isHermitian hS,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + (hS.eigenvalues j) ^ 2) (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod₀ fun j _ ↦ by linarith [sq_nonneg (hS.eigenvalues j)])
/-- `lagrangianVolumeRoot` is invariant under orthogonal conjugation. -/
theorem lagrangianVolumeRoot_conj_orthogonal {U : Matrix ι ι ℝ} (hUU : U * Uᵀ = 1)
    (M : Matrix ι ι ℝ) : lagrangianVolumeRoot (Uᵀ * M * U) = lagrangianVolumeRoot M := by
  simp only [lagrangianVolumeRoot_def, lagrangianVolumeElement_conj_orthogonal hUU]
private lemma contDiff_det_graphicalLagrangianMetric :
    ContDiff ℝ ∞ (fun M : Matrix ι ι ℝ ↦ (graphicalLagrangianMetric M).det) := by
  have hg : ContDiff ℝ ∞ (graphicalLagrangianMetric : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      simp_rw [graphicalLagrangianMetric_apply]
      exact contDiff_const.add (ContDiff.sum fun k _ ↦
        (contDiff_pi.mp (contDiff_pi.mp contDiff_id k) i).mul
          (contDiff_pi.mp (contDiff_pi.mp contDiff_id k) j))
  rw [show (fun M : Matrix ι ι ℝ ↦ (graphicalLagrangianMetric M).det) =
      fun M ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : ι, graphicalLagrangianMetric M (σ i) i by ext M; simp [Matrix.det_apply']]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ contDiff_pi.mp (contDiff_pi.mp hg (σ i)) i)
/-- Global $C^\infty$ smoothness of `lagrangianVolumeElement`. -/
theorem contDiff_lagrangianVolumeElement :
    ContDiff ℝ ∞ (lagrangianVolumeElement : Matrix ι ι ℝ → ℝ) := by
  rw [show (lagrangianVolumeElement : Matrix ι ι ℝ → ℝ) =
      fun M ↦ ((graphicalLagrangianMetric M).det) ^ (1 / 2 : ℝ) by
    ext M; rw [lagrangianVolumeElement_def, Real.sqrt_eq_rpow]]
  exact contDiff_det_graphicalLagrangianMetric.rpow_const_of_ne fun M ↦
    (det_graphicalLagrangianMetric_pos M).ne'
/-- Global $C^\infty$ smoothness of `lagrangianVolumeRoot`. -/
theorem contDiff_lagrangianVolumeRoot :
    ContDiff ℝ ∞ (lagrangianVolumeRoot : Matrix ι ι ℝ → ℝ) := by
  rw [funext lagrangianVolumeRoot_eq_det_rpow]
  exact contDiff_det_graphicalLagrangianMetric.rpow_const_of_ne fun M ↦
    (det_graphicalLagrangianMetric_pos M).ne'
end VolumeElement
section PotentialVolumeRoot
variable {n : ℕ}
/-- The volume root $b(t, x) = (\sqrt{\det g(D^2_x u(t, x))})^{1/n}$ attached to $u$. -/
def lagrangianPotentialVolumeRoot (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lagrangianVolumeRoot (TauCeti.PDE.spatialHessianMatrix u t x)
/-- Definitional unfolding of `lagrangianPotentialVolumeRoot`. -/
theorem lagrangianPotentialVolumeRoot_def (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lagrangianPotentialVolumeRoot u t x =
      lagrangianVolumeRoot (TauCeti.PDE.spatialHessianMatrix u t x) := by
  rw [lagrangianPotentialVolumeRoot]
/-- For the zero potential, `lagrangianPotentialVolumeRoot` is identically `1`. -/
@[simp, grind =] theorem lagrangianPotentialVolumeRoot_zero (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianPotentialVolumeRoot (0 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) t x = 1 := by
  have h0 : TauCeti.PDE.spatialHessianMatrix (0 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) t x = 0 := by
    ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]
  rw [lagrangianPotentialVolumeRoot_def, h0, lagrangianVolumeRoot_zero]
/-- `lagrangianPotentialVolumeRoot u t x` is always at least `1`. -/
theorem one_le_lagrangianPotentialVolumeRoot (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ lagrangianPotentialVolumeRoot u t x :=
  one_le_lagrangianVolumeRoot _
/-- `lagrangianPotentialVolumeRoot u t x` is always strictly positive. -/
theorem lagrangianPotentialVolumeRoot_pos (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 < lagrangianPotentialVolumeRoot u t x :=
  lagrangianVolumeRoot_pos _
/-- Absolute-determinant power formula for `lagrangianPotentialVolumeRoot`. -/
theorem lagrangianPotentialVolumeRoot_eq_abs_det_rpow
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lagrangianPotentialVolumeRoot u s y =
      |(graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u s y)).det| ^
        (1 / (2 * (n : ℝ))) := by
  rw [lagrangianPotentialVolumeRoot_def, lagrangianVolumeRoot_eq_abs_det_rpow, Fintype.card_fin]
end PotentialVolumeRoot
/-! ### Linearized parabolic operator $L$, gradient norm, and convexity bridge -/
section ParabolicOperator
variable {n : ℕ}
/-- Linearized parabolic operator $L_u f = \partial_t f - \mathrm{tr}(g(D^2_x u)^{-1} D^2_x f)$. -/
def lagrangianParabolicOp (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s ↦ f s x) t -
    ((graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ *
      TauCeti.PDE.spatialHessianMatrix f t x).trace
/-- Definitional unfolding of `lagrangianParabolicOp`. -/
theorem lagrangianParabolicOp_def (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lagrangianParabolicOp u f t x = deriv (fun s ↦ f s x) t -
      ((graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ *
        TauCeti.PDE.spatialHessianMatrix f t x).trace := by rw [lagrangianParabolicOp]
/-- `lagrangianParabolicOp` vanishes on the zero test function. -/
@[simp, grind =] theorem lagrangianParabolicOp_zero (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : lagrangianParabolicOp u 0 t x = 0 := by
  have h0 : TauCeti.PDE.spatialHessianMatrix (0 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) t x = 0 := by
    ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]
  simp [lagrangianParabolicOp_def, h0]
/-- Entrywise sum expansion of `lagrangianParabolicOp`. -/
theorem lagrangianParabolicOp_eq_sub_sum (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lagrangianParabolicOp u f t x =
      deriv (fun s ↦ f s x) t - ∑ i : Fin n, ∑ j : Fin n,
        (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ i j *
          TauCeti.PDE.spatialHessianMatrix f t x i j := by
  rw [lagrangianParabolicOp_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [(isSymm_inv_graphicalLagrangianMetric _).apply j i]
/-- Metric gradient squared norm $\lvert \nabla_g f \rvert^2$. -/
def lagrangianGradNormSq (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := TauCeti.PDE.quadForm
  (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ (gradient (f t) x)
/-- Definitional unfolding of `lagrangianGradNormSq`. -/
theorem lagrangianGradNormSq_def (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lagrangianGradNormSq u f t x = TauCeti.PDE.quadForm
      (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹
      (gradient (f t) x) := by rw [lagrangianGradNormSq]
/-- `lagrangianGradNormSq` vanishes on the zero test function. -/
@[simp, grind =] theorem lagrangianGradNormSq_zero (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : lagrangianGradNormSq u 0 t x = 0 := by
  simp [lagrangianGradNormSq_def, TauCeti.PDE.quadForm_eq, gradient]
/-- Coordinate sum expansion of `lagrangianGradNormSq`. -/
theorem lagrangianGradNormSq_eq_sum (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lagrangianGradNormSq u f t x = ∑ i : Fin n, ∑ j : Fin n,
      (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ i j *
        gradient (f t) x i * gradient (f t) x j := by
  rw [lagrangianGradNormSq_def, TauCeti.PDE.quadForm_eq]
/-- `lagrangianGradNormSq` is always nonnegative. -/
theorem lagrangianGradNormSq_nonneg (u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lagrangianGradNormSq u f t x := by
  rw [lagrangianGradNormSq_eq_sum]
  have hpsd := (posSemidef_inv_graphicalLagrangianMetric
    (TauCeti.PDE.spatialHessianMatrix u t x)).dotProduct_mulVec_nonneg (gradient (f t) x).ofLp
  simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc,
    mul_left_comm ((gradient (f t) x).ofLp _)] using hpsd
/-- Evaluating `fderiv ℝ g y` on `EuclideanSpace.single k 1` equals `gradient g y k`. -/
theorem fderiv_single_eq_gradient_apply (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    fderiv ℝ g y (EuclideanSpace.single k 1) = gradient g y k := by
  have hinner : inner ℝ (gradient g y) (EuclideanSpace.single k (1 : ℝ)) =
      fderiv ℝ g y (EuclideanSpace.single k 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using
    hinner.symm

/-- If `u t` is convex on a neighborhood `s ∈ 𝓝 x` and $C^2$ at `x`, then its spatial Hessian
matrix `TauCeti.PDE.spatialHessianMatrix u t x` is positive semidefinite. -/
theorem spatialHessianMatrix_posSemidef_of_convexOn {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ s (u t)) (hs : s ∈ 𝓝 x) (hu : ContDiffAt ℝ 2 (u t) x) :
    (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef := by
  let E := EuclideanSpace ℝ (Fin n)
  let iso : (E →L[ℝ] ℝ) ≃L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (u t)) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hgrad_eq : gradient (u t) = ⇑iso ∘ fderiv ℝ (u t) := funext fun y ↦ by rw [gradient]; rfl
  have hH : HasFDerivAt (gradient (u t)) ((iso : (E →L[ℝ] ℝ) →L[ℝ] E).comp
      (fderiv ℝ (fderiv ℝ (u t)) x)) x := by
    rw [hgrad_eq]; exact iso.hasFDerivAt.comp x hfd2.hasFDerivAt
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u t) y :=
    (hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun _ hy ↦
      hy.differentiableAt (by decide)
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient hs hd hH
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (TauCeti.PDE.spatialHessianMatrix_isSymm hu),
    fun w ↦ ?_⟩
  let v : E := ∑ i : Fin n, w i • EuclideanSpace.single i 1
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ (u t)) x v v := by
    have hv := hpos.inner_nonneg_left v
    change 0 ≤ inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ (u t)) x v)) v at hv
    rwa [InnerProductSpace.toDual_symm_apply] at hv
  have hexp : fderiv ℝ (fderiv ℝ (u t)) x v v =
      star w ⬝ᵥ (TauCeti.PDE.spatialHessianMatrix u t x).mulVec w := by
    simp only [v, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, star_trivial, dotProduct,
      Matrix.mulVec, TauCeti.PDE.spatialHessianMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [← hexp]
private lemma spatialHessianMatrix_mul_apply {η b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη : ContDiffAt ℝ 2 (η t) x) (hb : ContDiffAt ℝ 2 (b t) x)
    (i j : Fin n) : TauCeti.PDE.spatialHessianMatrix (fun s y ↦ η s y * b s y) t x i j =
      TauCeti.PDE.spatialHessianMatrix η t x i j * b t x +
        gradient (η t) x i * gradient (b t) x j + gradient (η t) x j * gradient (b t) x i +
        η t x * TauCeti.PDE.spatialHessianMatrix b t x i j := by
  rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply,
    TauCeti.PDE.spatialHessianMatrix_apply]
  have hf_eq : fderiv ℝ (fun y ↦ η t y * b t y) =ᶠ[𝓝 x]
      fun y ↦ b t y • fderiv ℝ (η t) y + η t y • fderiv ℝ (b t) y := by
    filter_upwards [hη.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞),
      hb.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with y hηy hby
    have hmul : HasFDerivAt (fun z ↦ η t z * b t z)
        (η t y • fderiv ℝ (b t) y + b t y • fderiv ℝ (η t) y) y :=
      (hηy.differentiableAt (by decide)).hasFDerivAt.mul
        (hby.differentiableAt (by decide)).hasFDerivAt
    rw [hmul.fderiv, add_comm]
  have hprod1 : HasFDerivAt (fun y ↦ b t y • fderiv ℝ (η t) y)
      (b t x • fderiv ℝ (fderiv ℝ (η t)) x + (fderiv ℝ (b t) x).smulRight (fderiv ℝ (η t) x)) x :=
    (hb.differentiableAt (by decide)).hasFDerivAt.smul
      ((hη.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hprod2 : HasFDerivAt (fun y ↦ η t y • fderiv ℝ (b t) y)
      (η t x • fderiv ℝ (fderiv ℝ (b t)) x + (fderiv ℝ (η t) x).smulRight (fderiv ℝ (b t) x)) x :=
    (hη.differentiableAt (by decide)).hasFDerivAt.smul
      ((hb.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  rw [((hprod1.add hprod2).congr_of_eventuallyEq hf_eq).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    fderiv_single_eq_gradient_apply]; ring
/-- Product rule for `lagrangianParabolicOp`:
$L_u(\eta b) = (L_u \eta) b + \eta (L_u b) - 2 \sum_{i,j} g^{ij} (\nabla \eta)_i (\nabla b)_j$. -/
theorem lagrangianParabolicOp_mul {u η b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hη_t : DifferentiableAt ℝ (fun s ↦ η s x) t) (hb_t : DifferentiableAt ℝ (fun s ↦ b s x) t)
    (hη_x : ContDiffAt ℝ 2 (η t) x) (hb_x : ContDiffAt ℝ 2 (b t) x) :
    lagrangianParabolicOp u (fun s y ↦ η s y * b s y) t x =
      lagrangianParabolicOp u η t x * b t x + η t x * lagrangianParabolicOp u b t x -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ i j *
            gradient (η t) x i * gradient (b t) x j := by
  let A := (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹
  have hA : A.IsSymm := isSymm_inv_graphicalLagrangianMetric _
  rw [lagrangianParabolicOp_eq_sub_sum, lagrangianParabolicOp_eq_sub_sum,
    lagrangianParabolicOp_eq_sub_sum]
  have hdt : deriv (fun s ↦ η s x * b s x) t =
      deriv (fun s ↦ η s x) t * b t x + η t x * deriv (fun s ↦ b s x) t :=
    (hη_t.hasDerivAt.mul hb_t.hasDerivAt).deriv
  have hswap : (∑ i : Fin n, ∑ j : Fin n, A i j * (gradient (η t) x j * gradient (b t) x i)) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * gradient (η t) x i * gradient (b t) x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply i j]; ring
  have hhess : (∑ i : Fin n, ∑ j : Fin n,
      A i j * TauCeti.PDE.spatialHessianMatrix (fun s y ↦ η s y * b s y) t x i j) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * TauCeti.PDE.spatialHessianMatrix η t x i j) * b t x +
      2 * (∑ i : Fin n, ∑ j : Fin n, A i j * gradient (η t) x i * gradient (b t) x j) +
      η t x * (∑ i : Fin n, ∑ j : Fin n, A i j * TauCeti.PDE.spatialHessianMatrix b t x i j) := by
    simp_rw [spatialHessianMatrix_mul_apply hη_x hb_x,
      show ∀ i j : Fin n, A i j * (TauCeti.PDE.spatialHessianMatrix η t x i j * b t x +
          gradient (η t) x i * gradient (b t) x j + gradient (η t) x j * gradient (b t) x i +
          η t x * TauCeti.PDE.spatialHessianMatrix b t x i j) =
        A i j * TauCeti.PDE.spatialHessianMatrix η t x i j * b t x +
          A i j * gradient (η t) x i * gradient (b t) x j +
          A i j * (gradient (η t) x j * gradient (b t) x i) +
          η t x * (A i j * TauCeti.PDE.spatialHessianMatrix b t x i j) from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hswap]; ring
  change deriv (fun s ↦ η s x * b s x) t - (∑ i : Fin n, ∑ j : Fin n,
    A i j * TauCeti.PDE.spatialHessianMatrix (fun s y ↦ η s y * b s y) t x i j) = _
  rw [hdt, hhess]; ring
/-- Critical-point product identity: if $\nabla(\eta b)(t, x) = 0$ and $b(t, x) \ne 0$, then
$L_u(\eta b) = (L_u \eta)\, b + \eta (L_u b + 2 \lvert \nabla_g b \rvert^2 / b)$. -/
theorem lagrangianParabolicOp_mul_of_gradient_eq_zero {u η b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hη_t : DifferentiableAt ℝ (fun s ↦ η s x) t) (hb_t : DifferentiableAt ℝ (fun s ↦ b s x) t)
    (hη_x : ContDiffAt ℝ 2 (η t) x) (hb_x : ContDiffAt ℝ 2 (b t) x)
    (hgrad : gradient (fun y ↦ η t y * b t y) x = 0) (hb_ne : b t x ≠ 0) :
    lagrangianParabolicOp u (fun s y ↦ η s y * b s y) t x = lagrangianParabolicOp u η t x * b t x +
      η t x * (lagrangianParabolicOp u b t x + 2 * lagrangianGradNormSq u b t x / b t x) := by
  have hgrad_coord : ∀ i : Fin n,
      gradient (η t) x i = -(η t x / b t x) * gradient (b t) x i := fun i ↦ by
    have h0 : fderiv ℝ (fun y ↦ η t y * b t y) x (EuclideanSpace.single i 1) = 0 := by
      rw [fderiv_single_eq_gradient_apply, hgrad]; rfl
    have hmul : HasFDerivAt (fun y ↦ η t y * b t y)
        (η t x • fderiv ℝ (b t) x + b t x • fderiv ℝ (η t) x) x :=
      (hη_x.differentiableAt (by decide)).hasFDerivAt.mul
        (hb_x.differentiableAt (by decide)).hasFDerivAt
    rw [hmul.fderiv] at h0
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_single_eq_gradient_apply] at h0
    field_simp [hb_ne]; linarith
  rw [lagrangianParabolicOp_mul hη_t hb_t hη_x hb_x, lagrangianGradNormSq_eq_sum]
  have hcross : (∑ i : Fin n, ∑ j : Fin n,
      (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ i j *
        gradient (η t) x i * gradient (b t) x j) = -(η t x / b t x) * ∑ i : Fin n, ∑ j : Fin n,
          (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹ i j *
            gradient (b t) x i * gradient (b t) x j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_coord i]; ring
  rw [hcross]; field_simp [hb_ne]; ring
/-- `lagrangianHessianAngle` is invariant under orthogonal conjugation. -/
theorem lagrangianHessianAngle_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hUU : U * Uᵀ = 1) (M : Matrix ι ι ℝ) :
    lagrangianHessianAngle (Uᵀ * M * U) = lagrangianHessianAngle M := by
  have hsym : TauCeti.PDE.coefficientSymmetricPart (Uᵀ * M * U) =
      Uᵀ * TauCeti.PDE.coefficientSymmetricPart M * U := by
    have h1 : ∀ A : Matrix ι ι ℝ,
        TauCeti.PDE.coefficientSymmetricPart A = (1 / 2 : ℝ) • (A + Aᵀ) := fun A ↦ by
      ext i j; simp [TauCeti.PDE.coefficientSymmetricPart_apply]; ring
    rw [h1, h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  rw [lagrangianHessianAngle_eq_integral, lagrangianHessianAngle_eq_integral, hsym]
  congr 1; ext s; set S := TauCeti.PDE.coefficientSymmetricPart M
  have hS : S.IsSymm := TauCeti.PDE.coefficientSymmetricPart_isSymm M
  have hUSU : (Uᵀ * S * U).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.eq, Matrix.mul_assoc]
  rw [← graphicalLagrangianMetric_smul_eq_one_add_sq hUSU s,
    ← graphicalLagrangianMetric_smul_eq_one_add_sq hS s,
    show s • (Uᵀ * S * U) = Uᵀ * (s • S) * U by simp,
    inv_graphicalLagrangianMetric_conj_orthogonal hUU (s • S)]
  calc (Uᵀ * (graphicalLagrangianMetric (s • S))⁻¹ * U * (Uᵀ * S * U)).trace
      = (Uᵀ * ((graphicalLagrangianMetric (s • S))⁻¹ * (U * Uᵀ) * S) * U).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((graphicalLagrangianMetric (s • S))⁻¹ * S).trace := by
          rw [hUU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
/-- Continuous linear map on `EuclideanSpace ℝ (Fin n)` induced by a matrix `U`. -/
def orthoCoordCLM (U : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap
  { toFun := fun y ↦ WithLp.toLp 2 (U.mulVec y.ofLp)
    map_add' := fun a b ↦ by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun c a ↦ by ext i; simp [Matrix.mulVec_smul] }
/-- Definitional evaluation of `orthoCoordCLM`. -/
theorem orthoCoordCLM_def (U : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    orthoCoordCLM U y = WithLp.toLp 2 (U.mulVec y.ofLp) := by rw [orthoCoordCLM]; rfl
private lemma orthoCoordCLM_single (U : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    orthoCoordCLM U (EuclideanSpace.single j 1) =
      ∑ p : Fin n, U p j • EuclideanSpace.single p 1 := by
  ext i; simp [orthoCoordCLM_def, Finset.sum_apply, Pi.single_apply]
/-- Spatial Hessian equivariance under affine coordinate change `w ↦ x + orthoCoordCLM U w`. -/
theorem spatialHessianMatrix_comp_orthoCoordCLM {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (U : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hf : ContDiffAt ℝ 2 (f s) (x + orthoCoordCLM U y)) :
    TauCeti.PDE.spatialHessianMatrix (fun τ w ↦ f τ (x + orthoCoordCLM U w)) s y =
      Uᵀ * TauCeti.PDE.spatialHessianMatrix f s (x + orthoCoordCLM U y) * U := by
  let Q := orthoCoordCLM U
  have haff_cd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ x + Q w) :=
    contDiff_const.add Q.contDiff
  have haff_fd : ∀ w, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ x + Q z) Q w := fun w ↦ by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x w).add (Q.hasFDerivAt (x := w)); rwa [zero_add] at h
  have hf1 : fderiv ℝ (fun w ↦ f s (x + Q w)) =ᶠ[𝓝 y]
      fun w ↦ (fderiv ℝ (f s) (x + Q w)).comp Q := by
    filter_upwards [haff_cd.continuous.continuousAt.eventually
      (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with w hw
    exact ((hw.differentiableAt (by decide)).hasFDerivAt.comp w (haff_fd w)).fderiv
  have hfd2 := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let precompQ :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ |>.flip Q
  have h2eq : fderiv ℝ (fderiv ℝ (fun w ↦ f s (x + Q w))) y =
      precompQ.comp ((fderiv ℝ (fderiv ℝ (f s)) (x + Q y)).comp Q) :=
    ((precompQ.hasFDerivAt.comp y (hfd2.hasFDerivAt.comp y (haff_fd y))).congr_of_eventuallyEq
      hf1).fderiv
  ext i j; rw [TauCeti.PDE.spatialHessianMatrix_apply, h2eq]
  simp only [precompQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  change fderiv ℝ (fderiv ℝ (f s)) (x + Q y) (Q (EuclideanSpace.single i 1))
      (Q (EuclideanSpace.single j 1)) = _
  rw [orthoCoordCLM_single U i, orthoCoordCLM_single U j]; dsimp only [Q]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, TauCeti.PDE.spatialHessianMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma gradient_comp_orthoCoordCLM {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (U : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f (x + orthoCoordCLM U y)) (k : Fin n) :
    gradient (fun w ↦ f (x + orthoCoordCLM U w)) y k =
      ∑ p : Fin n, U p k * gradient f (x + orthoCoordCLM U y) p := by
  let Q := orthoCoordCLM U
  have haff_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ x + Q z) Q y := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x y).add (Q.hasFDerivAt (x := y)); rwa [zero_add] at h
  have hcomp : HasFDerivAt (fun w ↦ f (x + Q w)) ((fderiv ℝ f (x + Q y)).comp Q) y :=
    hf.hasFDerivAt.comp y haff_fd
  rw [← fderiv_single_eq_gradient_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (x + Q y) (Q (EuclideanSpace.single k 1)) = _
  rw [orthoCoordCLM_single U k, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, smul_eq_mul, fderiv_single_eq_gradient_apply]
/-- Orthogonal coordinate invariance of `lagrangianParabolicOp` at the rotated origin. -/
theorem lagrangianParabolicOp_comp_orthoCoordCLM {u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hUU : U * Uᵀ = 1) {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 (u t) x) (hf : ContDiffAt ℝ 2 (f t) x) :
    lagrangianParabolicOp (fun s y ↦ u s (x + orthoCoordCLM U y))
        (fun s y ↦ f s (x + orthoCoordCLM U y)) t 0 = lagrangianParabolicOp u f t x := by
  have hQ0 : x + orthoCoordCLM U 0 = x := by simp [map_zero]
  rw [lagrangianParabolicOp_def, lagrangianParabolicOp_def,
    spatialHessianMatrix_comp_orthoCoordCLM U x t 0 (by rwa [hQ0]),
    spatialHessianMatrix_comp_orthoCoordCLM U x t 0 (by rwa [hQ0]), hQ0,
    inv_graphicalLagrangianMetric_conj_orthogonal hUU]; congr 1
  set A := (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹
  set B := TauCeti.PDE.spatialHessianMatrix f t x
  calc (Uᵀ * A * U * (Uᵀ * B * U)).trace = (Uᵀ * (A * (U * Uᵀ) * B) * U).trace := by
          simp only [Matrix.mul_assoc]
    _ = (A * B).trace := by
          rw [hUU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
/-- Orthogonal coordinate invariance of `lagrangianGradNormSq` at the rotated origin. -/
theorem lagrangianGradNormSq_comp_orthoCoordCLM {u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hUU : U * Uᵀ = 1) {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 (u t) x) (hf : DifferentiableAt ℝ (f t) x) :
    lagrangianGradNormSq (fun s y ↦ u s (x + orthoCoordCLM U y))
        (fun s y ↦ f s (x + orthoCoordCLM U y)) t 0 = lagrangianGradNormSq u f t x := by
  have hQ0 : x + orthoCoordCLM U 0 = x := by simp [map_zero]
  rw [lagrangianGradNormSq_eq_sum, lagrangianGradNormSq_eq_sum,
    spatialHessianMatrix_comp_orthoCoordCLM U x t 0 (by rwa [hQ0]), hQ0,
    inv_graphicalLagrangianMetric_conj_orthogonal hUU]
  set A := (graphicalLagrangianMetric (TauCeti.PDE.spatialHessianMatrix u t x))⁻¹
  set w := (gradient (f t) x).ofLp
  have hgrad : ∀ k : Fin n, gradient (fun y ↦ f t (x + orthoCoordCLM U y)) 0 k =
      (Uᵀ.mulVec w) k := fun k ↦ by
    rw [gradient_comp_orthoCoordCLM U x 0 (by rwa [hQ0]) k, hQ0]
    simp [w, Matrix.mulVec, dotProduct]
  have hq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      (∑ i, ∑ j, M i j * v i * v j) = dotProduct v (M.mulVec v) := fun M v ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hgrad]; rw [hq (Uᵀ * A * U) (Uᵀ.mulVec w), hq A w]
  calc dotProduct (Uᵀ.mulVec w) ((Uᵀ * A * U).mulVec (Uᵀ.mulVec w))
      = dotProduct (Uᵀ.mulVec w) (Uᵀ.mulVec ((A * (U * Uᵀ)).mulVec w)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (U.mulVec (Uᵀ.mulVec w)) (A.mulVec w) := by
          rw [hUU, Matrix.mul_one, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = dotProduct w (A.mulVec w) := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
end ParabolicOperator
/-! ### Smooth partial derivative calculus and linearized flow of $u_k$ -/
section PartialCalculusAndLinearizedDeriv
variable {n : ℕ}
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private lemma fderiv_apply_const_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E → E →L[ℝ] F} {x : E}
    (hL : DifferentiableAt ℝ L x) (v w : E) : fderiv ℝ (fun y ↦ L y v) x w = fderiv ℝ L x w v := by
  have hcomp : HasFDerivAt (fun y ↦ L y v) ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ L x))
      x := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hL.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    congrArg (fun T : E →L[ℝ] F ↦ T w) hcomp.fderiv
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Partial Fréchet derivative in the time direction `(1, 0)` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
def timeFDeriv (f : ℝ × EuclideanSpace ℝ (Fin n) → E) (p : ℝ × EuclideanSpace ℝ (Fin n)) : E :=
  fderiv ℝ f p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
/-- Definitional evaluation of `timeFDeriv`. -/
theorem timeFDeriv_def (f : ℝ × EuclideanSpace ℝ (Fin n) → E)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    timeFDeriv f p = fderiv ℝ f p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by rw [timeFDeriv]
/-- Partial Fréchet derivative along the `k`-th spatial basis vector. -/
def coordFDeriv (k : Fin n) (f : ℝ × EuclideanSpace ℝ (Fin n) → E)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : E :=
  fderiv ℝ f p ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))
/-- Definitional evaluation of `coordFDeriv`. -/
theorem coordFDeriv_def (k : Fin n) (f : ℝ × EuclideanSpace ℝ (Fin n) → E)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    coordFDeriv k f p = fderiv ℝ f p ((0 : ℝ), EuclideanSpace.single k (1 : ℝ)) := by
  rw [coordFDeriv]
/-- Local congruence for `timeFDeriv`. -/
theorem timeFDeriv_congr {f g : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 p] g) : timeFDeriv f p = timeFDeriv g p := by
  rw [timeFDeriv_def, timeFDeriv_def, h.fderiv_eq]
/-- Local congruence for `coordFDeriv`. -/
theorem coordFDeriv_congr {f g : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (k : Fin n) (h : f =ᶠ[𝓝 p] g) :
    coordFDeriv k f p = coordFDeriv k g p := by rw [coordFDeriv_def, coordFDeriv_def, h.fderiv_eq]
/-- Smoothness of `timeFDeriv f` at `p` from smoothness of `f`. -/
theorem contDiffAt_timeFDeriv {m n' : WithTop ℕ∞} {f : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ n' f p) (hm : m + 1 ≤ n') :
    ContDiffAt ℝ m (timeFDeriv f) p :=
  (hf.fderiv_right (m := m) hm).clm_apply contDiffAt_const
/-- Smoothness of `coordFDeriv k f` at `p` from smoothness of `f`. -/
theorem contDiffAt_coordFDeriv {m n' : WithTop ℕ∞} {f : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ n' f p) (hm : m + 1 ≤ n') (k : Fin n) :
    ContDiffAt ℝ m (coordFDeriv k f) p :=
  (hf.fderiv_right (m := m) hm).clm_apply contDiffAt_const
private lemma dir_comm {f : ℝ × Euc n → E} {p : ℝ × Euc n} (hf : ContDiffAt ℝ 2 f p)
    (v w : ℝ × Euc n) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q w) p v = fderiv ℝ (fun q ↦ fderiv ℝ f q v) p w := by
  have hfd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [fderiv_apply_const_eq hfd w v, fderiv_apply_const_eq hfd v w]
  exact hf.isSymmSndFDerivAt (by simp) v w
/-- Symmetry of mixed time and spatial partial derivatives under $C^2$ regularity. -/
theorem timeFDeriv_coordFDeriv_comm {f : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f p) (k : Fin n) :
    timeFDeriv (coordFDeriv k f) p = coordFDeriv k (timeFDeriv f) p :=
  dir_comm hf ((1 : ℝ), (0 : Euc n)) ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))
/-- Symmetry of mixed spatial partial derivatives under $C^2$ regularity. -/
theorem coordFDeriv_comm {f : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    coordFDeriv i (coordFDeriv j f) p = coordFDeriv j (coordFDeriv i f) p :=
  dir_comm hf ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
/-- One-variable time derivative along `s ↦ f (s, p.2)` equals `timeFDeriv f p`. -/
theorem hasDerivAt_timeFDeriv {f : ℝ × EuclideanSpace ℝ (Fin n) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s ↦ f (s, p.2)) (timeFDeriv f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
end
/-- Symmetry in the last two indices of iterated third spatial partial derivatives. -/
theorem coordFDeriv_sym23 {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f p) (i j k : Fin n) :
    coordFDeriv i (coordFDeriv j (coordFDeriv k f)) p =
      coordFDeriv i (coordFDeriv k (coordFDeriv j f)) p :=
  coordFDeriv_congr i (by filter_upwards [hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)]
                            with q hq; exact coordFDeriv_comm hq j k)
/-- Time `deriv` of `u` at `p` equals `timeFDeriv (Function.uncurry u) p`. -/
theorem deriv_time_eq_timeFDeriv {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ (Function.uncurry u) p) :
    deriv (fun s ↦ u s p.2) p.1 = timeFDeriv (Function.uncurry u) p :=
  (hasDerivAt_timeFDeriv hu).deriv
/-- Spatial coordinate directional derivative of `u p.1` equals `coordFDeriv k` of `uncurry u`. -/
theorem fderiv_space_eq_coordFDeriv {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ (Function.uncurry u) p)
    (k : Fin n) :
    fderiv ℝ (u p.1) p.2 (EuclideanSpace.single k 1) = coordFDeriv k (Function.uncurry u) p := by
  have hcomp := hu.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  have hfeq : (Function.uncurry u ∘ fun y : Euc n ↦ (p.1, id y)) = u p.1 := funext fun _ ↦ rfl
  rw [hfeq] at hcomp
  simpa only [coordFDeriv_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hcomp.fderiv
private lemma coordFDeriv_eq_fderiv_slice {g : ℝ × Euc n → ℝ} {t : ℝ} {x : Euc n}
    (hg : DifferentiableAt ℝ g (t, x)) (k : Fin n) :
    coordFDeriv k g (t, x) = fderiv ℝ (fun y ↦ g (t, y)) x (EuclideanSpace.single k 1) := by
  have heq : Function.uncurry (fun s y ↦ g (s, y)) = g := funext fun ⟨_, _⟩ ↦ rfl
  simpa only [heq] using (fderiv_space_eq_coordFDeriv (u := fun s y ↦ g (s, y)) (p := (t, x))
    (by simpa only [heq] using hg) k).symm
/-- Entries of `spatialHessianMatrix u` equal iterated `coordFDeriv` of `Function.uncurry u`. -/
theorem spatialHessianMatrix_eq_coordFDeriv {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 (Function.uncurry u) p)
    (i j : Fin n) : TauCeti.PDE.spatialHessianMatrix u p.1 p.2 i j =
      coordFDeriv i (coordFDeriv j (Function.uncurry u)) p := by
  rw [TauCeti.PDE.spatialHessianMatrix_apply]
  have hev : (fun y ↦ fderiv ℝ (u p.1) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 p.2]
      fun y ↦ coordFDeriv j (Function.uncurry u) (p.1, y) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with y hy
    exact fderiv_space_eq_coordFDeriv (hy.differentiableAt (by decide)) j
  have hfd_slice : DifferentiableAt ℝ (fderiv ℝ (u p.1)) p.2 :=
    ((hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := 1)
      (by decide)).differentiableAt one_ne_zero
  rw [← fderiv_apply_const_eq hfd_slice (EuclideanSpace.single j 1) (EuclideanSpace.single i 1),
    hev.fderiv_eq]
  exact fderiv_space_eq_coordFDeriv (u := fun s y ↦ coordFDeriv j (Function.uncurry u) (s, y))
    ((contDiffAt_coordFDeriv (m := 1) hu (by decide) j).differentiableAt one_ne_zero) i
private lemma contDiffAt_spatialHessianMatrix_nat {m : ℕ} {u : ℝ → Euc n → ℝ} {p : ℝ × Euc n}
    (hu : ContDiffAt ℝ (m + 2 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ (m : ℕ) (fun q : ℝ × Euc n ↦ TauCeti.PDE.spatialHessianMatrix u q.1 q.2) p := by
  have hu2 : ContDiffAt ℝ 2 (Function.uncurry u) p := hu.of_le (by norm_cast; omega)
  have hev : (fun q : ℝ × Euc n ↦ TauCeti.PDE.spatialHessianMatrix u q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ Matrix.of fun i j ↦ coordFDeriv i (coordFDeriv j (Function.uncurry u)) q := by
    filter_upwards [hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with q hq
    ext i j; exact spatialHessianMatrix_eq_coordFDeriv hq i j
  exact (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    contDiffAt_coordFDeriv (m := (m : ℕ))
      (contDiffAt_coordFDeriv (m := (m + 1 : ℕ)) hu (by norm_cast) j) (by norm_cast)
      i).congr_of_eventuallyEq hev
/-- Smoothness of `lagrangianPotentialVolumeRoot u` at `(t, x)` from smoothness of `uncurry u`. -/
theorem contDiffAt_lagrangianPotentialVolumeRoot {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (lagrangianPotentialVolumeRoot u)) (t, x) :=
  (contDiff_lagrangianVolumeRoot.contDiffAt).comp (t, x)
    (contDiffAt_infty.mpr fun m ↦ contDiffAt_spatialHessianMatrix_nat (m := m) (hu.of_le (by simp)))
/-- Under $C^3$ regularity at `(t, x)` and the potential LMCF equation near `x` at fixed time `t`,
every spatial partial derivative $u_k$ satisfies $L_u u_k(t, x) = 0$. -/
theorem lagrangianParabolicOp_partialDeriv_eq_zero_c3 {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ 3 (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀) (k : Fin n) :
    lagrangianParabolicOp u (fun s y ↦ fderiv ℝ (u s) y (EuclideanSpace.single k 1)) t x = 0 := by
  let f := Function.uncurry u
  let u_k : ℝ → Euc n → ℝ := fun s y ↦ fderiv ℝ (u s) y (EuclideanSpace.single k 1)
  let H : ℝ × Euc n → Mat n := fun q ↦ TauCeti.PDE.spatialHessianMatrix u q.1 q.2
  have hu2 : ContDiffAt ℝ 2 f (t, x) := hu_sm.of_le (by decide)
  have hH_cd : ContDiffAt ℝ 1 H (t, x) := contDiffAt_spatialHessianMatrix_nat (m := 1) hu_sm
  have hH_symm : (H (t, x)).IsSymm :=
    TauCeti.PDE.spatialHessianMatrix_isSymm (hu2.comp x (contDiffAt_const.prodMk contDiffAt_id))
  have hev_uk : Function.uncurry u_k =ᶠ[𝓝 (t, x)] coordFDeriv k f := by
    filter_upwards [hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with q hq
    exact fderiv_space_eq_coordFDeriv (hq.differentiableAt (by decide)) k
  have huk_cd : ContDiffAt ℝ 2 (Function.uncurry u_k) (t, x) :=
    (contDiffAt_coordFDeriv (m := 2) hu_sm (by decide) k).congr_of_eventuallyEq hev_uk
  have hlhs : deriv (fun s ↦ u_k s x) t = coordFDeriv k (timeFDeriv f) (t, x) := by
    rw [deriv_time_eq_timeFDeriv (huk_cd.differentiableAt (by decide)), timeFDeriv_congr hev_uk,
      timeFDeriv_coordFDeriv_comm hu2 k]
  have hdt_diff : DifferentiableAt ℝ (timeFDeriv f) (t, x) :=
    (contDiffAt_timeFDeriv (m := 1) hu2 (by decide)).differentiableAt one_ne_zero
  have hev_slice : (fun y ↦ timeFDeriv f (t, y)) =ᶠ[𝓝 x]
      fun y ↦ lagrangianHessianAngle (H (t, y)) - Θ₀ := by
    filter_upwards [hu_pde, (continuousAt_const.prodMk continuousAt_id).eventually
      (hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with y hy_pde hy_sm
    rw [← deriv_time_eq_timeFDeriv (p := (t, y)) (hy_sm.differentiableAt (by decide)), hy_pde]
  have hH_deriv : HasFDerivAt (fun q ↦ lagrangianHessianAngle (H q) - Θ₀)
      ((fderiv ℝ lagrangianHessianAngle (H (t, x))).comp (fderiv ℝ H (t, x))) (t, x) :=
    ((differentiable_lagrangianHessianAngle (H (t, x))).hasFDerivAt.sub_const Θ₀).comp (t, x)
      (hH_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hdxH : coordFDeriv k H (t, x) = TauCeti.PDE.spatialHessianMatrix u_k t x := by
    ext i j
    have hentry : (coordFDeriv k H (t, x)) i j = coordFDeriv k (fun q ↦ H q i j) (t, x) := by
      let ev : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hcomp := ev.hasFDerivAt.comp (t, x) (hH_cd.differentiableAt one_ne_zero).hasFDerivAt
      exact (congrArg (fun L : (ℝ × Euc n) →L[ℝ] ℝ ↦ L ((0 : ℝ), EuclideanSpace.single k 1))
        hcomp.fderiv).symm
    have hev_Hij : (fun q ↦ H q i j) =ᶠ[𝓝 (t, x)] coordFDeriv i (coordFDeriv j f) := by
      filter_upwards [hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with q hq
      exact spatialHessianMatrix_eq_coordFDeriv hq i j
    have hev_juk : coordFDeriv j (Function.uncurry u_k) =ᶠ[𝓝 (t, x)]
        coordFDeriv j (coordFDeriv k f) := by
      filter_upwards [hev_uk.eventuallyEq_nhds] with q hq; exact coordFDeriv_congr j hq
    rw [hentry, coordFDeriv_congr k hev_Hij, spatialHessianMatrix_eq_coordFDeriv huk_cd i j,
      coordFDeriv_congr i hev_juk,
      coordFDeriv_comm (contDiffAt_coordFDeriv (m := 2) hu_sm (by decide) j) k i,
      coordFDeriv_sym23 hu2 i k j]
  have hrhs : coordFDeriv k (timeFDeriv f) (t, x) = ((graphicalLagrangianMetric (H (t, x)))⁻¹ *
      TauCeti.PDE.spatialHessianMatrix u_k t x).trace := by
    rw [coordFDeriv_eq_fderiv_slice hdt_diff k, hev_slice.fderiv_eq,
      ← coordFDeriv_eq_fderiv_slice hH_deriv.differentiableAt k, coordFDeriv_def, hH_deriv.fderiv,
      ContinuousLinearMap.comp_apply]
    change fderiv ℝ lagrangianHessianAngle (H (t, x)) (coordFDeriv k H (t, x)) = _
    rw [hdxH, fderiv_lagrangianHessianAngle_eq_trace_mul,
      TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hH_symm]
  rw [lagrangianParabolicOp_def, hlhs, hrhs, sub_self]
/-- Every spatial partial derivative $u_k$ of a smooth function $u$ satisfying
$\partial_t u(t, y) = \Theta(D^2_x u(t, y)) - \Theta_0$ near $x$ at time $t$ has $L_u u_k = 0$. -/
theorem lagrangianParabolicOp_partialDeriv_eq_zero {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀) (k : Fin n) :
    lagrangianParabolicOp u (fun s y ↦ fderiv ℝ (u s) y (EuclideanSpace.single k 1)) t x = 0 :=
  lagrangianParabolicOp_partialDeriv_eq_zero_c3 (hu_sm.of_le (by simp)) hu_pde k
/-- Coordinate-gradient form of $L_u u_k(t, x) = 0$ under the single-time-slice PDE hypothesis. -/
theorem lagrangianParabolicOp_gradient_coord_eq_zero {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t y) - Θ₀) (k : Fin n) :
    lagrangianParabolicOp u (fun s y ↦ gradient (u s) y k) t x = 0 := by
  simpa only [fderiv_single_eq_gradient_apply] using
    lagrangianParabolicOp_partialDeriv_eq_zero hu_sm hu_pde k
/-- Spacetime-neighborhood corollary for $L_u u_k(t, x) = 0$. -/
theorem lagrangianParabolicOp_partialDeriv_eq_zero_of_nhds {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ p in 𝓝 (t, x), deriv (fun s ↦ u s p.2) p.1 =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u p.1 p.2) - Θ₀) (k : Fin n) :
    lagrangianParabolicOp u (fun s y ↦ fderiv ℝ (u s) y (EuclideanSpace.single k 1)) t x = 0 :=
  lagrangianParabolicOp_partialDeriv_eq_zero hu_sm
    ((continuousAt_const.prodMk continuousAt_id).eventually hu_pde) k
/-- Spacetime-neighborhood coordinate-gradient corollary for $L_u u_k(t, x) = 0$. -/
theorem lagrangianParabolicOp_gradient_coord_eq_zero_of_nhds {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ p in 𝓝 (t, x), deriv (fun s ↦ u s p.2) p.1 =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u p.1 p.2) - Θ₀) (k : Fin n) :
    lagrangianParabolicOp u (fun s y ↦ gradient (u s) y k) t x = 0 :=
  lagrangianParabolicOp_gradient_coord_eq_zero hu_sm
    ((continuousAt_const.prodMk continuousAt_id).eventually hu_pde) k
end PartialCalculusAndLinearizedDeriv
end Papers.arxiv_2407_12733
end
