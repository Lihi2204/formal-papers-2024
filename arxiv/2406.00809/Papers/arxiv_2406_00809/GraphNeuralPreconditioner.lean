module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen, "Graph Neural Preconditioners for
   Iterative Solutions of Sparse Linear Systems", arXiv:2406.00809,
   https://arxiv.org/abs/2406.00809. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Scale-Equivariant Graph Neural Preconditioner and Evaluation Metrics

This module formalizes the Graph Neural Preconditioner (GNP) architecture and the area-under-curve
evaluation metrics of Jie Chen, *Graph Neural Preconditioners for Iterative Solutions of Sparse
Linear Systems* (`arXiv:2406.00809`):

1. **Gershgorin matrix normalization**: the scaling factor
   `γ = min(max_i ∑_j |a_{ij}|, max_j ∑_i |a_{ij}|)`, nonnegativity and strict positivity for
   nonzero matrices, the spectral-radius upper bound `‖μ‖ ≤ γ` via Ostrowski's row and column
   eigenvalue localization, and the unit spectral-radius bound `‖μ‖ ≤ 1` for `Â = γ⁻¹ • A`.
2. **GCN, Res-GCONV, 2-layer MLPs, and GNN backbone**: entrywise ReLU activations, standard GCN
   layers `ReLU(Â X W)`, residual graph convolution layers `ReLU(X U + Â X W)`, 2-layer MLP
   encoder/decoder blocks applied row-wise, the stacked `L`-layer backbone `gnpBackbone`, and
   positive homogeneity when bias vectors vanish.
3. **Sphere normalization and scale-equivariance**: input sphere projection
   `s(b) = (√n / ‖b‖₂) b`, output back-scaling `s⁻¹(w) = (‖b‖₂ / √n) w`, positive
   scale-equivariance `M(α b) = α M(b)` for `α > 0` for arbitrary inner networks, the
   necessary and sufficient odd-symmetry characterization on `√n S^{n-1}` for nonzero `α ∈ ℝ`,
   and an explicit invertible non-symmetric counterexample showing failure for `α = -1` under ReLU.
4. **Residual-history evaluation metrics**: relative residual norm `‖b - A x‖₂ / ‖b‖₂`,
   discrete iteration-based `Iter-AUC`, continuous time-based `Time-AUC`, and exact agreement of
   `Time-AUC` with its right-endpoint Riemann sum on piecewise-constant residual trajectories.

## Main declarations

- `gershgorinScaleFactor`, `normalizedAdjacency`, `gershgorinScaleFactor_nonneg`,
  `gershgorinScaleFactor_pos_of_ne_zero`, `norm_eigenvalue_le_gershgorinScaleFactor`,
  `norm_eigenvalue_normalizedAdjacency_le_one`.
- `relu`, `reluMatrix`, `reluVec`, `gcnLayer`, `resGConvLayer`, `MLP2Layer`, `mlp2Eval`,
  `mlp2RowWise`, `GNPArchitecture`, `applyResGConvLayers`, `gnpBackbone`,
  `gnpBackbone_smul_nonneg_of_zero_bias`.
- `inputScale`, `outputBackScale`, `scaleEquivariantOperator`, `gnpPreconditioner`,
  `norm_inputScale_eq_sqrt_card`, `scaleEquivariantOperator_zero`,
  `scaleEquivariantOperator_smul_pos`, `scaleEquivariantOperator_smul_iff_odd_on_sphere`,
  `exists_gnpPreconditioner_not_neg_equivariant`.
- `relativeResidual`, `iterAUC`, `timeAUC`, `timeAUCApprox`, `iterAUC_nonneg`,
  `timeAUC_eq_timeAUCApprox_of_piecewiseConst`.

## Source correspondence

- Section 2.3 (*Scale-Equivariant Graph Neural Preconditioner*):
  - Matrix normalization `Â = A / γ` and Gershgorin bound: `gershgorinScaleFactor`,
    `normalizedAdjacency`, `norm_eigenvalue_le_gershgorinScaleFactor`,
    `norm_eigenvalue_normalizedAdjacency_le_one`.
  - GCN layer `GCONV(X) = ReLU(Â X W)`: `gcnLayer`.
  - Residual GCONV layer `Res-GCONV(X) = ReLU(X U + Â X W)`: `resGConvLayer`.
  - MLP encoder/decoder and `L`-layer GNP architecture: `MLP2Layer`, `mlp2RowWise`,
    `GNPArchitecture`, `gnpBackbone`, `gnpBackbone_smul_nonneg_of_zero_bias`.
  - Input scaling `s`, output back-scaling `s⁻¹`, and scale-equivariance: `inputScale`,
    `outputBackScale`, `scaleEquivariantOperator`, `gnpPreconditioner`,
    `scaleEquivariantOperator_smul_pos`, `scaleEquivariantOperator_smul_iff_odd_on_sphere`.
- Section 3 (*Evaluation Methodology and Experiment Setting*, Evaluation metrics):
  - Relative residual norm and `Iter-AUC`: `relativeResidual`, `iterAUC`, `iterAUC_nonneg`.
  - Continuous `Time-AUC` and discrete quadrature approximation: `timeAUC`, `timeAUCApprox`,
    `timeAUC_eq_timeAUCApprox_of_piecewiseConst`.

## Formalization notes

- In Section 2.3, after defining `s(·) = (√n / τ) ·` and `s⁻¹(·) = (τ / √n) ·` with
  `τ = ‖b‖₂`, the text states that `s` guarantees `M(α b) = α M(b)` for any scalar `α ≠ 0`.
  Because `τ = ‖b‖₂` satisfies `‖α b‖₂ = |α| ‖b‖₂`, this normalization guarantees positive
  scale-equivariance `M(α b) = α M(b)` for all `α > 0` (`scaleEquivariantOperator_smul_pos`),
  whereas full nonzero scalar equivariance (`α ≠ 0`, including `α < 0`) holds if and only if
  the inner network `F` is odd on the sphere `√n S^{n-1}`
  (`scaleEquivariantOperator_smul_iff_odd_on_sphere`). With ReLU nonlinearities, the GNP backbone
  is not odd on `√n S^{n-1}`, so `M(-b) ≠ -M(b)` in general
  (`exists_gnpPreconditioner_not_neg_equivariant`).
-/

public section

namespace Papers.arxiv_2406_00809

open scoped Matrix

/-! ### 1. Gershgorin Matrix Normalization and Spectral-Radius Upper Bound -/

section GershgorinNormalization

/-- Gershgorin spectral-radius upper bound
`γ = min(max_i ∑_j |A i j|, max_j ∑_i |A i j|)` for a nonempty finite square real matrix `A`. -/
noncomputable def gershgorinScaleFactor {I : Type*} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) : ℝ :=
  min (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : I, |A i j|)
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : I, |A i j|)

/-- Definitional expansion of `gershgorinScaleFactor`. -/
theorem gershgorinScaleFactor_def {I : Type*} [Fintype I] [Nonempty I] (A : Matrix I I ℝ) :
    gershgorinScaleFactor A =
      min (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : I, |A i j|)
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : I, |A i j|) := by rfl

/-- Normalized adjacency matrix `Â = γ⁻¹ • A` obtained by dividing `A` by its Gershgorin scale
factor `γ`. -/
noncomputable def normalizedAdjacency {I : Type*} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) : Matrix I I ℝ :=
  (gershgorinScaleFactor A)⁻¹ • A

/-- Definitional expansion of `normalizedAdjacency`. -/
theorem normalizedAdjacency_def {I : Type*} [Fintype I] [Nonempty I] (A : Matrix I I ℝ) :
    normalizedAdjacency A = (gershgorinScaleFactor A)⁻¹ • A := by rfl

/-- Entrywise evaluation of `normalizedAdjacency`. -/
@[simp, grind =] theorem normalizedAdjacency_apply {I : Type*} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) (i j : I) :
    normalizedAdjacency A i j = (gershgorinScaleFactor A)⁻¹ * A i j := by rfl

/-- The Gershgorin scale factor of any real square matrix is nonnegative. -/
theorem gershgorinScaleFactor_nonneg {I : Type*} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) : 0 ≤ gershgorinScaleFactor A := by
  obtain ⟨k₀⟩ := ‹Nonempty I›
  refine le_min ?_ ?_
  · exact (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A k₀ j)).trans
      (Finset.le_sup' (fun i ↦ ∑ j : I, |A i j|) (Finset.mem_univ k₀))
  · exact (Finset.sum_nonneg fun i _ ↦ abs_nonneg (A i k₀)).trans
      (Finset.le_sup' (fun j ↦ ∑ i : I, |A i j|) (Finset.mem_univ k₀))

/-- The Gershgorin scale factor vanishes on the zero matrix. -/
@[simp, grind =] theorem gershgorinScaleFactor_zero {I : Type*} [Fintype I] [Nonempty I] :
    gershgorinScaleFactor (0 : Matrix I I ℝ) = 0 := by
  apply le_antisymm _ (gershgorinScaleFactor_nonneg 0)
  obtain ⟨k₀⟩ := ‹Nonempty I›
  refine (min_le_left _ _).trans ?_
  rw [Finset.sup'_le_iff]
  intro i _
  simp

/-- Any nonzero real square matrix has strictly positive Gershgorin scale factor. -/
theorem gershgorinScaleFactor_pos_of_ne_zero {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A ≠ 0) : 0 < gershgorinScaleFactor A := by
  have hex : ∃ i j : I, A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have habs : 0 < |A i₀ j₀| := abs_pos.mpr hij
  refine lt_min ?_ ?_
  · exact habs.trans_le ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (A i₀ j))
      (Finset.mem_univ j₀)).trans
      (Finset.le_sup' (fun i ↦ ∑ j : I, |A i j|) (Finset.mem_univ i₀)))
  · exact habs.trans_le ((Finset.single_le_sum (fun i _ ↦ abs_nonneg (A i j₀))
      (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun j ↦ ∑ i : I, |A i j|) (Finset.mem_univ j₀)))

/-- Nonnegative scalar homogeneity of `gershgorinScaleFactor`. -/
theorem gershgorinScaleFactor_smul_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix I I ℝ) :
    gershgorinScaleFactor (c • A) = c * gershgorinScaleFactor A := by
  rw [gershgorinScaleFactor_def, gershgorinScaleFactor_def]
  have hrow : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : I, |(c • A) i j|) =
      c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : I, |A i j| := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have hsum : (∑ j : I, |(c • A) i j|) = c * ∑ j : I, |A i j| := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]
      rw [hsum]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k ↦ ∑ j : I, |A k j|) (Finset.mem_univ i)) hc
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k ↦ ∑ j : I, |A k j|)
      rw [hi]
      have hsum : c * (∑ j : I, |A i j|) = ∑ j : I, |(c • A) i j| := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]
      rw [hsum]
      exact Finset.le_sup' (fun k ↦ ∑ j : I, |(c • A) k j|) (Finset.mem_univ i)
  have hcol : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : I, |(c • A) i j|) =
      c * Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i : I, |A i j| := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      have hsum : (∑ i : I, |(c • A) i j|) = c * ∑ i : I, |A i j| := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]
      rw [hsum]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k ↦ ∑ i : I, |A i k|) (Finset.mem_univ j)) hc
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k ↦ ∑ i : I, |A i k|)
      rw [hj]
      have hsum : c * (∑ i : I, |A i j|) = ∑ i : I, |(c • A) i j| := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]
      rw [hsum]
      exact Finset.le_sup' (fun k ↦ ∑ i : I, |(c • A) i k|) (Finset.mem_univ j)
  rw [hrow, hcol, mul_min_of_nonneg _ _ hc]

/-- For every nonzero matrix `A`, `normalizedAdjacency A` has Gershgorin scale factor `1`. -/
theorem gershgorinScaleFactor_normalizedAdjacency {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A ≠ 0) :
    gershgorinScaleFactor (normalizedAdjacency A) = 1 := by
  have hpos := gershgorinScaleFactor_pos_of_ne_zero hA
  rw [normalizedAdjacency_def, gershgorinScaleFactor_smul_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- **Gershgorin spectral-radius upper bound**: every complex eigenvalue `μ` of a real square
matrix `A` satisfies `‖μ‖ ≤ gershgorinScaleFactor A`. -/
theorem norm_eigenvalue_le_gershgorinScaleFactor {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (A : Matrix I I ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ) :
    ‖μ‖ ≤ gershgorinScaleFactor A := by
  let Aℂ : Matrix I I ℂ := A.map (algebraMap ℝ ℂ)
  have hnorm_entry : ∀ i j : I, ‖Aℂ i j‖ = |A i j| := fun i j ↦ by
    simp [Aℂ, Complex.norm_real, Real.norm_eq_abs]
  refine le_min ?_ ?_
  · obtain ⟨i, hi⟩ := Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue
      (A := Aℂ) (α := 1) ⟨zero_le_one, le_rfl⟩ hμ
    rw [Matrix.ostrowskiRadius_one, Matrix.offDiagRowSum_def] at hi
    calc
      ‖μ‖ = ‖(μ - Aℂ i i) + Aℂ i i‖ := by ring_nf
      _ ≤ ‖μ - Aℂ i i‖ + ‖Aℂ i i‖ := norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.univ.erase i, ‖Aℂ i j‖) + ‖Aℂ i i‖ := add_le_add_left hi _
      _ = ∑ j : I, ‖Aℂ i j‖ := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖Aℂ i j‖) (Finset.mem_univ i), add_comm]
      _ = ∑ j : I, |A i j| := Finset.sum_congr rfl fun j _ ↦ hnorm_entry i j
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ∑ j : I, |A k j| :=
        Finset.le_sup' (fun k ↦ ∑ j : I, |A k j|) (Finset.mem_univ i)
  · obtain ⟨j, hj⟩ := Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue
      (A := Aℂ) (α := 0) ⟨le_rfl, zero_le_one⟩ hμ
    rw [Matrix.ostrowskiRadius_zero, Matrix.offDiagColSum_def] at hj
    calc
      ‖μ‖ = ‖(μ - Aℂ j j) + Aℂ j j‖ := by ring_nf
      _ ≤ ‖μ - Aℂ j j‖ + ‖Aℂ j j‖ := norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.univ.erase j, ‖Aℂ i j‖) + ‖Aℂ j j‖ := add_le_add_left hj _
      _ = ∑ i : I, ‖Aℂ i j‖ := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖Aℂ i j‖) (Finset.mem_univ j), add_comm]
      _ = ∑ i : I, |A i j| := Finset.sum_congr rfl fun i _ ↦ hnorm_entry i j
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ∑ i : I, |A i k| :=
        Finset.le_sup' (fun k ↦ ∑ i : I, |A i k|) (Finset.mem_univ j)

/-- Every complex eigenvalue `μ` of `normalizedAdjacency A` for a nonzero real square matrix `A`
lies in the closed unit disk `‖μ‖ ≤ 1`. -/
theorem norm_eigenvalue_normalizedAdjacency_le_one {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A ≠ 0) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((normalizedAdjacency A).map (algebraMap ℝ ℂ))) μ) :
    ‖μ‖ ≤ 1 := by
  calc
    ‖μ‖ ≤ gershgorinScaleFactor (normalizedAdjacency A) :=
      norm_eigenvalue_le_gershgorinScaleFactor (normalizedAdjacency A) hμ
    _ = 1 := gershgorinScaleFactor_normalizedAdjacency hA

end GershgorinNormalization

/-! ### 2. GCN, Res-GCONV, 2-Layer MLPs, and GNN Backbone -/

section GNNBackbone

/-- Scalar rectified linear unit `ReLU(x) = max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Definitional expansion of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max 0 x := by rfl

/-- `relu x` is always nonnegative. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

/-- `relu x = x` for nonnegative `x`. -/
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

/-- `relu x = 0` for nonpositive `x`. -/
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

/-- `relu 0 = 0`. -/
@[simp, grind =] theorem relu_zero : relu 0 = 0 := max_self 0

/-- Positive homogeneity of `relu`: `relu (α * x) = α * relu x` for `0 ≤ α`. -/
theorem relu_smul_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : relu (α * x) = α * relu x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg (mul_nonneg hα hx), relu_of_nonneg hx]
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hx), relu_of_nonpos hx, mul_zero]

/-- Entrywise ReLU activation on a real matrix. -/
def reluMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ relu (M i j)

/-- Definitional expansion of `reluMatrix`. -/
theorem reluMatrix_def {m n : Type*} (M : Matrix m n ℝ) :
    reluMatrix M = Matrix.of fun i j ↦ relu (M i j) := by rfl

/-- Entrywise evaluation of `reluMatrix`. -/
@[simp, grind =] theorem reluMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    reluMatrix M i j = relu (M i j) := by rfl

/-- Positive homogeneity of `reluMatrix`. -/
theorem reluMatrix_smul_nonneg {m n : Type*} {α : ℝ} (hα : 0 ≤ α) (M : Matrix m n ℝ) :
    reluMatrix (α • M) = α • reluMatrix M := by
  ext i j
  simp [relu_smul_nonneg hα]

/-- Entrywise ReLU activation on a vector. -/
def reluVec {n : Type*} (v : n → ℝ) : n → ℝ :=
  fun i ↦ relu (v i)

/-- Definitional expansion of `reluVec`. -/
theorem reluVec_def {n : Type*} (v : n → ℝ) : reluVec v = fun i ↦ relu (v i) := by rfl

/-- Entrywise evaluation of `reluVec`. -/
@[simp, grind =] theorem reluVec_apply {n : Type*} (v : n → ℝ) (i : n) :
    reluVec v i = relu (v i) := by rfl

/-- Positive homogeneity of `reluVec`. -/
theorem reluVec_smul_nonneg {n : Type*} {α : ℝ} (hα : 0 ≤ α) (v : n → ℝ) :
    reluVec (α • v) = α • reluVec v := by
  ext i
  simp [relu_smul_nonneg hα]

/-- Standard graph convolutional network (GCN) layer `GCONV(X) = ReLU(Â X W)`. -/
def gcnLayer {I : Type*} [Fintype I] {d_in d_out : ℕ}
    (Ahat : Matrix I I ℝ) (W : Matrix (Fin d_in) (Fin d_out) ℝ)
    (X : Matrix I (Fin d_in) ℝ) : Matrix I (Fin d_out) ℝ :=
  reluMatrix (Ahat * X * W)

/-- Definitional expansion of `gcnLayer`. -/
theorem gcnLayer_def {I : Type*} [Fintype I] {d_in d_out : ℕ}
    (Ahat : Matrix I I ℝ) (W : Matrix (Fin d_in) (Fin d_out) ℝ)
    (X : Matrix I (Fin d_in) ℝ) :
    gcnLayer Ahat W X = reluMatrix (Ahat * X * W) := by rfl

/-- Residual graph convolutional layer `Res-GCONV(X) = ReLU(X U + Â X W)`. -/
def resGConvLayer {I : Type*} [Fintype I] {d : ℕ}
    (Ahat : Matrix I I ℝ) (U W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix I (Fin d) ℝ) : Matrix I (Fin d) ℝ :=
  reluMatrix (X * U + Ahat * X * W)

/-- Definitional expansion of `resGConvLayer`. -/
theorem resGConvLayer_def {I : Type*} [Fintype I] {d : ℕ}
    (Ahat : Matrix I I ℝ) (U W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix I (Fin d) ℝ) :
    resGConvLayer Ahat U W X = reluMatrix (X * U + Ahat * X * W) := by rfl

/-- Positive homogeneity of `resGConvLayer` with respect to the node-feature matrix `X`. -/
theorem resGConvLayer_smul_nonneg {I : Type*} [Fintype I] {d : ℕ}
    (Ahat : Matrix I I ℝ) (U W : Matrix (Fin d) (Fin d) ℝ)
    {α : ℝ} (hα : 0 ≤ α) (X : Matrix I (Fin d) ℝ) :
    resGConvLayer Ahat U W (α • X) = α • resGConvLayer Ahat U W X := by
  rw [resGConvLayer_def, resGConvLayer_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_add, reluMatrix_smul_nonneg hα]

/-- Parameters of a 2-layer multilayer perceptron `ℝ^{d_in} → ℝ^h → ℝ^{d_out}` with ReLU hidden
activation and additive bias vectors. -/
structure MLP2Layer (d_in h d_out : ℕ) where
  /-- First-layer weight matrix. -/
  W₁ : Matrix (Fin d_in) (Fin h) ℝ
  /-- First-layer bias vector. -/
  b₁ : Fin h → ℝ
  /-- Second-layer weight matrix. -/
  W₂ : Matrix (Fin h) (Fin d_out) ℝ
  /-- Second-layer bias vector. -/
  b₂ : Fin d_out → ℝ

/-- Predicate asserting that both bias vectors of a 2-layer MLP vanish identically. -/
def MLP2Layer.IsZeroBias {d_in h d_out : ℕ} (mlp : MLP2Layer d_in h d_out) : Prop :=
  mlp.b₁ = 0 ∧ mlp.b₂ = 0

/-- Definitional expansion of `MLP2Layer.IsZeroBias`. -/
theorem MLP2Layer.isZeroBias_def {d_in h d_out : ℕ} (mlp : MLP2Layer d_in h d_out) :
    mlp.IsZeroBias ↔ mlp.b₁ = 0 ∧ mlp.b₂ = 0 := by rfl

/-- Characterization of `MLP2Layer.IsZeroBias`. -/
@[grind =] theorem MLP2Layer.isZeroBias_iff {d_in h d_out : ℕ}
    {mlp : MLP2Layer d_in h d_out} :
    mlp.IsZeroBias ↔ mlp.b₁ = 0 ∧ mlp.b₂ = 0 := by rfl

/-- Forward evaluation of a 2-layer MLP on a single feature vector `x : Fin d_in → ℝ`. -/
def mlp2Eval {d_in h d_out : ℕ} (mlp : MLP2Layer d_in h d_out) (x : Fin d_in → ℝ) :
    Fin d_out → ℝ :=
  reluVec (x ᵥ* mlp.W₁ + mlp.b₁) ᵥ* mlp.W₂ + mlp.b₂

/-- Definitional expansion of `mlp2Eval`. -/
theorem mlp2Eval_def {d_in h d_out : ℕ} (mlp : MLP2Layer d_in h d_out) (x : Fin d_in → ℝ) :
    mlp2Eval mlp x = reluVec (x ᵥ* mlp.W₁ + mlp.b₁) ᵥ* mlp.W₂ + mlp.b₂ := by rfl

/-- Positive homogeneity of a zero-bias 2-layer MLP on a single feature vector. -/
theorem mlp2Eval_smul_nonneg_of_zero_bias {d_in h d_out : ℕ} {mlp : MLP2Layer d_in h d_out}
    (hb : mlp.IsZeroBias) {α : ℝ} (hα : 0 ≤ α) (x : Fin d_in → ℝ) :
    mlp2Eval mlp (α • x) = α • mlp2Eval mlp x := by
  rcases hb with ⟨hb₁, hb₂⟩
  rw [mlp2Eval_def, mlp2Eval_def, hb₁, hb₂, add_zero, add_zero, add_zero, add_zero,
    Matrix.smul_vecMul, reluVec_smul_nonneg hα, Matrix.smul_vecMul]

/-- Row-wise application of a 2-layer MLP to a node-feature matrix `X : Matrix I (Fin d_in) ℝ`. -/
def mlp2RowWise {I : Type*} {d_in h d_out : ℕ} (mlp : MLP2Layer d_in h d_out)
    (X : Matrix I (Fin d_in) ℝ) : Matrix I (Fin d_out) ℝ :=
  Matrix.of fun i ↦ mlp2Eval mlp (X i)

/-- Definitional expansion of `mlp2RowWise`. -/
theorem mlp2RowWise_def {I : Type*} {d_in h d_out : ℕ} (mlp : MLP2Layer d_in h d_out)
    (X : Matrix I (Fin d_in) ℝ) :
    mlp2RowWise mlp X = Matrix.of fun i ↦ mlp2Eval mlp (X i) := by rfl

/-- Entrywise evaluation of `mlp2RowWise`. -/
@[simp, grind =] theorem mlp2RowWise_apply {I : Type*} {d_in h d_out : ℕ}
    (mlp : MLP2Layer d_in h d_out) (X : Matrix I (Fin d_in) ℝ) (i : I) (j : Fin d_out) :
    mlp2RowWise mlp X i j = mlp2Eval mlp (X i) j := by rfl

/-- Positive homogeneity of row-wise zero-bias 2-layer MLP evaluation. -/
theorem mlp2RowWise_smul_nonneg_of_zero_bias {I : Type*} {d_in h d_out : ℕ}
    {mlp : MLP2Layer d_in h d_out} (hb : mlp.IsZeroBias) {α : ℝ} (hα : 0 ≤ α)
    (X : Matrix I (Fin d_in) ℝ) :
    mlp2RowWise mlp (α • X) = α • mlp2RowWise mlp X := by
  ext i j
  change mlp2Eval mlp ((α • X) i) j = α * mlp2Eval mlp (X i) j
  have hrow : (α • X) i = α • X i := by
    ext k
    rfl
  rw [hrow, mlp2Eval_smul_nonneg_of_zero_bias hb hα]
  rfl

/-- Architecture parameters of a Graph Neural Preconditioner with hidden MLP width `h`,
node feature dimension `d`, and `L` stacked Res-GCONV layers. -/
structure GNPArchitecture (h d L : ℕ) where
  /-- 2-layer MLP encoder lifting scalar node inputs (`1 → h → d`). -/
  encoder : MLP2Layer 1 h d
  /-- Sequence of `L` residual graph-convolution weight pairs `(U_ℓ, W_ℓ)`. -/
  layers : Fin L → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  /-- 2-layer MLP decoder projecting node features to scalar outputs (`d → h → 1`). -/
  decoder : MLP2Layer d h 1

/-- Sequential application of `L` Res-GCONV layers to an initial node-feature matrix `H₀`. -/
def applyResGConvLayers {I : Type*} [Fintype I] {d L : ℕ} (Ahat : Matrix I I ℝ)
    (layers : Fin L → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)
    (H₀ : Matrix I (Fin d) ℝ) : Matrix I (Fin d) ℝ :=
  Fin.foldl L (fun H ℓ ↦ resGConvLayer Ahat (layers ℓ).1 (layers ℓ).2 H) H₀

/-- Definitional expansion of `applyResGConvLayers`. -/
theorem applyResGConvLayers_def {I : Type*} [Fintype I] {d L : ℕ} (Ahat : Matrix I I ℝ)
    (layers : Fin L → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)
    (H₀ : Matrix I (Fin d) ℝ) :
    applyResGConvLayers Ahat layers H₀ =
      Fin.foldl L (fun H ℓ ↦ resGConvLayer Ahat (layers ℓ).1 (layers ℓ).2 H) H₀ := by rfl

/-- Positive homogeneity of stacked Res-GCONV layers. -/
theorem applyResGConvLayers_smul_nonneg {I : Type*} [Fintype I] {d L : ℕ} (Ahat : Matrix I I ℝ)
    (layers : Fin L → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)
    {α : ℝ} (hα : 0 ≤ α) (H₀ : Matrix I (Fin d) ℝ) :
    applyResGConvLayers Ahat layers (α • H₀) = α • applyResGConvLayers Ahat layers H₀ := by
  induction L with
  | zero =>
    simp [applyResGConvLayers_def]
  | succ L ih =>
    rw [applyResGConvLayers_def, Fin.foldl_succ_last, applyResGConvLayers_def,
      Fin.foldl_succ_last]
    have hprev :
        Fin.foldl L (fun H ℓ ↦ resGConvLayer Ahat (layers ℓ.castSucc).1 (layers ℓ.castSucc).2 H)
          (α • H₀) =
        α • Fin.foldl L
          (fun H ℓ ↦ resGConvLayer Ahat (layers ℓ.castSucc).1 (layers ℓ.castSucc).2 H) H₀ :=
      ih (fun ℓ ↦ layers ℓ.castSucc)
    rw [hprev, resGConvLayer_smul_nonneg _ _ _ hα]

/-- Inner GNN realization `ℝ^I → ℝ^I` of `arch : GNPArchitecture h d L` on normalized adjacency
matrix `Ahat`, composing the 2-layer MLP encoder, `L` Res-GCONV layers, and 2-layer MLP decoder. -/
noncomputable def gnpBackbone {I : Type*} [Fintype I] {h d L : ℕ}
    (Ahat : Matrix I I ℝ) (arch : GNPArchitecture h d L)
    (b : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  let X₀ : Matrix I (Fin 1) ℝ := Matrix.of fun i _ ↦ b i
  let H₀ : Matrix I (Fin d) ℝ := mlp2RowWise arch.encoder X₀
  let HL : Matrix I (Fin d) ℝ := applyResGConvLayers Ahat arch.layers H₀
  let Y : Matrix I (Fin 1) ℝ := mlp2RowWise arch.decoder HL
  WithLp.toLp 2 (fun i : I ↦ Y i 0)

/-- Definitional expansion of `gnpBackbone`. -/
theorem gnpBackbone_def {I : Type*} [Fintype I] {h d L : ℕ}
    (Ahat : Matrix I I ℝ) (arch : GNPArchitecture h d L)
    (b : EuclideanSpace ℝ I) :
    gnpBackbone Ahat arch b =
      WithLp.toLp 2 (fun i : I ↦
        mlp2RowWise arch.decoder
          (applyResGConvLayers Ahat arch.layers
            (mlp2RowWise arch.encoder (Matrix.of fun i _ ↦ b i))) i 0) := by rfl

/-- **Positive homogeneity of zero-bias GNP backbones**: when both the encoder and decoder MLPs
have zero bias vectors, `gnpBackbone Ahat arch (α • b) = α • gnpBackbone Ahat arch b` for all
`α ≥ 0`. -/
theorem gnpBackbone_smul_nonneg_of_zero_bias {I : Type*} [Fintype I] {h d L : ℕ}
    (Ahat : Matrix I I ℝ) {arch : GNPArchitecture h d L}
    (henc : arch.encoder.IsZeroBias) (hdec : arch.decoder.IsZeroBias)
    {α : ℝ} (hα : 0 ≤ α) (b : EuclideanSpace ℝ I) :
    gnpBackbone Ahat arch (α • b) = α • gnpBackbone Ahat arch b := by
  have hX : (Matrix.of fun i (_ : Fin 1) ↦ (α • b) i) =
      α • (Matrix.of fun i (_ : Fin 1) ↦ b i) := by
    ext i j
    simp
  rw [gnpBackbone_def, gnpBackbone_def, hX,
    mlp2RowWise_smul_nonneg_of_zero_bias henc hα,
    applyResGConvLayers_smul_nonneg _ _ hα,
    mlp2RowWise_smul_nonneg_of_zero_bias hdec hα]
  ext i
  simp

end GNNBackbone

/-! ### 3. Input Sphere Scaling, Output Back-Scaling, and Scale-Equivariance -/

section ScaleEquivariance

/-- Input sphere projection `s(b) = (√n / ‖b‖₂) b` mapping nonzero `b ∈ ℝ^I` onto `√n S^{n-1}`. -/
noncomputable def inputScale {I : Type*} [Fintype I] (b : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  (Real.sqrt (Fintype.card I) / ‖b‖) • b

/-- Definitional expansion of `inputScale`. -/
theorem inputScale_def {I : Type*} [Fintype I] (b : EuclideanSpace ℝ I) :
    inputScale b = (Real.sqrt (Fintype.card I) / ‖b‖) • b := by rfl

/-- Output back-scaling `s⁻¹(w) = (‖b‖₂ / √n) w` paired with input vector `b`. -/
noncomputable def outputBackScale {I : Type*} [Fintype I] (b w : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  (‖b‖ / Real.sqrt (Fintype.card I)) • w

/-- Definitional expansion of `outputBackScale`. -/
theorem outputBackScale_def {I : Type*} [Fintype I] (b w : EuclideanSpace ℝ I) :
    outputBackScale b w = (‖b‖ / Real.sqrt (Fintype.card I)) • w := by rfl

/-- Scale-equivariant operator wrapper `b ↦ s⁻¹(F(s(b)))` around an operator `F` on `ℝ^I`. -/
noncomputable def scaleEquivariantOperator {I : Type*} [Fintype I]
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  outputBackScale b (F (inputScale b))

/-- Definitional expansion of `scaleEquivariantOperator`. -/
theorem scaleEquivariantOperator_def {I : Type*} [Fintype I]
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (b : EuclideanSpace ℝ I) :
    scaleEquivariantOperator F b = outputBackScale b (F (inputScale b)) := by rfl

/-- Full scale-equivariant Graph Neural Preconditioner `M(b) = s⁻¹(GNN(Â, s(b)))`. -/
noncomputable def gnpPreconditioner {I : Type*} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) {h d L : ℕ} (arch : GNPArchitecture h d L) :
    EuclideanSpace ℝ I → EuclideanSpace ℝ I :=
  scaleEquivariantOperator (gnpBackbone (normalizedAdjacency A) arch)

/-- Definitional expansion of `gnpPreconditioner`. -/
theorem gnpPreconditioner_def {I : Type*} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) {h d L : ℕ} (arch : GNPArchitecture h d L) :
    gnpPreconditioner A arch =
      scaleEquivariantOperator (gnpBackbone (normalizedAdjacency A) arch) := by rfl

/-- For every nonzero `b ∈ ℝ^I`, `s(b)` lies on the sphere of radius `√n`. -/
theorem norm_inputScale_eq_sqrt_card {I : Type*} [Fintype I]
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    ‖inputScale b‖ = Real.sqrt (Fintype.card I) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Fintype.card I) := Real.sqrt_nonneg _
  rw [inputScale_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hsqrt_nonneg hb_pos.le), div_mul_cancel₀ _ hb_pos.ne']

/-- The back-scaling `s⁻¹` is a left inverse to `s` on `ℝ^I`. -/
theorem outputBackScale_inputScale {I : Type*} [Fintype I] [Nonempty I]
    (b : EuclideanSpace ℝ I) :
    outputBackScale b (inputScale b) = b := by
  by_cases hb : b = 0
  · subst hb
    simp [outputBackScale_def]
  · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card I) := Real.sqrt_pos.mpr hcard_pos
    rw [outputBackScale_def, inputScale_def, smul_smul,
      div_mul_div_cancel₀ hsqrt_pos.ne', div_self hb_pos.ne', one_smul]

/-- Every scale-equivariant wrapper maps `0` to `0`. -/
@[simp, grind =] theorem scaleEquivariantOperator_zero {I : Type*} [Fintype I]
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) :
    scaleEquivariantOperator F 0 = 0 := by
  simp [scaleEquivariantOperator_def, outputBackScale_def]

/-- **Positive scale-equivariance**: for any operator `F` on `ℝ^I` (regardless of biases or
nonlinearities) and any strictly positive scalar `α > 0`,
`scaleEquivariantOperator F (α • b) = α • scaleEquivariantOperator F b`. -/
theorem scaleEquivariantOperator_smul_pos {I : Type*} [Fintype I]
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) {α : ℝ} (hα : 0 < α)
    (b : EuclideanSpace ℝ I) :
    scaleEquivariantOperator F (α • b) = α • scaleEquivariantOperator F b := by
  have hnorm : ‖α • b‖ = α * ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have hs : inputScale (α • b) = inputScale b := by
    rw [inputScale_def, inputScale_def, hnorm, smul_smul, div_mul_eq_div_div_swap,
      div_mul_cancel₀ _ hα.ne']
  rw [scaleEquivariantOperator_def, scaleEquivariantOperator_def, hs,
    outputBackScale_def, outputBackScale_def, hnorm, mul_div_assoc, mul_smul]

/-- **Characterization of full nonzero scalar equivariance**: for `[Nonempty I]`,
`scaleEquivariantOperator F (α • b) = α • scaleEquivariantOperator F b` holds for all `α ≠ 0`
and `b ∈ ℝ^I` if and only if `F` is odd on the sphere `√n S^{n-1}`. -/
theorem scaleEquivariantOperator_smul_iff_odd_on_sphere {I : Type*} [Fintype I] [Nonempty I]
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) :
    (∀ (α : ℝ) (b : EuclideanSpace ℝ I), α ≠ 0 →
      scaleEquivariantOperator F (α • b) = α • scaleEquivariantOperator F b) ↔
    (∀ u : EuclideanSpace ℝ I, ‖u‖ = Real.sqrt (Fintype.card I) → F (-u) = -F u) := by
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card I) := Real.sqrt_pos.mpr hcard_pos
  constructor
  · intro heq u hu
    have hu_in : inputScale u = u := by
      rw [inputScale_def, hu, div_self hsqrt_pos.ne', one_smul]
    have hneg_in : inputScale (-u) = -u := by
      rw [inputScale_def, norm_neg, hu, div_self hsqrt_pos.ne', one_smul]
    have hu_op : scaleEquivariantOperator F u = F u := by
      rw [scaleEquivariantOperator_def, hu_in, outputBackScale_def, hu,
        div_self hsqrt_pos.ne', one_smul]
    have hneg_op : scaleEquivariantOperator F (-u) = F (-u) := by
      rw [scaleEquivariantOperator_def, hneg_in, outputBackScale_def, norm_neg, hu,
        div_self hsqrt_pos.ne', one_smul]
    have h1 := heq (-1) u (by norm_num)
    rw [neg_one_smul, neg_one_smul, hneg_op, hu_op] at h1
    exact h1
  · intro hodd α b hα
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hpos' : 0 < -α := neg_pos.mpr hneg
      have hab : α • b = (-α) • (-b) := by rw [neg_smul, smul_neg, neg_neg]
      rw [hab, scaleEquivariantOperator_smul_pos F hpos' (-b)]
      by_cases hb : b = 0
      · subst hb
        simp
      · let u := inputScale b
        have hu_norm : ‖u‖ = Real.sqrt (Fintype.card I) := norm_inputScale_eq_sqrt_card hb
        have hneg_in : inputScale (-b) = -u := by
          rw [inputScale_def, norm_neg, smul_neg, ← inputScale_def]
        have hneg_op : scaleEquivariantOperator F (-b) = -scaleEquivariantOperator F b := by
          rw [scaleEquivariantOperator_def, scaleEquivariantOperator_def, hneg_in,
            hodd u hu_norm, outputBackScale_def, outputBackScale_def, norm_neg, smul_neg]
        rw [hneg_op, smul_neg, neg_smul, neg_neg]
    · exact scaleEquivariantOperator_smul_pos F hpos b

/-- **Counterexample to negative scalar equivariance under ReLU**: there exist an invertible
non-symmetric `2 × 2` real matrix `A`, a zero-bias `GNPArchitecture 1 1 1` with ReLU activations,
and `b ∈ ℝ^2` such that
`gnpPreconditioner A arch ((-1 : ℝ) • b) ≠ (-1 : ℝ) • gnpPreconditioner A arch b`. -/
theorem exists_gnpPreconditioner_not_neg_equivariant :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (arch : GNPArchitecture 1 1 1)
      (b : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ ¬ A.IsSymm ∧
      arch.encoder.IsZeroBias ∧ arch.decoder.IsZeroBias ∧
      gnpPreconditioner A arch ((-1 : ℝ) • b) ≠ (-1 : ℝ) • gnpPreconditioner A arch b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let idMlp : MLP2Layer 1 1 1 :=
    { W₁ := !![1], b₁ := 0, W₂ := !![1], b₂ := 0 }
  let arch : GNPArchitecture 1 1 1 :=
    { encoder := idMlp, layers := fun _ ↦ (!![1], !![0]), decoder := idMlp }
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨A, arch, b, ?_, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  · intro hsymm
    have h01 : Aᵀ 0 1 = A 0 1 := congr_fun (congr_fun hsymm 0) 1
    simp [A] at h01
  · have hb_norm : ‖b‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [b, Fin.sum_univ_two]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpos_eval : gnpPreconditioner A arch b 0 = 1 := by
      have hin : inputScale b = WithLp.toLp 2 ![Real.sqrt 2, 0] := by
        ext i
        fin_cases i <;> simp [inputScale_def, hb_norm, b]
      have hback : gnpBackbone (normalizedAdjacency A) arch (WithLp.toLp 2 ![Real.sqrt 2, 0]) 0 =
          Real.sqrt 2 := by
        simp only [gnpBackbone_def, arch, idMlp, mlp2RowWise_def, mlp2Eval_def,
          applyResGConvLayers_def, Fin.foldl_succ_last, Fin.foldl_zero, resGConvLayer_def,
          reluMatrix_def, reluVec_def, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.vecMul, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          mul_one, mul_zero, add_zero, relu_of_nonneg hsqrt_pos.le]
      rw [gnpPreconditioner_def, scaleEquivariantOperator_def, hin, outputBackScale_def]
      simp only [PiLp.smul_apply, smul_eq_mul, hback, hb_norm, Fintype.card_fin, Nat.cast_ofNat]
      exact div_mul_cancel₀ _ hsqrt_pos.ne'
    have hneg_eval : gnpPreconditioner A arch ((-1 : ℝ) • b) 0 = 0 := by
      have hin : inputScale ((-1 : ℝ) • b) = WithLp.toLp 2 ![-Real.sqrt 2, 0] := by
        ext i
        fin_cases i <;> simp [inputScale_def, hb_norm, b]
      have hback : gnpBackbone (normalizedAdjacency A) arch
          (WithLp.toLp 2 ![-Real.sqrt 2, 0]) 0 = 0 := by
        have hneg_le : -Real.sqrt 2 ≤ 0 := neg_nonpos.mpr hsqrt_pos.le
        simp only [gnpBackbone_def, arch, idMlp, mlp2RowWise_def, mlp2Eval_def,
          applyResGConvLayers_def, Fin.foldl_succ_last, Fin.foldl_zero, resGConvLayer_def,
          reluMatrix_def, reluVec_def, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.vecMul, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          mul_one, mul_zero, add_zero, relu_of_nonpos hneg_le, relu_zero]
      rw [gnpPreconditioner_def, scaleEquivariantOperator_def, hin, outputBackScale_def]
      simp only [PiLp.smul_apply, smul_eq_mul, hback, mul_zero]
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hneg_eval' : gnpPreconditioner A arch (-b) 0 = 0 := by simpa using hneg_eval
    simp [hpos_eval, hneg_eval'] at h0

end ScaleEquivariance

/-! ### 4. Relative Residual Norm and Area-Under-Curve Evaluation Metrics -/

section EvaluationMetrics

/-- Relative Euclidean residual norm `‖b - A x‖₂ / ‖b‖₂` for an approximate solution `x` to
`A x = b`. -/
noncomputable def relativeResidual {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (b x : EuclideanSpace ℝ I) : ℝ :=
  ‖b - A.toEuclideanLin x‖ / ‖b‖

/-- Definitional expansion of `relativeResidual`. -/
theorem relativeResidual_def {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (b x : EuclideanSpace ℝ I) :
    relativeResidual A b x = ‖b - A.toEuclideanLin x‖ / ‖b‖ := by rfl

/-- Area under the base-10 logarithmic relative residual curve with respect to iteration count,
`Iter-AUC = ∑_{i=0}^{iters} (log₁₀ r_i - log₁₀ rtol)`. -/
noncomputable def iterAUC (r : ℕ → ℝ) (rtol : ℝ) (iters : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (iters + 1), (Real.logb 10 (r i) - Real.logb 10 rtol)

/-- Definitional expansion of `iterAUC`. -/
theorem iterAUC_def (r : ℕ → ℝ) (rtol : ℝ) (iters : ℕ) :
    iterAUC r rtol iters =
      ∑ i ∈ Finset.range (iters + 1), (Real.logb 10 (r i) - Real.logb 10 rtol) := by rfl

/-- Area under the base-10 logarithmic relative residual curve with respect to elapsed time,
`Time-AUC = ∫_0^T (log₁₀ r(t) - log₁₀ rtol) dt`. -/
noncomputable def timeAUC (r : ℝ → ℝ) (rtol T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (Real.logb 10 (r t) - Real.logb 10 rtol)

/-- Definitional expansion of `timeAUC`. -/
theorem timeAUC_def (r : ℝ → ℝ) (rtol T : ℝ) :
    timeAUC r rtol T = ∫ t in (0 : ℝ)..T, (Real.logb 10 (r t) - Real.logb 10 rtol) := by rfl

/-- Right-endpoint quadrature approximation to `Time-AUC` over timestamps `t_0, …, t_iters`,
`∑_{i=1}^{iters} (log₁₀ r_i - log₁₀ rtol) (t_i - t_{i-1})`. -/
noncomputable def timeAUCApprox (r : ℕ → ℝ) (t : ℕ → ℝ) (rtol : ℝ) (iters : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 iters, (Real.logb 10 (r i) - Real.logb 10 rtol) * (t i - t (i - 1))

/-- Definitional expansion of `timeAUCApprox`. -/
theorem timeAUCApprox_def (r : ℕ → ℝ) (t : ℕ → ℝ) (rtol : ℝ) (iters : ℕ) :
    timeAUCApprox r t rtol iters =
      ∑ i ∈ Finset.Icc 1 iters,
        (Real.logb 10 (r i) - Real.logb 10 rtol) * (t i - t (i - 1)) := by rfl

/-- Nonnegativity of `iterAUC` whenever `0 < rtol` and all recorded relative residuals satisfy
`rtol ≤ r i` for `i ≤ iters`. -/
theorem iterAUC_nonneg {r : ℕ → ℝ} {rtol : ℝ} {iters : ℕ}
    (hrtol : 0 < rtol) (hr : ∀ i ≤ iters, rtol ≤ r i) :
    0 ≤ iterAUC r rtol iters := by
  rw [iterAUC_def]
  refine Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr ?_
  have hle : i ≤ iters := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (Real.logb_le_logb (by norm_num) hrtol (hrtol.trans_le (hr i hle))).mpr (hr i hle)

/-- **Exact quadrature identity for piecewise-constant residual curves**: when `t 0 = 0`, `t` is
monotone, `t iters = T`, and `r u = r_seq i` for every `u ∈ (t (i - 1), t i]` (`1 ≤ i ≤ iters`),
`timeAUC r rtol T = timeAUCApprox r_seq t rtol iters`. -/
theorem timeAUC_eq_timeAUCApprox_of_piecewiseConst {r : ℝ → ℝ} {r_seq t : ℕ → ℝ}
    {rtol T : ℝ} {iters : ℕ}
    (ht0 : t 0 = 0) (ht_mono : Monotone t) (htT : t iters = T)
    (hconst : ∀ i ∈ Finset.Icc 1 iters, ∀ u ∈ Set.Ioc (t (i - 1)) (t i), r u = r_seq i) :
    timeAUC r rtol T = timeAUCApprox r_seq t rtol iters := by
  suffices h : ∀ k ≤ iters,
      IntervalIntegrable (fun u ↦ Real.logb 10 (r u) - Real.logb 10 rtol)
        MeasureTheory.volume 0 (t k) ∧
      (∫ u in (0 : ℝ)..t k, (Real.logb 10 (r u) - Real.logb 10 rtol)) =
        ∑ i ∈ Finset.Icc 1 k, (Real.logb 10 (r_seq i) - Real.logb 10 rtol) * (t i - t (i - 1)) by
    rw [timeAUC_def, timeAUCApprox_def, ← htT]
    exact (h iters le_rfl).2
  intro k hk
  induction k with
  | zero =>
    rw [ht0]
    refine ⟨IntervalIntegrable.refl, ?_⟩
    simp
  | succ k ih =>
    have hk_le : k ≤ iters := Nat.le_of_succ_le hk
    obtain ⟨hint_prev, heq_prev⟩ := ih hk_le
    have hmem : k + 1 ∈ Finset.Icc 1 iters := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have htk_le : t k ≤ t (k + 1) := ht_mono (Nat.le_succ k)
    have hae : ∀ u ∈ Set.uIoc (t k) (t (k + 1)),
        Real.logb 10 (r u) - Real.logb 10 rtol =
          Real.logb 10 (r_seq (k + 1)) - Real.logb 10 rtol := by
      intro u hu
      rw [Set.uIoc_of_le htk_le] at hu
      have hru : r u = r_seq (k + 1) := hconst (k + 1) hmem u hu
      rw [hru]
    have hint_step :
        IntervalIntegrable (fun u ↦ Real.logb 10 (r u) - Real.logb 10 rtol)
          MeasureTheory.volume (t k) (t (k + 1)) := by
      let c := Real.logb 10 (r_seq (k + 1)) - Real.logb 10 rtol
      refine ⟨MeasureTheory.IntegrableOn.congr_fun
        (intervalIntegrable_const (c := c) (a := t k) (b := t (k + 1))).1
        (fun u hu ↦ by simp [c, hconst (k + 1) hmem u hu]) measurableSet_Ioc, ?_⟩
      rw [Set.Ioc_eq_empty (not_lt.mpr htk_le)]
      exact MeasureTheory.integrableOn_empty
    have hint_all :
        IntervalIntegrable (fun u ↦ Real.logb 10 (r u) - Real.logb 10 rtol)
          MeasureTheory.volume 0 (t (k + 1)) :=
      hint_prev.trans hint_step
    refine ⟨hint_all, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step, heq_prev,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    rfl

end EvaluationMetrics

end Papers.arxiv_2406_00809
