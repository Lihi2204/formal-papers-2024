module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evie Nielen, Oliver Tse, Karen Veroy,
   "Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional
   Parameters", arXiv:2410.17938, https://arxiv.org/abs/2410.17938. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Deim

/-!
# Empirical Interpolation Method (EIM) as a Configuration Optimization Problem

Complete, `sorry`-free formalization of Section 1 (Example 2) and
Section 4.2 of Evie Nielen, Oliver Tse, and
Karen Veroy, *Polytope Division Method: A Scalable Sampling Method for Problems with
High-Dimensional Parameters* (`arxiv-2410.17938`), developing Barrault--Maday--Nguyen--Patera's
(2004) Empirical Interpolation Method (EIM) over quadrature discretizations and its formulation as
a Configuration Optimization Problem (COP):

1. **Quadrature discretization, EIM matrices, and DEIM projector bridge**:
   `ReducedOrder.quadratureSnapshot`, `ReducedOrder.eimBasisMatrix`,
   `ReducedOrder.eimRestrictedMatrix`, `ReducedOrder.eimRestrictedVec`, `ReducedOrder.eimCoeffs`,
   and `ReducedOrder.eimApprox`, bridged directly to Layer 3 `Matrix.deimSelectionMatrix` and
   `Matrix.deimProj`; guarded invertibility, unique restricted interpolation solution, exact node
   interpolation, exact reproduction on the basis span, affine remainder decomposition
   (`ReducedOrder.eimQuadratureError`, `ReducedOrder.eimError`) with uniform tolerance bounds, and
   $L^\infty$ Lebesgue constant quasi-optimality bounds.
2. **Recursive EIM magic-point and basis construction**:
   relational greedy specification `ReducedOrder.IsEimGreedySystem` (allowing arbitrary tie-breaking
   among indices maximizing `k ↦ |res_m k|`) together with constructive `ReducedOrder.eimConstruct`
   (`ReducedOrder.eimIndices`, `ReducedOrder.eimPivots`, `ReducedOrder.eimBasis`), equivalence of
   nonvanishing pivots and snapshot linear independence, unit lower-triangularity and determinant
   `1` of `eimRestrictedMatrix`, magic-point injectivity, exact span equality, and COP loss
   properties (`ReducedOrder.eimLoss`: nonnegativity, Lipschitz continuity, compact maximum
   attainment, and exact vanishing at every configuration parameter).
3. **Non-vacuity and sharpness witnesses**:
   explicit 2-step EIM witness on `Fin 3 → ℝ` for a nonlinear parametric family, a negative witness
   refuting `IsEimGreedySystem` under non-maximizing index selection, and a linearly-dependent
   snapshot sharpness witness where `r 1 = 0` and `eimRestrictedMatrix` is singular.

## Main declarations

- Quadrature & EIM operators: `ReducedOrder.quadratureSnapshot`, `ReducedOrder.eimBasisMatrix`,
  `ReducedOrder.eimRestrictedMatrix`,
  `ReducedOrder.eimRestrictedMatrix_eq_transpose_deimSelectionMatrix_mul`,
  `ReducedOrder.eimRestrictedVec`,
  `ReducedOrder.eimRestrictedVec_eq_transpose_deimSelectionMatrix_mulVec`,
  `ReducedOrder.eimCoeffs`, `ReducedOrder.eimApprox`, `ReducedOrder.eimApprox_eq_mul_inv_mulVec`,
  `ReducedOrder.eimApprox_eq_deimProj_mulVec`, `ReducedOrder.eimRestrictedMatrix_mulVec_eq_iff`,
  `ReducedOrder.existsUnique_eimRestrictedMatrix_mulVec`, `ReducedOrder.eimApprox_interp_eq`,
  `ReducedOrder.eimApprox_eq_self_of_mem_span`, `ReducedOrder.eimQuadratureError`,
  `ReducedOrder.quadrature_affine_decomp`, `ReducedOrder.abs_eimQuadratureError_le_of_norm_le`,
  `ReducedOrder.eimError`, `ReducedOrder.eim_affine_decomp`,
  `ReducedOrder.sub_eimApprox_eq_one_sub_deimProj_mulVec_sub`,
  `ReducedOrder.norm_sub_eimApprox_le_opNorm_mul`,
  `ReducedOrder.norm_sub_eimApprox_le_one_add_opNorm_mul`.
- Recursive greedy EIM & COP loss: `ReducedOrder.eimStepResidual`, `ReducedOrder.IsEimGreedySystem`,
  `ReducedOrder.eimConstruct`, `ReducedOrder.eimIndices`, `ReducedOrder.eimPivots`,
  `ReducedOrder.eimBasis`, `ReducedOrder.isEimGreedySystem_eimConstruct`,
  `ReducedOrder.exists_isEimGreedySystem`,
  `ReducedOrder.IsEimGreedySystem.pivots_ne_zero_iff_linearIndependent`,
  `ReducedOrder.IsEimGreedySystem.abs_pivot_eq_norm_stepResidual`,
  `ReducedOrder.IsEimGreedySystem.norm_basis_eq_one`,
  `ReducedOrder.IsEimGreedySystem.basis_apply_magicPoint_eq_one`,
  `ReducedOrder.IsEimGreedySystem.basis_apply_magicPoint_eq_zero_of_lt`,
  `ReducedOrder.IsEimGreedySystem.isLowerTriangular_eimRestrictedMatrix`,
  `ReducedOrder.IsEimGreedySystem.det_eimRestrictedMatrix_eq_one`,
  `ReducedOrder.IsEimGreedySystem.isUnit_eimRestrictedMatrix`,
  `ReducedOrder.IsEimGreedySystem.injective_magicPoints`,
  `ReducedOrder.IsEimGreedySystem.span_range_basis_eq_span_snapshots`,
  `ReducedOrder.IsEimGreedySystem.linearIndependent_basis`,
  `ReducedOrder.IsEimGreedySystem.eimApprox_configParam_eq_self`,
  `ReducedOrder.IsEimGreedySystem.norm_sub_eimApprox_configParam_eq_zero`,
  `ReducedOrder.eimLoss`, `ReducedOrder.norm_sub_eimApprox_nonneg`, `ReducedOrder.eimLoss_nonneg`,
  `ReducedOrder.lipschitzOnWith_norm_sub_eimApprox`,
  `ReducedOrder.exists_mem_eq_eimLoss_of_isCompact`,
  `ReducedOrder.exists_mem_eq_eimLoss_of_lipschitzOnWith`,
  `ReducedOrder.IsEimGreedySystem.eimLoss_range_eq_zero`.
- Witnesses: `ReducedOrder.eim_two_step_witness_fin_three`,
  `ReducedOrder.not_isEimGreedySystem_witness_fin_three`,
  `ReducedOrder.eim_linearDependent_sharpness_witness_fin_three`.

## Source correspondence

- `Introduction.tex`:
  - `\label{eq: loss-EIM}`: `ReducedOrder.eimLoss`, `ReducedOrder.norm_sub_eimApprox_nonneg`,
    `ReducedOrder.eimLoss_nonneg`, `ReducedOrder.lipschitzOnWith_norm_sub_eimApprox`,
    `ReducedOrder.exists_mem_eq_eimLoss_of_isCompact`,
    `ReducedOrder.exists_mem_eq_eimLoss_of_lipschitzOnWith`,
    `ReducedOrder.IsEimGreedySystem.eimApprox_configParam_eq_self`,
    `ReducedOrder.IsEimGreedySystem.norm_sub_eimApprox_configParam_eq_zero`,
    `ReducedOrder.IsEimGreedySystem.eimLoss_range_eq_zero`.
- `Empirical_Interpolation_Method.tex`:
  - `\label{eq: affine approximation}`: `ReducedOrder.eimQuadratureError`,
    `ReducedOrder.quadrature_affine_decomp`, `ReducedOrder.abs_eimQuadratureError_le_of_norm_le`,
    `ReducedOrder.eimError`, `ReducedOrder.eim_affine_decomp`.
  - `\label{eq: EIM approximation}`: `ReducedOrder.eimApprox`, `ReducedOrder.eimApprox_def`,
    `ReducedOrder.eimApprox_apply`.
  - `\label{eq: interpolation restriction}`: `ReducedOrder.eimApprox_interp_eq`,
    `ReducedOrder.sum_eimCoeffs_mul_eq_of_isUnit`.
  - `\label{eq: vectorized interpolation restriction}`:
    `ReducedOrder.eimRestrictedMatrix_mulVec_eimCoeffs`,
    `ReducedOrder.eimRestrictedMatrix_mulVec_eq_iff`,
    `ReducedOrder.existsUnique_eimRestrictedMatrix_mulVec`.
  - `\label{eq: s_n approximation}`: `ReducedOrder.eimCoeffs`,
    `ReducedOrder.eimApprox_eq_mul_inv_mulVec`, `ReducedOrder.eimApprox_eq_deimProj_mulVec`,
    `ReducedOrder.sub_eimApprox_eq_one_sub_deimProj_mulVec_sub`,
    `ReducedOrder.norm_sub_eimApprox_le_opNorm_mul`,
    `ReducedOrder.norm_sub_eimApprox_le_one_add_opNorm_mul`.
  - `\label{eq: first interpolation point}`,
    `\label{eq: general rho selection}` & span induction (line 65):
    `ReducedOrder.eimStepResidual`, `ReducedOrder.eimStepResidual_zero`,
    `ReducedOrder.eimStepResidual_last`, `ReducedOrder.IsEimGreedySystem`,
    `ReducedOrder.eimConstruct`, `ReducedOrder.isEimGreedySystem_eimConstruct`,
    `ReducedOrder.IsEimGreedySystem.pivots_ne_zero_iff_linearIndependent`,
    `ReducedOrder.IsEimGreedySystem.det_eimRestrictedMatrix_eq_one`,
    `ReducedOrder.IsEimGreedySystem.isUnit_eimRestrictedMatrix`,
    `ReducedOrder.IsEimGreedySystem.injective_magicPoints`,
    `ReducedOrder.IsEimGreedySystem.span_range_basis_eq_span_snapshots`,
    `ReducedOrder.IsEimGreedySystem.linearIndependent_basis`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ReducedOrder

/-! ### 1. Quadrature Discretization, EIM Matrices, and Guarded Interpolation Properties -/

section QuadratureAndOperators

variable {Ω Param : Type*} {N_q n : ℕ}

/-- Quadrature snapshot vector $\mathbf{s}(p) = (s(x_k, p))_{k=1}^{N_q} \in \mathbb{R}^{N_q}$
obtained by evaluating `s : Ω → Param → ℝ` at quadrature nodes `X : Fin N_q → Ω`. The space
`Fin N_q → ℝ` carries Mathlib's $L^\infty$ supremum norm `‖v‖ = sup_k |v k|`. -/
def quadratureSnapshot (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (p : Param) : Fin N_q → ℝ :=
  fun k ↦ s (X k) p
theorem quadratureSnapshot_def (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (p : Param) :
    quadratureSnapshot s X p = fun k ↦ s (X k) p := rfl
@[simp, grind =] theorem quadratureSnapshot_apply (s : Ω → Param → ℝ) (X : Fin N_q → Ω)
    (p : Param) (k : Fin N_q) : quadratureSnapshot s X p k = s (X k) p := rfl

/-- EIM basis matrix $\mathbb{Q}_n \in M_{N_q \times n}(\mathbb{R})$ with columns `ρ j`. -/
def eimBasisMatrix (ρ : Fin n → Fin N_q → ℝ) : Matrix (Fin N_q) (Fin n) ℝ :=
  Matrix.of fun k j ↦ ρ j k
theorem eimBasisMatrix_def (ρ : Fin n → Fin N_q → ℝ) :
    eimBasisMatrix ρ = Matrix.of fun k j ↦ ρ j k := rfl
@[simp, grind =] theorem eimBasisMatrix_apply (ρ : Fin n → Fin N_q → ℝ) (k : Fin N_q)
    (j : Fin n) : eimBasisMatrix ρ k j = ρ j k := rfl
@[simp, grind =] theorem eimBasisMatrix_col (ρ : Fin n → Fin N_q → ℝ) (j : Fin n) :
    (eimBasisMatrix ρ).col j = ρ j := by ext k; rfl
/-- Matrix-vector multiplication by `eimBasisMatrix ρ` expands `β` as $\sum_j \beta_j \rho_j$. -/
theorem eimBasisMatrix_mulVec (ρ : Fin n → Fin N_q → ℝ) (β : Fin n → ℝ) :
    eimBasisMatrix ρ *ᵥ β = ∑ j : Fin n, β j • ρ j := by
  ext k
  simp only [Matrix.mulVec, dotProduct, eimBasisMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Restricted EIM interpolation matrix $\mathbb{Q}_{I_n} \in M_{n \times n}(\mathbb{R})$ obtained
by restricting `eimBasisMatrix ρ` to rows `I : Fin n → Fin N_q`. -/
def eimRestrictedMatrix (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l j ↦ ρ j (I l)
theorem eimRestrictedMatrix_def (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) :
    eimRestrictedMatrix ρ I = Matrix.of fun l j ↦ ρ j (I l) := rfl
@[simp, grind =] theorem eimRestrictedMatrix_apply (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (l j : Fin n) : eimRestrictedMatrix ρ I l j = ρ j (I l) := rfl
/-- Bridge identifying `eimRestrictedMatrix ρ I` with
`(Matrix.deimSelectionMatrix I)ᵀ * eimBasisMatrix ρ`. -/
theorem eimRestrictedMatrix_eq_transpose_deimSelectionMatrix_mul
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) :
    eimRestrictedMatrix ρ I = (Matrix.deimSelectionMatrix I)ᵀ * eimBasisMatrix ρ := by
  rw [Matrix.transpose_deimSelectionMatrix_mul]
  ext l j
  simp only [eimRestrictedMatrix_apply, Matrix.submatrix_apply, id_eq, eimBasisMatrix_apply]

/-- Restriction $\mathbf{v}_{I_n} = v \circ I \in \mathbb{R}^n$ of `v : Fin N_q → ℝ` to `I`. -/
def eimRestrictedVec (v : Fin N_q → ℝ) (I : Fin n → Fin N_q) : Fin n → ℝ := v ∘ I
theorem eimRestrictedVec_def (v : Fin N_q → ℝ) (I : Fin n → Fin N_q) :
    eimRestrictedVec v I = v ∘ I := rfl
@[simp, grind =] theorem eimRestrictedVec_apply (v : Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (l : Fin n) : eimRestrictedVec v I l = v (I l) := rfl
/-- Bridge identifying `eimRestrictedVec v I` with `(Matrix.deimSelectionMatrix I)ᵀ *ᵥ v`. -/
theorem eimRestrictedVec_eq_transpose_deimSelectionMatrix_mulVec
    (v : Fin N_q → ℝ) (I : Fin n → Fin N_q) :
    eimRestrictedVec v I = (Matrix.deimSelectionMatrix I)ᵀ *ᵥ v := by
  rw [Matrix.transpose_deimSelectionMatrix_mulVec, eimRestrictedVec_def]
/-- Restricting $\sum_j \beta_j \rho_j$ to `I` equals `eimRestrictedMatrix ρ I *ᵥ β`. -/
theorem eimRestrictedVec_sum_smul (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) (β : Fin n → ℝ) :
    eimRestrictedVec (∑ j : Fin n, β j • ρ j) I = eimRestrictedMatrix ρ I *ᵥ β := by
  ext l
  simp only [eimRestrictedVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, eimRestrictedMatrix_apply, mul_comm]

/-- EIM coefficient vector $\boldsymbol{\beta}(v) = \mathbb{Q}_{I_n}^{-1} \mathbf{v}_{I_n}$. -/
noncomputable def eimCoeffs (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (v : Fin N_q → ℝ) : Fin n → ℝ := (eimRestrictedMatrix ρ I)⁻¹ *ᵥ eimRestrictedVec v I
theorem eimCoeffs_def (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) (v : Fin N_q → ℝ) :
    eimCoeffs ρ I v = (eimRestrictedMatrix ρ I)⁻¹ *ᵥ eimRestrictedVec v I := rfl

/-- EIM approximation $\mathbf{s}^n(p) = \sum_{j=1}^n \beta_j(p) \rho_j$ of a parametrized
snapshot map `s_vec : Param → Fin N_q → ℝ`. -/
noncomputable def eimApprox (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) : Fin N_q → ℝ :=
  ∑ j : Fin n, eimCoeffs ρ I (s_vec p) j • ρ j
theorem eimApprox_def (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    eimApprox ρ I s_vec p = ∑ j : Fin n, eimCoeffs ρ I (s_vec p) j • ρ j := rfl
@[simp, grind =] theorem eimApprox_apply (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) (k : Fin N_q) :
    eimApprox ρ I s_vec p k = ∑ j : Fin n, eimCoeffs ρ I (s_vec p) j * ρ j k := by
  simp only [eimApprox_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Matrix form $\mathbf{s}^n(p) = \mathbb{Q}_n \mathbb{Q}_{I_n}^{-1} \mathbf{s}_{I_n}(p)$. -/
theorem eimApprox_eq_mul_inv_mulVec (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    eimApprox ρ I s_vec p =
      (eimBasisMatrix ρ * (eimRestrictedMatrix ρ I)⁻¹) *ᵥ eimRestrictedVec (s_vec p) I := by
  rw [eimApprox_def, ← eimBasisMatrix_mulVec, eimCoeffs_def, Matrix.mulVec_mulVec]

/-- Bridge identifying `eimApprox ρ I s_vec p` with the Layer 3 oblique DEIM projector
`Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)` applied to `s_vec p`. -/
theorem eimApprox_eq_deimProj_mulVec (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    eimApprox ρ I s_vec p =
      Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I) *ᵥ s_vec p := by
  calc eimApprox ρ I s_vec p
      = (eimBasisMatrix ρ * (eimRestrictedMatrix ρ I)⁻¹) *ᵥ eimRestrictedVec (s_vec p) I :=
        eimApprox_eq_mul_inv_mulVec ρ I s_vec p
    _ = (eimBasisMatrix ρ * ((Matrix.deimSelectionMatrix I)ᵀ * eimBasisMatrix ρ)⁻¹) *ᵥ
          ((Matrix.deimSelectionMatrix I)ᵀ *ᵥ s_vec p) := by
        rw [eimRestrictedMatrix_eq_transpose_deimSelectionMatrix_mul,
          eimRestrictedVec_eq_transpose_deimSelectionMatrix_mulVec]
    _ = Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I) *ᵥ s_vec p := by
        rw [Matrix.deimProj_def, Matrix.mulVec_mulVec]

/-- Subtracting `eimApprox ρ I s_vec p` from `s_vec p` equals `(1 - Π) *ᵥ s_vec p` for
`Π = Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)`. -/
theorem sub_eimApprox_eq_one_sub_deimProj_mulVec (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    s_vec p - eimApprox ρ I s_vec p =
      (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)) *ᵥ s_vec p := by
  rw [eimApprox_eq_deimProj_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Every EIM approximation vector lies in `Submodule.span ℝ (Set.range ρ)`. -/
theorem eimApprox_mem_span (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    eimApprox ρ I s_vec p ∈ Submodule.span ℝ (Set.range ρ) := by
  rw [eimApprox_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Membership in `Submodule.span ℝ (Set.range ρ)` iff lying in the column range of
`eimBasisMatrix ρ`. -/
theorem mem_span_range_iff_exists_eimBasisMatrix_mulVec {ρ : Fin n → Fin N_q → ℝ}
    {w : Fin N_q → ℝ} :
    w ∈ Submodule.span ℝ (Set.range ρ) ↔ ∃ c : Fin n → ℝ, eimBasisMatrix ρ *ᵥ c = w := by
  rw [Submodule.mem_span_range_iff_exists_fun ℝ]
  exact exists_congr fun c ↦ by rw [eimBasisMatrix_mulVec]

/-- When `eimRestrictedMatrix ρ I` is invertible, `eimCoeffs ρ I (s_vec p)` solves
$\mathbb{Q}_{I_n} \boldsymbol{\beta}(p) = \mathbf{s}_{I_n}(p)$. -/
theorem eimRestrictedMatrix_mulVec_eimCoeffs {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    eimRestrictedMatrix ρ I *ᵥ eimCoeffs ρ I (s_vec p) = eimRestrictedVec (s_vec p) I := by
  rw [eimCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Under `IsUnit (eimRestrictedMatrix ρ I)`, `β` solves
$\mathbb{Q}_{I_n} \boldsymbol{\beta} = \mathbf{s}_{I_n}(p)$ iff `β = eimCoeffs ρ I (s_vec p)`. -/
theorem eimRestrictedMatrix_mulVec_eq_iff {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param)
    (β : Fin n → ℝ) :
    eimRestrictedMatrix ρ I *ᵥ β = eimRestrictedVec (s_vec p) I ↔
      β = eimCoeffs ρ I (s_vec p) := by
  refine ⟨fun hβ ↦ ?_, ?_⟩
  · have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    calc β = ((eimRestrictedMatrix ρ I)⁻¹ * eimRestrictedMatrix ρ I) *ᵥ β := by
            rw [hinv, Matrix.one_mulVec]
      _ = (eimRestrictedMatrix ρ I)⁻¹ *ᵥ (eimRestrictedMatrix ρ I *ᵥ β) :=
            (Matrix.mulVec_mulVec ..).symm
      _ = eimCoeffs ρ I (s_vec p) := by rw [hβ, eimCoeffs_def]
  · rintro rfl; exact eimRestrictedMatrix_mulVec_eimCoeffs hU s_vec p

/-- Unique solvability of $\mathbb{Q}_{I_n} \boldsymbol{\beta} = \mathbf{s}_{I_n}(p)$ under
`IsUnit (eimRestrictedMatrix ρ I)`. -/
theorem existsUnique_eimRestrictedMatrix_mulVec {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param) :
    ∃! β : Fin n → ℝ, eimRestrictedMatrix ρ I *ᵥ β = eimRestrictedVec (s_vec p) I :=
  ⟨eimCoeffs ρ I (s_vec p), eimRestrictedMatrix_mulVec_eimCoeffs hU s_vec p,
    fun _ hβ ↦ (eimRestrictedMatrix_mulVec_eq_iff hU s_vec p _).mp hβ⟩

/-- Exact node interpolation at every selected quadrature index `I l` when
`eimRestrictedMatrix ρ I` is invertible. -/
theorem eimApprox_interp_eq {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param)
    (l : Fin n) : eimApprox ρ I s_vec p (I l) = s_vec p (I l) := by
  have hInv : IsUnit ((Matrix.deimSelectionMatrix I)ᵀ * eimBasisMatrix ρ) := by
    rwa [← eimRestrictedMatrix_eq_transpose_deimSelectionMatrix_mul]
  have hvec := Matrix.deimProj_interp_eq hInv (s_vec p)
  rw [← eimApprox_eq_deimProj_mulVec, ← eimRestrictedVec_eq_transpose_deimSelectionMatrix_mulVec,
    ← eimRestrictedVec_eq_transpose_deimSelectionMatrix_mulVec] at hvec
  exact congrFun hvec l

/-- Explicit sum form $\sum_{j=1}^n \beta_j(p) \rho_j(x_{i_\ell}) = \mathbf{s}_{i_\ell}(p)$. -/
theorem sum_eimCoeffs_mul_eq_of_isUnit {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param)
    (l : Fin n) : ∑ j : Fin n, eimCoeffs ρ I (s_vec p) j * ρ j (I l) = s_vec p (I l) := by
  rw [← eimApprox_apply]; exact eimApprox_interp_eq hU s_vec p l

/-- Exact reproduction on `Submodule.span ℝ (Set.range ρ)` when `eimRestrictedMatrix ρ I` is
invertible. -/
theorem eimApprox_eq_self_of_mem_span {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) {s_vec : Param → Fin N_q → ℝ} {p : Param}
    (hs : s_vec p ∈ Submodule.span ℝ (Set.range ρ)) :
    eimApprox ρ I s_vec p = s_vec p := by
  obtain ⟨c, hc⟩ := mem_span_range_iff_exists_eimBasisMatrix_mulVec.mp hs
  have hInv : IsUnit ((Matrix.deimSelectionMatrix I)ᵀ * eimBasisMatrix ρ) := by
    rwa [← eimRestrictedMatrix_eq_transpose_deimSelectionMatrix_mul]
  rw [eimApprox_eq_deimProj_mulVec, ← hc, Matrix.deimProj_mulVec_of_mem_range hInv c]

/-- Quadrature-node EIM remainder
$e_{\mathrm{EIM}}(x_k, p) = s(x_k, p) - \sum_{j=1}^n \beta_j(p) \rho_{j, k}$. -/
noncomputable def eimQuadratureError (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (k : Fin N_q) (p : Param) : ℝ :=
  s (X k) p - ∑ j : Fin n, eimCoeffs ρ I (quadratureSnapshot s X p) j * ρ j k
theorem eimQuadratureError_def (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (k : Fin N_q) (p : Param) :
    eimQuadratureError ρ I s X k p =
      s (X k) p - ∑ j : Fin n, eimCoeffs ρ I (quadratureSnapshot s X p) j * ρ j k := rfl
@[simp, grind =] theorem eimQuadratureError_eq_sub (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (k : Fin N_q) (p : Param) :
    eimQuadratureError ρ I s X k p =
      quadratureSnapshot s X p k - eimApprox ρ I (quadratureSnapshot s X) p k := by
  rw [eimQuadratureError_def, quadratureSnapshot_apply, eimApprox_apply]
/-- Affine remainder decomposition on quadrature nodes. -/
theorem quadrature_affine_decomp (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (k : Fin N_q) (p : Param) :
    s (X k) p =
      ∑ j : Fin n, eimCoeffs ρ I (quadratureSnapshot s X p) j * ρ j k +
        eimQuadratureError ρ I s X k p := by rw [eimQuadratureError_def]; ring
/-- Uniform quadrature error tolerance bound: if the discrete
$L^\infty$ EIM error over `P` is at most `ε`, then every nodal error on `P` is at most `ε`. -/
theorem abs_eimQuadratureError_le_of_norm_le {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    {s : Ω → Param → ℝ} {X : Fin N_q → Ω} {P : Set Param} {ε : ℝ}
    (hε : ∀ p ∈ P, ‖quadratureSnapshot s X p - eimApprox ρ I (quadratureSnapshot s X) p‖ ≤ ε) :
    ∀ p ∈ P, ∀ k : Fin N_q, |eimQuadratureError ρ I s X k p| ≤ ε := fun p hp k ↦ by
  rw [eimQuadratureError_eq_sub, ← Pi.sub_apply, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (quadratureSnapshot s X p - eimApprox ρ I (quadratureSnapshot s X) p)
    k).trans (hε p hp)

/-- Spatial EIM remainder $e_{\mathrm{EIM}}(x, p) = s(x, p) - \sum_{j=1}^n \beta_j(p) \rho_j(x)$
for spatial basis functions `ρ_fn : Fin n → Ω → ℝ` sampled on `X : Fin N_q → Ω`. -/
noncomputable def eimError (ρ_fn : Fin n → Ω → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (x : Ω) (p : Param) : ℝ :=
  s x p - ∑ j : Fin n,
    eimCoeffs (fun j k ↦ ρ_fn j (X k)) I (quadratureSnapshot s X p) j * ρ_fn j x
theorem eimError_def (ρ_fn : Fin n → Ω → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (x : Ω) (p : Param) :
    eimError ρ_fn I s X x p =
      s x p - ∑ j : Fin n,
        eimCoeffs (fun j k ↦ ρ_fn j (X k)) I (quadratureSnapshot s X p) j * ρ_fn j x := rfl
/-- Spatial affine remainder decomposition on `Ω × Param`. -/
theorem eim_affine_decomp (ρ_fn : Fin n → Ω → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (x : Ω) (p : Param) :
    s x p = ∑ j : Fin n,
      eimCoeffs (fun j k ↦ ρ_fn j (X k)) I (quadratureSnapshot s X p) j * ρ_fn j x +
        eimError ρ_fn I s X x p := by rw [eimError_def]; ring
@[simp] theorem eimError_apply_quadratureNode (ρ_fn : Fin n → Ω → ℝ) (I : Fin n → Fin N_q)
    (s : Ω → Param → ℝ) (X : Fin N_q → Ω) (k : Fin N_q) (p : Param) :
    eimError ρ_fn I s X (X k) p =
      eimQuadratureError (fun j m ↦ ρ_fn j (X m)) I s X k p := rfl

/-- Oblique residual identity: when `eimRestrictedMatrix ρ I` is invertible and
`w ∈ Submodule.span ℝ (Set.range ρ)`, `s_vec p - eimApprox ρ I s_vec p = (1 - Π) *ᵥ (s_vec p - w)`
for `Π = Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)`. -/
theorem sub_eimApprox_eq_one_sub_deimProj_mulVec_sub {ρ : Fin n → Fin N_q → ℝ}
    {I : Fin n → Fin N_q} (hU : IsUnit (eimRestrictedMatrix ρ I))
    (s_vec : Param → Fin N_q → ℝ) (p : Param) {w : Fin N_q → ℝ}
    (hw : w ∈ Submodule.span ℝ (Set.range ρ)) :
    s_vec p - eimApprox ρ I s_vec p =
      (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)) *ᵥ
        (s_vec p - w) := by
  obtain ⟨c, hc⟩ := mem_span_range_iff_exists_eimBasisMatrix_mulVec.mp hw
  have hInv : IsUnit ((Matrix.deimSelectionMatrix I)ᵀ * eimBasisMatrix ρ) := by
    rwa [← eimRestrictedMatrix_eq_transpose_deimSelectionMatrix_mul]
  let projM := Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)
  have hPw : projM *ᵥ w = w := by rw [← hc]; exact Matrix.deimProj_mulVec_of_mem_range hInv c
  rw [eimApprox_eq_deimProj_mulVec, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, hPw, sub_self, sub_zero]

/-- **$L^\infty$ Lebesgue constant quasi-optimality bound**: whenever `eimRestrictedMatrix ρ I` is
invertible and `w ∈ Submodule.span ℝ (Set.range ρ)`, the supremum-norm EIM error is bounded by the
induced $L^\infty$ operator norm of `1 - Π` times `‖s_vec p - w‖`. -/
theorem norm_sub_eimApprox_le_opNorm_mul {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param)
    {w : Fin N_q → ℝ} (hw : w ∈ Submodule.span ℝ (Set.range ρ)) :
    ‖s_vec p - eimApprox ρ I s_vec p‖ ≤
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLin' (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))‖ *
        ‖s_vec p - w‖ := by
  rw [sub_eimApprox_eq_one_sub_deimProj_mulVec_sub hU s_vec p hw]
  let L := LinearMap.toContinuousLinearMap
    (Matrix.toLin' (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))
  exact L.le_opNorm (s_vec p - w)

/-- **Barrault--Maday--Nguyen--Patera `(1 + Λ_n)` quasi-optimality bound**: whenever
`eimRestrictedMatrix ρ I` is invertible and `w ∈ Submodule.span ℝ (Set.range ρ)`,
`‖s_vec p - eimApprox ρ I s_vec p‖ ≤ (1 + Λ_n) * ‖s_vec p - w‖` where `Λ_n` is the $L^\infty$
operator norm of `Π = Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)`. -/
theorem norm_sub_eimApprox_le_one_add_opNorm_mul {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    (hU : IsUnit (eimRestrictedMatrix ρ I)) (s_vec : Param → Fin N_q → ℝ) (p : Param)
    {w : Fin N_q → ℝ} (hw : w ∈ Submodule.span ℝ (Set.range ρ)) :
    ‖s_vec p - eimApprox ρ I s_vec p‖ ≤
      (1 + ‖LinearMap.toContinuousLinearMap
        (Matrix.toLin' (Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))‖) *
        ‖s_vec p - w‖ := by
  refine (norm_sub_eimApprox_le_opNorm_mul hU s_vec p hw).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  let projM := Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)
  let LP := LinearMap.toContinuousLinearMap (Matrix.toLin' projM)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(1 - projM) *ᵥ v‖ ≤ (1 + ‖LP‖) * ‖v‖
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hLPv : ‖projM *ᵥ v‖ ≤ ‖LP‖ * ‖v‖ := LP.le_opNorm v
  exact (norm_sub_le v (projM *ᵥ v)).trans (by linarith)

end QuadratureAndOperators

/-! ### 2. Recursive EIM Magic-Point & Basis Construction and COP Loss Properties -/

section GreedyConstruction

variable {Param : Type*} {N_q n : ℕ}

/-- Step-`m` EIM residual vector
$\mathrm{res}_m = \mathbf{s}(p_m) - \mathbf{s}^m(p_m) \in \mathbb{R}^{N_q}$ computed against the
`m`-term prefix basis `ρ ∘ Fin.castLE m.isLt.le` and prefix magic points
`I ∘ Fin.castLE m.isLt.le`. -/
noncomputable def eimStepResidual (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param)
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) (m : Fin n) : Fin N_q → ℝ :=
  s_vec (p_seq m) -
    eimApprox (ρ ∘ Fin.castLE m.isLt.le) (I ∘ Fin.castLE m.isLt.le) s_vec (p_seq m)
theorem eimStepResidual_def (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param)
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) (m : Fin n) :
    eimStepResidual s_vec p_seq ρ I m =
      s_vec (p_seq m) -
        eimApprox (ρ ∘ Fin.castLE m.isLt.le) (I ∘ Fin.castLE m.isLt.le) s_vec (p_seq m) := rfl
/-- At `m = ⟨0, hn⟩`, the prefix approximation vanishes and the residual equals
$\mathbf{s}(p_1)$. -/
@[simp] theorem eimStepResidual_zero (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param)
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) (hn : 0 < n) :
    eimStepResidual s_vec p_seq ρ I ⟨0, hn⟩ = s_vec (p_seq ⟨0, hn⟩) := by
  ext k; simp [eimStepResidual_def, eimApprox_def]
/-- Prefix consistency of `eimStepResidual` along `Fin.castSucc : Fin k → Fin (k + 1)`. -/
theorem eimStepResidual_castSucc {k : ℕ} (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin (k + 1) → Param) (ρ : Fin (k + 1) → Fin N_q → ℝ)
    (I : Fin (k + 1) → Fin N_q) (m : Fin k) :
    eimStepResidual s_vec p_seq ρ I m.castSucc =
      eimStepResidual s_vec (p_seq ∘ Fin.castSucc) (ρ ∘ Fin.castSucc) (I ∘ Fin.castSucc) m := rfl
/-- At `Fin.last k`, `eimStepResidual` is the residual against the `k`-step EIM approximation. -/
theorem eimStepResidual_last {k : ℕ} (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin (k + 1) → Param) (ρ : Fin (k + 1) → Fin N_q → ℝ)
    (I : Fin (k + 1) → Fin N_q) :
    eimStepResidual s_vec p_seq ρ I (Fin.last k) =
      s_vec (p_seq (Fin.last k)) -
        eimApprox (ρ ∘ Fin.castSucc) (I ∘ Fin.castSucc) s_vec (p_seq (Fin.last k)) := by
  rw [eimStepResidual_def]
  have hcast : Fin.castLE (Fin.last k).isLt.le = (Fin.castSucc : Fin k → Fin (k + 1)) :=
    funext fun _ ↦ Fin.ext rfl
  rw [hcast]

/-- Relational predicate asserting that magic-point indices `I : Fin n → Fin N_q`, pivots
`r : Fin n → ℝ`, and basis vectors `ρ : Fin n → Fin N_q → ℝ` form a greedy EIM system for
`s_vec : Param → Fin N_q → ℝ` along selected parameters `p_seq : Fin n → Param` (allowing any
tie-breaking choice of `I m` maximizing `k ↦ |res_m k|`). -/
def IsEimGreedySystem (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param)
    (I : Fin n → Fin N_q) (r : Fin n → ℝ) (ρ : Fin n → Fin N_q → ℝ) : Prop :=
  ∀ m : Fin n,
    (∀ k : Fin N_q,
      |eimStepResidual s_vec p_seq ρ I m k| ≤ |eimStepResidual s_vec p_seq ρ I m (I m)|) ∧
    r m = eimStepResidual s_vec p_seq ρ I m (I m) ∧
    ρ m = (r m)⁻¹ • eimStepResidual s_vec p_seq ρ I m
theorem isEimGreedySystem_def (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param)
    (I : Fin n → Fin N_q) (r : Fin n → ℝ) (ρ : Fin n → Fin N_q → ℝ) :
    IsEimGreedySystem s_vec p_seq I r ρ ↔
      ∀ m : Fin n,
        (∀ k : Fin N_q,
          |eimStepResidual s_vec p_seq ρ I m k| ≤ |eimStepResidual s_vec p_seq ρ I m (I m)|) ∧
        r m = eimStepResidual s_vec p_seq ρ I m (I m) ∧
        ρ m = (r m)⁻¹ • eimStepResidual s_vec p_seq ρ I m := Iff.rfl
@[simp, grind =] theorem isEimGreedySystem_iff (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin n → Param) (I : Fin n → Fin N_q) (r : Fin n → ℝ) (ρ : Fin n → Fin N_q → ℝ) :
    IsEimGreedySystem s_vec p_seq I r ρ ↔
      ∀ m : Fin n,
        (∀ k : Fin N_q,
          |eimStepResidual s_vec p_seq ρ I m k| ≤ |eimStepResidual s_vec p_seq ρ I m (I m)|) ∧
        r m = eimStepResidual s_vec p_seq ρ I m (I m) ∧
        ρ m = (r m)⁻¹ • eimStepResidual s_vec p_seq ρ I m := Iff.rfl
/-- Restricting a `(k + 1)`-step greedy EIM system along `Fin.castSucc` yields a `k`-step greedy
EIM system. -/
theorem IsEimGreedySystem.init {k : ℕ} {s_vec : Param → Fin N_q → ℝ}
    {p_seq : Fin (k + 1) → Param} {I : Fin (k + 1) → Fin N_q} {r : Fin (k + 1) → ℝ}
    {ρ : Fin (k + 1) → Fin N_q → ℝ} (hG : IsEimGreedySystem s_vec p_seq I r ρ) :
    IsEimGreedySystem s_vec (p_seq ∘ Fin.castSucc) (I ∘ Fin.castSucc) (r ∘ Fin.castSucc)
      (ρ ∘ Fin.castSucc) := fun m ↦ by
  simpa only [Function.comp_apply, eimStepResidual_castSucc] using hG m.castSucc

/-- Canonical constructive recursive EIM magic-point, pivot, and basis builder using
`Matrix.deimArgmax` on `Fin N_q` (`[NeZero N_q]`). -/
noncomputable def eimConstruct [NeZero N_q] (s_vec : Param → Fin N_q → ℝ) :
    {m : ℕ} → (Fin m → Param) → (Fin m → Fin N_q) × (Fin m → ℝ) × (Fin m → Fin N_q → ℝ)
  | 0, _ => (Fin.elim0, Fin.elim0, Fin.elim0)
  | k + 1, p_seq =>
    let prev := eimConstruct s_vec (p_seq ∘ Fin.castSucc)
    let res := s_vec (p_seq (Fin.last k)) - eimApprox prev.2.2 prev.1 s_vec (p_seq (Fin.last k))
    let i_new := Matrix.deimArgmax res
    let r_new := res i_new
    (Fin.snoc prev.1 i_new, Fin.snoc prev.2.1 r_new, Fin.snoc prev.2.2 (r_new⁻¹ • res))
/-- Magic-point index tuple `I : Fin n → Fin N_q` constructed by `ReducedOrder.eimConstruct`. -/
noncomputable def eimIndices [NeZero N_q] (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin n → Param) : Fin n → Fin N_q := (eimConstruct s_vec p_seq).1
theorem eimIndices_def [NeZero N_q] (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param) :
    eimIndices s_vec p_seq = (eimConstruct s_vec p_seq).1 := rfl
/-- Pivot sequence `r : Fin n → ℝ` constructed by `ReducedOrder.eimConstruct`. -/
noncomputable def eimPivots [NeZero N_q] (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin n → Param) : Fin n → ℝ := (eimConstruct s_vec p_seq).2.1
theorem eimPivots_def [NeZero N_q] (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param) :
    eimPivots s_vec p_seq = (eimConstruct s_vec p_seq).2.1 := rfl
/-- Normalized EIM basis tuple `ρ : Fin n → Fin N_q → ℝ` constructed by
`ReducedOrder.eimConstruct`. -/
noncomputable def eimBasis [NeZero N_q] (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin n → Param) : Fin n → Fin N_q → ℝ := (eimConstruct s_vec p_seq).2.2
theorem eimBasis_def [NeZero N_q] (s_vec : Param → Fin N_q → ℝ) (p_seq : Fin n → Param) :
    eimBasis s_vec p_seq = (eimConstruct s_vec p_seq).2.2 := rfl
@[simp] theorem eimConstruct_zero [NeZero N_q] (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin 0 → Param) : eimConstruct s_vec p_seq = (Fin.elim0, Fin.elim0, Fin.elim0) := rfl
/-- Recursive step equation for `eimIndices`, `eimPivots`, and `eimBasis`. -/
theorem eimConstruct_succ [NeZero N_q] {k : ℕ} (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin (k + 1) → Param) :
    let I_prev := eimIndices s_vec (p_seq ∘ Fin.castSucc)
    let r_prev := eimPivots s_vec (p_seq ∘ Fin.castSucc)
    let ρ_prev := eimBasis s_vec (p_seq ∘ Fin.castSucc)
    let res := s_vec (p_seq (Fin.last k)) - eimApprox ρ_prev I_prev s_vec (p_seq (Fin.last k))
    let i_new := Matrix.deimArgmax res
    let r_new := res i_new
    eimIndices s_vec p_seq = Fin.snoc I_prev i_new ∧
      eimPivots s_vec p_seq = Fin.snoc r_prev r_new ∧
      eimBasis s_vec p_seq = Fin.snoc ρ_prev (r_new⁻¹ • res) := ⟨rfl, rfl, rfl⟩

/-- `ReducedOrder.eimConstruct` satisfies `ReducedOrder.IsEimGreedySystem` for any `[NeZero N_q]`
and any parameter sequence `p_seq : Fin n → Param`. -/
theorem isEimGreedySystem_eimConstruct [NeZero N_q] (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin n → Param) :
    IsEimGreedySystem s_vec p_seq (eimIndices s_vec p_seq) (eimPivots s_vec p_seq)
      (eimBasis s_vec p_seq) := by
  induction n with
  | zero => exact fun m ↦ m.elim0
  | succ k ih =>
    obtain ⟨hI_eq, hr_eq, hρ_eq⟩ := eimConstruct_succ s_vec p_seq
    let p' := p_seq ∘ Fin.castSucc
    let res := s_vec (p_seq (Fin.last k)) -
      eimApprox (eimBasis s_vec p') (eimIndices s_vec p') s_vec (p_seq (Fin.last k))
    have hI_init : eimIndices s_vec p_seq ∘ Fin.castSucc = eimIndices s_vec p' := by
      rw [hI_eq]; funext j; simp only [Function.comp_apply, Fin.snoc_castSucc]; rfl
    have hρ_init : eimBasis s_vec p_seq ∘ Fin.castSucc = eimBasis s_vec p' := by
      rw [hρ_eq]; funext j; simp only [Function.comp_apply, Fin.snoc_castSucc]; rfl
    intro m; refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · have hres : eimStepResidual s_vec p_seq (eimBasis s_vec p_seq)
          (eimIndices s_vec p_seq) (Fin.last k) = res := by
        rw [eimStepResidual_last, hI_init, hρ_init]
      have hI_last : eimIndices s_vec p_seq (Fin.last k) = Matrix.deimArgmax res := by
        rw [hI_eq, Fin.snoc_last]
      have hr_last : eimPivots s_vec p_seq (Fin.last k) = res (Matrix.deimArgmax res) := by
        rw [hr_eq, Fin.snoc_last]
      have hρ_last : eimBasis s_vec p_seq (Fin.last k) =
          (eimPivots s_vec p_seq (Fin.last k))⁻¹ • res := by
        rw [hρ_eq, Fin.snoc_last, hr_last]
      rw [hres, hI_last]
      exact ⟨fun i ↦ Matrix.le_abs_deimArgmax res i, hr_last, hρ_last⟩
    · have hres : eimStepResidual s_vec p_seq (eimBasis s_vec p_seq)
          (eimIndices s_vec p_seq) m'.castSucc =
          eimStepResidual s_vec p' (eimBasis s_vec p') (eimIndices s_vec p') m' := by
        rw [eimStepResidual_castSucc, hI_init, hρ_init]
      rw [hres, hI_eq, hr_eq, hρ_eq, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ih p' m'

/-- Unconditional existence of a greedy EIM system whenever `[NeZero N_q]`. -/
theorem exists_isEimGreedySystem [NeZero N_q] (s_vec : Param → Fin N_q → ℝ)
    (p_seq : Fin n → Param) :
    ∃ (I : Fin n → Fin N_q) (r : Fin n → ℝ) (ρ : Fin n → Fin N_q → ℝ),
      IsEimGreedySystem s_vec p_seq I r ρ :=
  ⟨eimIndices s_vec p_seq, eimPivots s_vec p_seq, eimBasis s_vec p_seq,
    isEimGreedySystem_eimConstruct s_vec p_seq⟩

end GreedyConstruction

section GreedySystemProperties

variable {Param : Type*} {N_q n : ℕ} {s_vec : Param → Fin N_q → ℝ} {p_seq : Fin n → Param}
  {I : Fin n → Fin N_q} {r : Fin n → ℝ} {ρ : Fin n → Fin N_q → ℝ}

private lemma isEimGreedySystem_core_of_pivots_ne_zero
    (hG : IsEimGreedySystem s_vec p_seq I r ρ) (hr : ∀ m : Fin n, r m ≠ 0) :
    (∀ l j : Fin n, l < j → ρ j (I l) = 0) ∧ (∀ j : Fin n, ρ j (I j) = 1) ∧
      (eimRestrictedMatrix ρ I).det = 1 ∧
      Submodule.span ℝ (Set.range ρ) =
        Submodule.span ℝ (Set.range fun j : Fin n ↦ s_vec (p_seq j)) ∧
      LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j)) := by
  induction n with
  | zero =>
    exact ⟨fun l ↦ l.elim0, fun j ↦ j.elim0, by simp [Matrix.det_isEmpty], by simp,
      linearIndependent_empty_type⟩
  | succ k ih =>
    let p' := p_seq ∘ Fin.castSucc; let I' := I ∘ Fin.castSucc; let ρ' := ρ ∘ Fin.castSucc
    obtain ⟨hlt', hdiag', hdet', hspan', hli'⟩ := ih hG.init (fun m ↦ hr m.castSucc)
    have hU' : IsUnit (eimRestrictedMatrix ρ' I') :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet']; exact isUnit_one)
    have hres_eq := eimStepResidual_last s_vec p_seq ρ I
    obtain ⟨_, hr_last, hρ_last⟩ := hG (Fin.last k)
    have hr_ne : r (Fin.last k) ≠ 0 := hr (Fin.last k)
    have hlt : ∀ l j : Fin (k + 1), l < j → ρ j (I l) = 0 := by
      intro l j; revert l
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro l <;>
        refine Fin.lastCases ?_ (fun l' ↦ ?_) l <;> intro hlj
      · exact (lt_irrefl _ hlj).elim
      · have hzero : eimStepResidual s_vec p_seq ρ I (Fin.last k) (I' l') = 0 := by
          rw [hres_eq, Pi.sub_apply, eimApprox_interp_eq hU' s_vec (p_seq (Fin.last k)) l',
            sub_self]
        change ρ (Fin.last k) (I' l') = 0
        rw [hρ_last, Pi.smul_apply, smul_eq_mul, hzero, mul_zero]
      · exact (not_lt_of_gt (Fin.castSucc_lt_last j') hlj).elim
      · exact hlt' l' j' (Fin.castSucc_lt_castSucc_iff.mp hlj)
    have hdiag : ∀ j : Fin (k + 1), ρ j (I j) = 1 := fun j ↦
      Fin.lastCases
        (by rw [hρ_last, Pi.smul_apply, smul_eq_mul, ← hr_last]; exact inv_mul_cancel₀ hr_ne)
        (fun j' ↦ hdiag' j') j
    have hLower : (eimRestrictedMatrix ρ I).IsLowerTriangular := fun l j hlj ↦ hlt l j hlj
    have hdet : (eimRestrictedMatrix ρ I).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular _ hLower]
      exact (Finset.prod_congr rfl fun j _ ↦ hdiag j).trans Finset.prod_const_one
    have hspan_ρ_le : Submodule.span ℝ (Set.range ρ') ≤ Submodule.span ℝ (Set.range ρ) :=
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
    have hspan_p_le : Submodule.span ℝ (Set.range fun j : Fin k ↦ s_vec (p' j)) ≤
        Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ s_vec (p_seq j)) :=
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
    have happrox_mem :
        eimApprox ρ' I' s_vec (p_seq (Fin.last k)) ∈ Submodule.span ℝ (Set.range ρ') :=
      eimApprox_mem_span ρ' I' s_vec (p_seq (Fin.last k))
    have hspan : Submodule.span ℝ (Set.range ρ) =
        Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ s_vec (p_seq j)) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨j, rfl⟩; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [hρ_last, hres_eq]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span ⟨Fin.last k, rfl⟩) (hspan_p_le (hspan' ▸ happrox_mem)))
        · exact hspan_p_le (hspan' ▸ Submodule.subset_span ⟨j', rfl⟩)
      · rintro _ ⟨j, rfl⟩; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · dsimp only
          have hrec : s_vec (p_seq (Fin.last k)) =
              r (Fin.last k) • ρ (Fin.last k) + eimApprox ρ' I' s_vec (p_seq (Fin.last k)) := by
            rw [hρ_last, smul_smul, mul_inv_cancel₀ hr_ne, one_smul, hres_eq, sub_add_cancel]
          rw [hrec]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, rfl⟩))
            (hspan_ρ_le happrox_mem)
        · exact hspan_ρ_le (hspan'.symm ▸ Submodule.subset_span ⟨j', rfl⟩)
    have hli : LinearIndependent ℝ (fun j : Fin (k + 1) ↦ s_vec (p_seq j)) := by
      rw [linearIndependent_finSucc']
      refine ⟨hli', fun hmem ↦ hr_ne ?_⟩
      have heq := eimApprox_eq_self_of_mem_span hU' (hspan' ▸ hmem)
      have hres0 : eimStepResidual s_vec p_seq ρ I (Fin.last k) = 0 := by
        rw [hres_eq, heq, sub_self]
      rw [hr_last, hres0, Pi.zero_apply]
    exact ⟨hlt, hdiag, hdet, hspan, hli⟩

/-- **Equivalence of nonvanishing EIM pivots and snapshot linear independence**: every pivot `r m`
is nonzero iff `fun j ↦ s_vec (p_seq j)` is linearly independent over `ℝ`. -/
theorem IsEimGreedySystem.pivots_ne_zero_iff_linearIndependent
    (hG : IsEimGreedySystem s_vec p_seq I r ρ) :
    (∀ m : Fin n, r m ≠ 0) ↔ LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j)) := by
  refine ⟨fun hr ↦ (isEimGreedySystem_core_of_pivots_ne_zero hG hr).2.2.2.2, ?_⟩
  induction n with
  | zero => exact fun _ m ↦ m.elim0
  | succ k ih =>
    intro hli
    obtain ⟨hli', hnotmem⟩ := linearIndependent_finSucc'.mp hli
    have hr' : ∀ m : Fin k, (r ∘ Fin.castSucc) m ≠ 0 := ih hG.init hli'
    have hspan' := (isEimGreedySystem_core_of_pivots_ne_zero hG.init hr').2.2.2.1
    intro m; refine Fin.lastCases (fun hr0 ↦ ?_) (fun m' ↦ hr' m') m
    obtain ⟨hmax, hr_last, _⟩ := hG (Fin.last k)
    have hres0 : eimStepResidual s_vec p_seq ρ I (Fin.last k) = 0 := by
      ext i; have hi := hmax i; rw [← hr_last, hr0, abs_zero] at hi; exact abs_nonpos_iff.mp hi
    rw [eimStepResidual_last, sub_eq_zero] at hres0
    exact hnotmem (hspan' ▸ hres0.symm ▸ eimApprox_mem_span _ _ _ _)
/-- Under snapshot linear independence, every greedy EIM pivot `r m` is nonzero. -/
theorem IsEimGreedySystem.pivots_ne_zero (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) (m : Fin n) : r m ≠ 0 :=
  (hG.pivots_ne_zero_iff_linearIndependent.mpr hli) m
/-- For any greedy EIM system, `|r m| = ‖res_m‖`. -/
theorem IsEimGreedySystem.abs_pivot_eq_norm_stepResidual
    (hG : IsEimGreedySystem s_vec p_seq I r ρ) (m : Fin n) :
    |r m| = ‖eimStepResidual s_vec p_seq ρ I m‖ := by
  obtain ⟨hmax, hr_eq, _⟩ := hG m; rw [hr_eq]
  refine le_antisymm (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ (I m)) ?_
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k ↦ by
    simpa only [Real.norm_eq_abs] using hmax k
/-- Under snapshot linear independence, `‖ρ m‖ = 1`. -/
theorem IsEimGreedySystem.norm_basis_eq_one (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) (m : Fin n) : ‖ρ m‖ = 1 := by
  obtain ⟨_, _, hρ_eq⟩ := hG m
  rw [hρ_eq, norm_smul, Real.norm_eq_abs, abs_inv, ← hG.abs_pivot_eq_norm_stepResidual m]
  exact inv_mul_cancel₀ (abs_ne_zero.mpr (hG.pivots_ne_zero hli m))
/-- Under snapshot linear independence, `ρ j (I j) = 1` for every `j : Fin n`. -/
theorem IsEimGreedySystem.basis_apply_magicPoint_eq_one (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) (j : Fin n) : ρ j (I j) = 1 :=
  (isEimGreedySystem_core_of_pivots_ne_zero hG
    (hG.pivots_ne_zero_iff_linearIndependent.mpr hli)).2.1 j
/-- Under snapshot linear independence, `l < j → ρ j (I l) = 0`. -/
theorem IsEimGreedySystem.basis_apply_magicPoint_eq_zero_of_lt
    (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) {l j : Fin n} (hlj : l < j) :
    ρ j (I l) = 0 :=
  (isEimGreedySystem_core_of_pivots_ne_zero hG
    (hG.pivots_ne_zero_iff_linearIndependent.mpr hli)).1 l j hlj
/-- Under snapshot linear independence, `eimRestrictedMatrix ρ I` is lower triangular. -/
theorem IsEimGreedySystem.isLowerTriangular_eimRestrictedMatrix
    (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) :
    (eimRestrictedMatrix ρ I).IsLowerTriangular :=
  fun _ _ hlj ↦ hG.basis_apply_magicPoint_eq_zero_of_lt hli hlj
/-- **Unit determinant of $\mathbb{Q}_{I_n}$**: under snapshot linear independence,
`(eimRestrictedMatrix ρ I).det = 1`. -/
theorem IsEimGreedySystem.det_eimRestrictedMatrix_eq_one
    (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) :
    (eimRestrictedMatrix ρ I).det = 1 :=
  (isEimGreedySystem_core_of_pivots_ne_zero hG
    (hG.pivots_ne_zero_iff_linearIndependent.mpr hli)).2.2.1
/-- **Unconditional invertibility of $\mathbb{Q}_{I_n}$**: under snapshot linear independence,
`IsUnit (eimRestrictedMatrix ρ I)`. -/
theorem IsEimGreedySystem.isUnit_eimRestrictedMatrix (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) :
    IsUnit (eimRestrictedMatrix ρ I) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [hG.det_eimRestrictedMatrix_eq_one hli]; exact isUnit_one)
/-- **Distinctness of EIM magic points**: under snapshot linear independence, `I` is injective. -/
theorem IsEimGreedySystem.injective_magicPoints (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) : Function.Injective I := by
  intro a b hab; rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 := hG.basis_apply_magicPoint_eq_one hli b
    have h0 := hG.basis_apply_magicPoint_eq_zero_of_lt hli hlt
    rw [hab] at h0; exact absurd (h0.symm.trans h1) zero_ne_one
  · rfl
  · have h1 := hG.basis_apply_magicPoint_eq_one hli a
    have h0 := hG.basis_apply_magicPoint_eq_zero_of_lt hli hgt
    rw [← hab] at h0; exact absurd (h0.symm.trans h1) zero_ne_one
/-- **Exact EIM span identity (`Empirical_Interpolation_Method.tex`, line 65)**: under snapshot
linear independence,
$\mathrm{span}\{\rho_1, \dots, \rho_n\} = \mathrm{span}\{\mathbf{s}(p_1), \dots,
\mathbf{s}(p_n)\}$. -/
theorem IsEimGreedySystem.span_range_basis_eq_span_snapshots
    (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) :
    Submodule.span ℝ (Set.range ρ) =
      Submodule.span ℝ (Set.range fun j : Fin n ↦ s_vec (p_seq j)) :=
  (isEimGreedySystem_core_of_pivots_ne_zero hG
    (hG.pivots_ne_zero_iff_linearIndependent.mpr hli)).2.2.2.1
/-- Under snapshot linear independence, `ρ` is linearly independent over `ℝ`. -/
theorem IsEimGreedySystem.linearIndependent_basis (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) : LinearIndependent ℝ ρ := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : eimRestrictedMatrix ρ I *ᵥ c = 0 := by rw [← eimRestrictedVec_sum_smul, hc]; rfl
  exact fun j ↦ congrFun
    (Matrix.mulVec_injective_of_isUnit (hG.isUnit_eimRestrictedMatrix hli)
      (hmul.trans (Matrix.mulVec_zero _).symm)) j
/-- **Exact reproduction at every configuration parameter**: under snapshot linear independence,
`eimApprox ρ I s_vec (p_seq j) = s_vec (p_seq j)` for every `j : Fin n`. -/
theorem IsEimGreedySystem.eimApprox_configParam_eq_self (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) (j : Fin n) :
    eimApprox ρ I s_vec (p_seq j) = s_vec (p_seq j) := by
  refine eimApprox_eq_self_of_mem_span (hG.isUnit_eimRestrictedMatrix hli) ?_
  rw [hG.span_range_basis_eq_span_snapshots hli]; exact Submodule.subset_span ⟨j, rfl⟩
/-- **Exact vanishing of the pointwise EIM error at every configuration parameter**: under snapshot
linear independence, `‖s_vec (p_seq j) - eimApprox ρ I s_vec (p_seq j)‖ = 0` for all `j : Fin n`. -/
theorem IsEimGreedySystem.norm_sub_eimApprox_configParam_eq_zero
    (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) (j : Fin n) :
    ‖s_vec (p_seq j) - eimApprox ρ I s_vec (p_seq j)‖ = 0 := by
  rw [hG.eimApprox_configParam_eq_self hli j, sub_self, norm_zero]

end GreedySystemProperties

section CopEimLoss

variable {Param : Type*} {N_q n : ℕ}

/-- Configuration Optimization Problem (COP) EIM loss functional
$\mathcal{L}_{\mathrm{EIM}}(\boldsymbol{\gamma}) = \sup_{q \in P} \|\mathbf{s}(q) -
\mathbf{s}_{\boldsymbol{\gamma}, \mathbf{I}}(q)\|$. -/
noncomputable def eimLoss (P : Set Param) (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) : ℝ :=
  sSup ((fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖) '' P)
theorem eimLoss_def (P : Set Param) (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) :
    eimLoss P ρ I s_vec = sSup ((fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖) '' P) := rfl
/-- Nonnegativity of the pointwise EIM approximation error. -/
theorem norm_sub_eimApprox_nonneg (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) (q : Param) :
    0 ≤ ‖s_vec q - eimApprox ρ I s_vec q‖ := norm_nonneg _
/-- Nonnegativity of the COP EIM loss functional. -/
theorem eimLoss_nonneg (P : Set Param) (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    (s_vec : Param → Fin N_q → ℝ) : 0 ≤ eimLoss P ρ I s_vec := by
  rw [eimLoss_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hq⟩ ↦ hq ▸ norm_nonneg _
/-- Upper-bound property of `eimLoss` at `q ∈ P` when the EIM error image on `P` is bounded
above. -/
theorem le_eimLoss {P : Set Param} {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    {s_vec : Param → Fin N_q → ℝ} {q : Param} (hq : q ∈ P)
    (hBdd : BddAbove ((fun p ↦ ‖s_vec p - eimApprox ρ I s_vec p‖) '' P)) :
    ‖s_vec q - eimApprox ρ I s_vec q‖ ≤ eimLoss P ρ I s_vec := le_csSup hBdd ⟨q, hq, rfl⟩
/-- Supremum characterization `eimLoss P ρ I s_vec ≤ ε` on nonempty `P` with bounded-above EIM
error image. -/
theorem eimLoss_le_iff {P : Set Param} {ρ : Fin n → Fin N_q → ℝ} {I : Fin n → Fin N_q}
    {s_vec : Param → Fin N_q → ℝ} {ε : ℝ} (hP : P.Nonempty)
    (hBdd : BddAbove ((fun p ↦ ‖s_vec p - eimApprox ρ I s_vec p‖) '' P)) :
    eimLoss P ρ I s_vec ≤ ε ↔ ∀ q ∈ P, ‖s_vec q - eimApprox ρ I s_vec q‖ ≤ ε := by
  rw [eimLoss_def, csSup_le_iff hBdd (hP.image _)]
  exact ⟨fun h q hq ↦ h _ ⟨q, hq, rfl⟩, by rintro h _ ⟨q, hq, rfl⟩; exact h q hq⟩
/-- If `s_vec` is `K`-Lipschitz on `P`, then `q ↦ s_vec q - eimApprox ρ I s_vec q` is Lipschitz on
`P` with constant `‖1 - Π‖₊ * K`. -/
theorem lipschitzOnWith_sub_eimApprox [PseudoMetricSpace Param] {P : Set Param}
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) {s_vec : Param → Fin N_q → ℝ} {K : NNReal}
    (hs : LipschitzOnWith K s_vec P) :
    LipschitzOnWith
      (‖LinearMap.toContinuousLinearMap
        (Matrix.toLin' (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))‖₊ *
        K)
      (fun q ↦ s_vec q - eimApprox ρ I s_vec q) P := by
  let L := LinearMap.toContinuousLinearMap
    (Matrix.toLin' (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))
  have hcomp : (fun q ↦ s_vec q - eimApprox ρ I s_vec q) = L ∘ s_vec :=
    funext fun q ↦ sub_eimApprox_eq_one_sub_deimProj_mulVec ρ I s_vec q
  rw [hcomp]; exact L.lipschitzWith.comp_lipschitzOnWith hs
/-- **Lipschitz continuity of the pointwise EIM error**: if `s_vec` is
`K`-Lipschitz on `P`, then `q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖` is Lipschitz on `P` with
constant `‖1 - Π‖₊ * K`. -/
theorem lipschitzOnWith_norm_sub_eimApprox [PseudoMetricSpace Param] {P : Set Param}
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) {s_vec : Param → Fin N_q → ℝ} {K : NNReal}
    (hs : LipschitzOnWith K s_vec P) :
    LipschitzOnWith
      (‖LinearMap.toContinuousLinearMap
        (Matrix.toLin' (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))‖₊ *
        K)
      (fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖) P := by
  have h := lipschitzWith_one_norm.comp_lipschitzOnWith (lipschitzOnWith_sub_eimApprox ρ I hs)
  rw [one_mul] at h; exact h
/-- Continuity of `q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖` on `P` when `s_vec` is continuous on
`P`. -/
theorem continuousOn_norm_sub_eimApprox [TopologicalSpace Param] {P : Set Param}
    (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q) {s_vec : Param → Fin N_q → ℝ}
    (hs : ContinuousOn s_vec P) :
    ContinuousOn (fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖) P := by
  let L := LinearMap.toContinuousLinearMap
    (Matrix.toLin' (1 - Matrix.deimProj (eimBasisMatrix ρ) (Matrix.deimSelectionMatrix I)))
  have hcomp : (fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖) = (norm ∘ L) ∘ s_vec :=
    funext fun q ↦ congrArg norm (sub_eimApprox_eq_one_sub_deimProj_mulVec ρ I s_vec q)
  rw [hcomp]; exact (continuous_norm.comp L.continuous).comp_continuousOn hs
/-- **Maximum attainment of the COP EIM loss on compact nonempty `P`**:
when `P` is compact and nonempty and `s_vec` is continuous on `P`, `eimLoss P ρ I s_vec` is
attained at some `q_max ∈ P`. -/
theorem exists_mem_eq_eimLoss_of_isCompact [TopologicalSpace Param] {P : Set Param}
    (hP_comp : IsCompact P) (hP_ne : P.Nonempty) (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    {s_vec : Param → Fin N_q → ℝ} (hs : ContinuousOn s_vec P) :
    ∃ q_max ∈ P,
      eimLoss P ρ I s_vec = ‖s_vec q_max - eimApprox ρ I s_vec q_max‖ ∧
        ∀ q ∈ P, ‖s_vec q - eimApprox ρ I s_vec q‖ ≤
          ‖s_vec q_max - eimApprox ρ I s_vec q_max‖ := by
  let f : Param → ℝ := fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖
  obtain ⟨q_max, hq_mem, hq_max⟩ :=
    hP_comp.exists_isMaxOn hP_ne (continuousOn_norm_sub_eimApprox ρ I hs)
  have hle : ∀ q ∈ P, f q ≤ f q_max := fun q hq ↦ isMaxOn_iff.mp hq_max q hq
  have hBdd : BddAbove (f '' P) := ⟨f q_max, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq⟩
  exact ⟨q_max, hq_mem, le_antisymm ((eimLoss_le_iff hP_ne hBdd).mpr hle) (le_eimLoss hq_mem hBdd),
    hle⟩
/-- Maximum attainment of `eimLoss` on compact nonempty `P` when `s_vec` is Lipschitz on `P`. -/
theorem exists_mem_eq_eimLoss_of_lipschitzOnWith [PseudoMetricSpace Param] {P : Set Param}
    (hP_comp : IsCompact P) (hP_ne : P.Nonempty) (ρ : Fin n → Fin N_q → ℝ) (I : Fin n → Fin N_q)
    {s_vec : Param → Fin N_q → ℝ} {K : NNReal} (hs : LipschitzOnWith K s_vec P) :
    ∃ q_max ∈ P,
      eimLoss P ρ I s_vec = ‖s_vec q_max - eimApprox ρ I s_vec q_max‖ ∧
        ∀ q ∈ P, ‖s_vec q - eimApprox ρ I s_vec q‖ ≤
          ‖s_vec q_max - eimApprox ρ I s_vec q_max‖ :=
  exists_mem_eq_eimLoss_of_isCompact hP_comp hP_ne ρ I hs.continuousOn
/-- When `P = Set.range p_seq` and snapshots at `p_seq` are linearly independent,
`eimLoss (Set.range p_seq) ρ I s_vec = 0`. -/
theorem IsEimGreedySystem.eimLoss_range_eq_zero {s_vec : Param → Fin N_q → ℝ}
    {p_seq : Fin n → Param} {I : Fin n → Fin N_q} {r : Fin n → ℝ} {ρ : Fin n → Fin N_q → ℝ}
    (hG : IsEimGreedySystem s_vec p_seq I r ρ)
    (hli : LinearIndependent ℝ (fun j : Fin n ↦ s_vec (p_seq j))) :
    eimLoss (Set.range p_seq) ρ I s_vec = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [eimLoss_def]
  · have hne : (Set.range p_seq).Nonempty := ⟨p_seq ⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, _⟩, rfl⟩
    have hzero : ∀ q ∈ Set.range p_seq, ‖s_vec q - eimApprox ρ I s_vec q‖ ≤ 0 := by
      rintro _ ⟨j, rfl⟩; rw [hG.norm_sub_eimApprox_configParam_eq_zero hli j]
    have hBdd : BddAbove ((fun q ↦ ‖s_vec q - eimApprox ρ I s_vec q‖) '' Set.range p_seq) :=
      ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hzero q hq⟩
    exact le_antisymm ((eimLoss_le_iff hne hBdd).mpr hzero)
      (eimLoss_nonneg (Set.range p_seq) ρ I s_vec)

end CopEimLoss

/-! ### 3. Non-Vacuity and Sharpness Witnesses on `Fin 3 → ℝ` -/

section Witnesses

private lemma deimArgmax_fin_three_eq_of_strict {v : Fin 3 → ℝ} {i₀ : Fin 3}
    (hstrict : ∀ k : Fin 3, k ≠ i₀ → |v k| < |v i₀|) : Matrix.deimArgmax v = i₀ := by
  by_contra hne
  exact not_lt_of_ge (Matrix.le_abs_deimArgmax v i₀) (hstrict (Matrix.deimArgmax v) hne)

private lemma eimConstruct_step0_four_two_one {s_vec : ℝ → Fin 3 → ℝ} {p1 : Fin 1 → ℝ}
    (hs0 : s_vec (p1 0) = ![4, 2, 1]) :
    eimIndices s_vec p1 0 = 0 ∧ eimPivots s_vec p1 0 = 4 ∧
      eimBasis s_vec p1 0 = ![1, 1 / 2, 1 / 4] ∧
      ∀ p : ℝ, eimApprox (eimBasis s_vec p1) (eimIndices s_vec p1) s_vec p =
        (s_vec p 0) • (![1, 1 / 2, 1 / 4] : Fin 3 → ℝ) := by
  obtain ⟨hI1_eq, hr1_eq, hρ1_eq⟩ := eimConstruct_succ s_vec p1
  have hres0 : s_vec (p1 (Fin.last 0)) -
      eimApprox (eimBasis s_vec (p1 ∘ Fin.castSucc))
        (eimIndices s_vec (p1 ∘ Fin.castSucc)) s_vec (p1 (Fin.last 0)) = ![4, 2, 1] := by
    ext k; have hp10 : p1 (Fin.last 0) = p1 0 := rfl
    rw [hp10, Pi.sub_apply, eimApprox_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hs0]
  have harg0 : Matrix.deimArgmax (![4, 2, 1] : Fin 3 → ℝ) = 0 := by
    refine deimArgmax_fin_three_eq_of_strict fun k hk ↦ ?_
    fin_cases k
    · exact (hk rfl).elim
    · simp; norm_num
    · simp
  have hI0 : eimIndices s_vec p1 0 = 0 := by
    change eimIndices s_vec p1 (Fin.last 0) = 0; rw [hI1_eq, Fin.snoc_last, hres0, harg0]
  have hr0 : eimPivots s_vec p1 0 = 4 := by
    change eimPivots s_vec p1 (Fin.last 0) = 4; rw [hr1_eq, Fin.snoc_last, hres0, harg0]; simp
  have hρ0 : eimBasis s_vec p1 0 = ![1, 1 / 2, 1 / 4] := by
    change eimBasis s_vec p1 (Fin.last 0) = ![1, 1 / 2, 1 / 4]
    rw [hρ1_eq, Fin.snoc_last, hres0, harg0]
    ext k; fin_cases k
    · simp
    · simp; norm_num
    · simp
  have hM1 : eimRestrictedMatrix (eimBasis s_vec p1) (eimIndices s_vec p1) = 1 := by
    ext l j; fin_cases l; fin_cases j; simp [eimRestrictedMatrix_apply, hI0, hρ0]
  refine ⟨hI0, hr0, hρ0, fun p ↦ ?_⟩
  rw [eimApprox_eq_mul_inv_mulVec, hM1, inv_one, Matrix.mul_one]
  ext k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, eimBasisMatrix_apply,
    eimRestrictedVec_apply, hI0, hρ0, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Concrete `[Nontrivial]` 2-step EIM witness on `Fin 3 → ℝ`**: for the nonlinear parametric
snapshot map $s(p) = [4,\, 2 + 3p,\, 1 - p + p(p - 1)]^{\mathsf{T}}$ at `p_seq = ![0, 1]`,
`eimConstruct` produces `I = ![0, 1]`, `r = ![4, 3]`, `ρ 0 = ![1, 1/2, 1/4]`,
`ρ 1 = ![0, 1, -1/3]`, non-diagonal unit lower-triangular `eimRestrictedMatrix ρ I` with
determinant `1`, exact snapshot reproduction at `p = 0, 1`, and exact node interpolation at
`I 0 = 0, I 1 = 1` for `p = 2` while `eimApprox ρ I s 2 ≠ s 2`. -/
theorem eim_two_step_witness_fin_three :
    let s_vec : ℝ → Fin 3 → ℝ := fun p ↦ ![4, 2 + 3 * p, 1 - p + p * (p - 1)]
    let p_seq : Fin 2 → ℝ := ![0, 1]
    let I := eimIndices s_vec p_seq
    let r := eimPivots s_vec p_seq
    let ρ := eimBasis s_vec p_seq
    Nontrivial (Fin 3 → ℝ) ∧ IsEimGreedySystem s_vec p_seq I r ρ ∧
      LinearIndependent ℝ (fun j : Fin 2 ↦ s_vec (p_seq j)) ∧
      I = ![0, 1] ∧ r = ![4, 3] ∧ ρ 0 = ![1, 1 / 2, 1 / 4] ∧ ρ 1 = ![0, 1, -(1 / 3)] ∧
      eimRestrictedMatrix ρ I 0 0 = 1 ∧ eimRestrictedMatrix ρ I 0 1 = 0 ∧
      eimRestrictedMatrix ρ I 1 0 = 1 / 2 ∧ eimRestrictedMatrix ρ I 1 1 = 1 ∧
      (eimRestrictedMatrix ρ I).det = 1 ∧
      (∀ j : Fin 2, eimApprox ρ I s_vec (p_seq j) = s_vec (p_seq j)) ∧
      (∀ l : Fin 2, eimApprox ρ I s_vec 2 (I l) = s_vec 2 (I l)) ∧
      eimApprox ρ I s_vec 2 ≠ s_vec 2 := by
  let s_vec : ℝ → Fin 3 → ℝ := fun p ↦ ![4, 2 + 3 * p, 1 - p + p * (p - 1)]
  let p_seq : Fin 2 → ℝ := ![0, 1]
  let I := eimIndices s_vec p_seq; let r := eimPivots s_vec p_seq; let ρ := eimBasis s_vec p_seq
  have hG : IsEimGreedySystem s_vec p_seq I r ρ := isEimGreedySystem_eimConstruct s_vec p_seq
  have hs0 : s_vec 0 = ![4, 2, 1] := by ext k; fin_cases k <;> simp [s_vec]
  have hs1 : s_vec 1 = ![4, 5, 0] := by ext k; fin_cases k <;> simp [s_vec]; norm_num
  have hli : LinearIndependent ℝ (fun j : Fin 2 ↦ s_vec (p_seq j)) := by
    rw [linearIndependent_fin2]
    refine ⟨fun h0 ↦ ?_, fun a ha ↦ ?_⟩
    · have h00 := congrFun h0 0; simp [p_seq, hs1] at h00
    · have ha0 := congrFun ha 0; have ha1 := congrFun ha 1
      simp [p_seq, hs0, hs1] at ha0 ha1; linarith
  obtain ⟨hI1_0, hr1_0, hρ1_0, happrox1⟩ :=
    eimConstruct_step0_four_two_one (s_vec := s_vec) (p1 := p_seq ∘ Fin.castSucc) hs0
  obtain ⟨hI_eq, hr_eq, hρ_eq⟩ := eimConstruct_succ s_vec p_seq
  have hres1 : s_vec (p_seq (Fin.last 1)) -
      eimApprox (eimBasis s_vec (p_seq ∘ Fin.castSucc))
        (eimIndices s_vec (p_seq ∘ Fin.castSucc)) s_vec (p_seq (Fin.last 1)) = ![0, 3, -1] := by
    have hp_last : p_seq (Fin.last 1) = 1 := rfl
    rw [hp_last, happrox1 1, hs1]; ext k; fin_cases k <;> simp; norm_num
  have harg1 : Matrix.deimArgmax (![0, 3, -1] : Fin 3 → ℝ) = 1 := by
    refine deimArgmax_fin_three_eq_of_strict fun k hk ↦ ?_
    fin_cases k
    · simp
    · exact (hk rfl).elim
    · simp
  have hI0 : I 0 = 0 := by
    change eimIndices s_vec p_seq (Fin.castSucc 0) = 0; rw [hI_eq, Fin.snoc_castSucc]; exact hI1_0
  have hI1 : I 1 = 1 := by
    change eimIndices s_vec p_seq (Fin.last 1) = 1; rw [hI_eq, Fin.snoc_last, hres1, harg1]
  have hI_vec : I = ![0, 1] := by funext j; fin_cases j <;> [exact hI0; exact hI1]
  have hr0 : r 0 = 4 := by
    change eimPivots s_vec p_seq (Fin.castSucc 0) = 4; rw [hr_eq, Fin.snoc_castSucc]; exact hr1_0
  have hr1 : r 1 = 3 := by
    change eimPivots s_vec p_seq (Fin.last 1) = 3; rw [hr_eq, Fin.snoc_last, hres1, harg1]; simp
  have hr_vec : r = ![4, 3] := by funext j; fin_cases j <;> [exact hr0; exact hr1]
  have hρ0 : ρ 0 = ![1, 1 / 2, 1 / 4] := by
    change eimBasis s_vec p_seq (Fin.castSucc 0) = ![1, 1 / 2, 1 / 4]
    rw [hρ_eq, Fin.snoc_castSucc]; exact hρ1_0
  have hρ1 : ρ 1 = ![0, 1, -(1 / 3)] := by
    change eimBasis s_vec p_seq (Fin.last 1) = ![0, 1, -(1 / 3)]
    rw [hρ_eq, Fin.snoc_last, hres1, harg1]; ext k; fin_cases k <;> simp
  have hU : IsUnit (eimRestrictedMatrix ρ I) := hG.isUnit_eimRestrictedMatrix hli
  have hneq2 : eimApprox ρ I s_vec 2 ≠ s_vec 2 := by
    intro heq
    obtain ⟨c, hc⟩ :=
      mem_span_range_iff_exists_eimBasisMatrix_mulVec.mp (heq ▸ eimApprox_mem_span ρ I s_vec 2)
    have hc0 := congrFun hc 0; have hc1 := congrFun hc 1; have hc2 := congrFun hc 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eimBasisMatrix_apply, hρ0, hρ1, s_vec]
      at hc0 hc1 hc2
    linarith
  have hM00 : eimRestrictedMatrix ρ I 0 0 = 1 := by rw [eimRestrictedMatrix_apply, hI0, hρ0]; simp
  have hM01 : eimRestrictedMatrix ρ I 0 1 = 0 := by rw [eimRestrictedMatrix_apply, hI0, hρ1]; simp
  have hM10 : eimRestrictedMatrix ρ I 1 0 = 1 / 2 := by
    rw [eimRestrictedMatrix_apply, hI1, hρ0]; simp
  have hM11 : eimRestrictedMatrix ρ I 1 1 = 1 := by rw [eimRestrictedMatrix_apply, hI1, hρ1]; simp
  exact ⟨inferInstance, hG, hli, hI_vec, hr_vec, hρ0, hρ1, hM00, hM01, hM10, hM11,
    hG.det_eimRestrictedMatrix_eq_one hli, hG.eimApprox_configParam_eq_self hli,
    fun l ↦ eimApprox_interp_eq hU s_vec 2 l, hneq2⟩

/-- **Negative witness for `ReducedOrder.IsEimGreedySystem` on `Fin 3 → ℝ`**: choosing a
non-maximizing initial index `I_bad 0 = 2` for $s(0) = [4, 2, 1]^{\mathsf{T}}$ violates
`IsEimGreedySystem`. -/
theorem not_isEimGreedySystem_witness_fin_three :
    let s_vec : ℝ → Fin 3 → ℝ := fun p ↦ ![4, 2 + 3 * p, 1 - p]
    let p_seq : Fin 1 → ℝ := ![0]
    let I_bad : Fin 1 → Fin 3 := ![2]
    let r_bad : Fin 1 → ℝ := ![1]
    let ρ_bad : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![4, 2, 1]
    Nontrivial (Fin 3 → ℝ) ∧ ¬ IsEimGreedySystem s_vec p_seq I_bad r_bad ρ_bad := by
  refine ⟨inferInstance, fun hG ↦ ?_⟩
  have hmax := (hG ⟨0, Nat.zero_lt_one⟩).1 0
  rw [eimStepResidual_zero] at hmax; simp at hmax

/-- **Linearly-dependent snapshot sharpness witness on `Fin 3 → ℝ`**: when two nonzero snapshots at
distinct parameters `p_seq = ![0, 1]` are collinear ($s(1) = 2 s(0)$), `eimConstruct` produces a
vanishing second pivot `r 1 = 0`, `ρ 1 = 0`, and singular `eimRestrictedMatrix ρ I` (`det = 0`),
demonstrating why snapshot linear independence is essential to guard `r⁻¹` and
$\mathbb{Q}_{I_n}^{-1}$. -/
theorem eim_linearDependent_sharpness_witness_fin_three :
    let s_dep : ℝ → Fin 3 → ℝ := fun p ↦ (1 + p) • ![4, 2, 1]
    let p_seq : Fin 2 → ℝ := ![0, 1]
    let I := eimIndices s_dep p_seq
    let r := eimPivots s_dep p_seq
    let ρ := eimBasis s_dep p_seq
    Function.Injective p_seq ∧ (∀ j : Fin 2, s_dep (p_seq j) ≠ 0) ∧
      ¬ LinearIndependent ℝ (fun j : Fin 2 ↦ s_dep (p_seq j)) ∧
      r 0 = 4 ∧ r 1 = 0 ∧ ρ 1 = 0 ∧
      (eimRestrictedMatrix ρ I).det = 0 ∧ ¬ IsUnit (eimRestrictedMatrix ρ I) := by
  let s_dep : ℝ → Fin 3 → ℝ := fun p ↦ (1 + p) • ![4, 2, 1]
  let p_seq : Fin 2 → ℝ := ![0, 1]
  let I := eimIndices s_dep p_seq; let r := eimPivots s_dep p_seq; let ρ := eimBasis s_dep p_seq
  have hinj_p : Function.Injective p_seq := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [p_seq] at hab ⊢
  have hne_s : ∀ j : Fin 2, s_dep (p_seq j) ≠ 0 := by
    intro j h0; have h00 := congrFun h0 0; fin_cases j <;> simp [s_dep, p_seq] at h00
  have hnot_li : ¬ LinearIndependent ℝ (fun j : Fin 2 ↦ s_dep (p_seq j)) := by
    rw [linearIndependent_fin2]; rintro ⟨_, hcol⟩; refine hcol (1 / 2) ?_
    ext k; fin_cases k <;> (simp [s_dep, p_seq]; norm_num)
  have hs0 : s_dep ((p_seq ∘ Fin.castSucc) 0) = ![4, 2, 1] := by
    ext k; fin_cases k <;> simp [s_dep, p_seq]
  obtain ⟨_, hr1_0, _, happrox1⟩ :=
    eimConstruct_step0_four_two_one (s_vec := s_dep) (p1 := p_seq ∘ Fin.castSucc) hs0
  obtain ⟨_, hr_eq, hρ_eq⟩ := eimConstruct_succ s_dep p_seq
  have hres1 : s_dep (p_seq (Fin.last 1)) -
      eimApprox (eimBasis s_dep (p_seq ∘ Fin.castSucc))
        (eimIndices s_dep (p_seq ∘ Fin.castSucc)) s_dep (p_seq (Fin.last 1)) = 0 := by
    have hp_last : p_seq (Fin.last 1) = 1 := rfl
    rw [hp_last, happrox1 1]
    ext k; fin_cases k
    · simp [s_dep]
    · simp [s_dep]; norm_num
    · simp [s_dep]
  have hr0 : r 0 = 4 := by
    change eimPivots s_dep p_seq (Fin.castSucc 0) = 4; rw [hr_eq, Fin.snoc_castSucc]; exact hr1_0
  have hr1 : r 1 = 0 := by
    change eimPivots s_dep p_seq (Fin.last 1) = 0; rw [hr_eq, Fin.snoc_last, hres1, Pi.zero_apply]
  have hρ1 : ρ 1 = 0 := by
    change eimBasis s_dep p_seq (Fin.last 1) = 0; rw [hρ_eq, Fin.snoc_last, hres1, smul_zero]
  have hdet0 : (eimRestrictedMatrix ρ I).det = 0 := by
    rw [Matrix.det_fin_two]; simp [eimRestrictedMatrix_apply, hρ1]
  have hnotU : ¬ IsUnit (eimRestrictedMatrix ρ I) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  exact ⟨hinj_p, hne_s, hnot_li, hr0, hr1, hρ1, hdet0, hnotU⟩

end Witnesses

end ReducedOrder
