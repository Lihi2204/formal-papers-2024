module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Petrocchi, Matthias K. Scharrer,
   Franz Pichler, and Stefan Volkwein, "Optimal Experimental Design for Large-Scale Inverse
   Problems via Multi-PDE-constrained Optimization", arXiv:2404.15797,
   https://arxiv.org/abs/2404.15797. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and properties translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LoewnerOrder
public import PaperLib.Analysis.Matrix.RayleighBound
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Relative Least-Squares Parameter Estimation, Gauss–Newton Hessians, and Condition Numbers

Formalization of Section 2.4 (`\label{Section:2.4}`, Equations `\eqref{3.2:least_squares_problem}`
and `\eqref{3.2:beta}`) of Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler, and Stefan
Volkwein, *Optimal Experimental Design for Large-Scale Inverse Problems via Multi-PDE-constrained
Optimization* (`main.tex`, lines 411–448).

In the battery parameter estimation problem with noiseless virtual data `ws m k = vs m μStar k ≠ 0`,
one minimizes the relative least-squares objective `Papers.«arxiv-2404.15797».multiLeastSquaresObj
vs ws` over a
closed, convex admissible parameter box `Papers.«arxiv-2404.15797».admissibleParamBox lower upper`.
At the true
parameter `μStar`, the relative residuals vanish, so the Hessian operator
`TauCeti.hessianOperator (multiLeastSquaresObj vs ws) μStar` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin d)` equals the Gauss–Newton matrix
`Papers.«arxiv-2404.15797».gaussNewtonMatrix vs ws μStar`.
Adding a new experiment adds a positive-semidefinite Gram term `Jᵀ * J`, raising every sorted
eigenvalue in Loewner order (`Matrix.IsHermitian.eigenvalues₀_mono_of_sub_posSemidef`).
Consequently, when the condition number `Papers.«arxiv-2404.15797».condNumber` decreases while `H₁`
is positive
definite, the smallest eigenvalue strictly increases
(`Papers.«arxiv-2404.15797».minEigenvalue_lt_of_condNumber_lt`).

## Main declarations

- **Relative least-squares objective & admissible box**:
  `Papers.«arxiv-2404.15797».relResidual`, `Papers.«arxiv-2404.15797».relResidual_def`,
  `Papers.«arxiv-2404.15797».relResidual_eq_zero_iff`,
  `Papers.«arxiv-2404.15797».leastSquaresObj`, `Papers.«arxiv-2404.15797».leastSquaresObj_def`,
  `Papers.«arxiv-2404.15797».leastSquaresObj_nonneg`,
  `Papers.«arxiv-2404.15797».multiLeastSquaresObj`,
  `Papers.«arxiv-2404.15797».multiLeastSquaresObj_def`,
  `Papers.«arxiv-2404.15797».multiLeastSquaresObj_snoc`,
  `Papers.«arxiv-2404.15797».multiLeastSquaresObj_nonneg`,
  `Papers.«arxiv-2404.15797».multiLeastSquaresObj_eq_zero_of_eq`,
  `Papers.«arxiv-2404.15797».multiLeastSquaresObj_eq_zero_iff`,
  `Papers.«arxiv-2404.15797».isMinOn_multiLeastSquaresObj_of_eq`,
  `Papers.«arxiv-2404.15797».isLeast_image_multiLeastSquaresObj_of_eq`,
  `Papers.«arxiv-2404.15797».admissibleParamBox`,
  `Papers.«arxiv-2404.15797».admissibleParamBox_def`,
  `Papers.«arxiv-2404.15797».mem_admissibleParamBox_iff`,
  `Papers.«arxiv-2404.15797».convex_admissibleParamBox`,
  `Papers.«arxiv-2404.15797».isClosed_admissibleParamBox`,
  `Papers.«arxiv-2404.15797».nonempty_admissibleParamBox_iff`.
- **Residual Jacobian & exact Gauss–Newton Hessian at `μStar`**:
  `Papers.«arxiv-2404.15797».residualJacobian`, `Papers.«arxiv-2404.15797».residualJacobian_def`,
  `Papers.«arxiv-2404.15797».residualJacobian_apply`,
  `Papers.«arxiv-2404.15797».residualJacobian_apply_eq_div`,
  `Papers.«arxiv-2404.15797».gaussNewtonMatrix`, `Papers.«arxiv-2404.15797».gaussNewtonMatrix_def`,
  `Papers.«arxiv-2404.15797».gaussNewtonMatrix_posSemidef`,
  `Papers.«arxiv-2404.15797».gaussNewtonMatrix_isHermitian`,
  `Papers.«arxiv-2404.15797».gaussNewtonMatrix_snoc`,
  `Papers.«arxiv-2404.15797».gaussNewtonMatrix_succ`,
  `Papers.«arxiv-2404.15797».toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton`,
  `Papers.«arxiv-2404.15797».hessianOperator_multiLeastSquaresObj_single_apply`.
- **Loewner eigenvalue growth & condition number `β`**:
  `Papers.«arxiv-2404.15797».maxEigenvalue`, `Papers.«arxiv-2404.15797».maxEigenvalue_def`,
  `Papers.«arxiv-2404.15797».maxEigenvalue_congr`,
  `Papers.«arxiv-2404.15797».minEigenvalue`, `Papers.«arxiv-2404.15797».minEigenvalue_def`,
  `Papers.«arxiv-2404.15797».minEigenvalue_congr`,
  `Papers.«arxiv-2404.15797».condNumber`, `Papers.«arxiv-2404.15797».condNumber_def`,
  `Papers.«arxiv-2404.15797».one_le_condNumber_of_posDef`,
  `Papers.«arxiv-2404.15797».minEigenvalue_le_maxEigenvalue`,
  `Papers.«arxiv-2404.15797».minEigenvalue_pos_of_posDef`,
  `Papers.«arxiv-2404.15797».maxEigenvalue_pos_of_posDef`,
  `Papers.«arxiv-2404.15797».posDef_of_minEigenvalue_pos`,
  `Papers.«arxiv-2404.15797».posDef_iff_minEigenvalue_pos`,
  `Papers.«arxiv-2404.15797».maxEigenvalue_mono_of_gaussNewton`,
  `Papers.«arxiv-2404.15797».minEigenvalue_mono_of_gaussNewton`,
  `Papers.«arxiv-2404.15797».minEigenvalue_lt_of_condNumber_lt`,
  `Papers.«arxiv-2404.15797».minEigenvalue_gaussNewton_lt_of_condNumber_lt`,
  `Papers.«arxiv-2404.15797».posDef_gaussNewton_succ_of_posDef`.
- **Concrete `d = 2` nonlinear smooth forward-model witness**:
  `Papers.«arxiv-2404.15797».witnessMuStar`, `Papers.«arxiv-2404.15797».witnessLower`,
  `Papers.«arxiv-2404.15797».witnessUpper`,
  `Papers.«arxiv-2404.15797».witnessVs`, `Papers.«arxiv-2404.15797».witnessWs`,
  `Papers.«arxiv-2404.15797».witnessVsPrefix`,
  `Papers.«arxiv-2404.15797».witnessWsPrefix`,
  `Papers.«arxiv-2404.15797».parameterEstimation_nonlinear_fin_two_witness`.

## Source correspondence

- `main.tex` (`\label{Section:2.4}`, lines 411–448):
  - Relative error & `\eqref{3.2:least_squares_problem}` (lines 413–437):
    `Papers.«arxiv-2404.15797».relResidual`, `Papers.«arxiv-2404.15797».leastSquaresObj`,
    `Papers.«arxiv-2404.15797».multiLeastSquaresObj`,
    `Papers.«arxiv-2404.15797».admissibleParamBox`,
    `Papers.«arxiv-2404.15797».convex_admissibleParamBox`,
    `Papers.«arxiv-2404.15797».isClosed_admissibleParamBox`,
    `Papers.«arxiv-2404.15797».isMinOn_multiLeastSquaresObj_of_eq`.
  - Hessian at `μStar` (line 438):
    `Papers.«arxiv-2404.15797».residualJacobian`, `Papers.«arxiv-2404.15797».gaussNewtonMatrix`,
    `Papers.«arxiv-2404.15797».toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton`,
    `Papers.«arxiv-2404.15797».gaussNewtonMatrix_succ`.
  - `\eqref{3.2:beta}` and monotone eigenvalue growth (lines 440–446):
    `Papers.«arxiv-2404.15797».maxEigenvalue`, `Papers.«arxiv-2404.15797».minEigenvalue`,
    `Papers.«arxiv-2404.15797».condNumber`,
    `Papers.«arxiv-2404.15797».maxEigenvalue_mono_of_gaussNewton`,
    `Papers.«arxiv-2404.15797».minEigenvalue_mono_of_gaussNewton`,
    `Papers.«arxiv-2404.15797».minEigenvalue_lt_of_condNumber_lt`,
    `Papers.«arxiv-2404.15797».minEigenvalue_gaussNewton_lt_of_condNumber_lt`.

## Formalization notes

Routine nonvanishing data `ws m k ≠ 0` and positive definiteness `H₁.PosDef` are made
explicit where division or finite condition numbers are formed.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_15797

/-! ### 1. Relative Least-Squares Objective and Admissible Parameter Box -/

section Objective

/-- Componentwise relative residual `(v μ k - w k) / w k` at parameter `μ` and time index `k`. -/
noncomputable def relResidual {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (k : Fin (K + 1)) : ℝ :=
  (v μ k - w k) / w k

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».relResidual`. -/
theorem relResidual_def {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (k : Fin (K + 1)) :
    relResidual v w μ k = (v μ k - w k) / w k :=
  rfl

/-- For nonzero reference data `w k ≠ 0`, the relative residual vanishes iff `v μ k = w k`. -/
theorem relResidual_eq_zero_iff {d K : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {w : Fin (K + 1) → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {k : Fin (K + 1)}
    (hw : w k ≠ 0) :
    relResidual v w μ k = 0 ↔ v μ k = w k := by
  rw [relResidual_def, div_eq_zero_iff, sub_eq_zero]
  exact or_iff_left hw

/-- Single-experiment relative least-squares objective
`(1 / 2) * ∑ k, (relResidual v w μ k) ^ 2`. -/
noncomputable def leastSquaresObj {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (K + 1), (relResidual v w μ k) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».leastSquaresObj`. -/
theorem leastSquaresObj_def {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    leastSquaresObj v w μ = (1 / 2 : ℝ) * ∑ k : Fin (K + 1), (relResidual v w μ k) ^ 2 :=
  rfl

/-- Nonnegativity of the single-experiment relative least-squares objective. -/
theorem leastSquaresObj_nonneg {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ leastSquaresObj v w μ := by
  rw [leastSquaresObj_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Multi-experiment relative least-squares objective obtained by summing `leastSquaresObj`
across `n` input designs. -/
noncomputable def multiLeastSquaresObj {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin n, leastSquaresObj (vs m) (ws m) μ

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».multiLeastSquaresObj`. -/
theorem multiLeastSquaresObj_def {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    multiLeastSquaresObj vs ws μ = ∑ m : Fin n, leastSquaresObj (vs m) (ws m) μ :=
  rfl

@[simp, grind =]
theorem multiLeastSquaresObj_snoc {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ)
    (vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (wNew : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    multiLeastSquaresObj (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ =
      multiLeastSquaresObj vs ws μ + leastSquaresObj vNew wNew μ := by
  simp only [multiLeastSquaresObj_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Nonnegativity of the multi-experiment relative least-squares objective. -/
theorem multiLeastSquaresObj_nonneg {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ multiLeastSquaresObj vs ws μ := by
  rw [multiLeastSquaresObj_def]
  exact Finset.sum_nonneg fun m _ ↦ leastSquaresObj_nonneg (vs m) (ws m) μ

/-- Under noiseless virtual data `vs m μStar k = ws m k` with `ws m k ≠ 0`, the multi-experiment
relative least-squares objective vanishes at `μStar`. -/
theorem multiLeastSquaresObj_eq_zero_of_eq {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μStar : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ m k, ws m k ≠ 0) (hdata : ∀ m k, vs m μStar k = ws m k) :
    multiLeastSquaresObj vs ws μStar = 0 := by
  rw [multiLeastSquaresObj_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [leastSquaresObj_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [(relResidual_eq_zero_iff (hw m k)).mpr (hdata m k), sq_eq_zero_iff]

/-- Under nonzero reference data `ws m k ≠ 0`, `multiLeastSquaresObj vs ws μ = 0` holds if and
only if `vs m μ k = ws m k` for every experiment `m` and time index `k`. -/
theorem multiLeastSquaresObj_eq_zero_iff {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ m k, ws m k ≠ 0) :
    multiLeastSquaresObj vs ws μ = 0 ↔ ∀ m k, vs m μ k = ws m k := by
  refine ⟨fun h m k ↦ ?_, fun hdata ↦ multiLeastSquaresObj_eq_zero_of_eq hw hdata⟩
  rw [multiLeastSquaresObj_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun m' _ ↦ leastSquaresObj_nonneg (vs m') (ws m') μ)] at h
  have hm := h m (Finset.mem_univ m)
  rw [leastSquaresObj_def, mul_eq_zero] at hm
  have hsum : ∑ k' : Fin (K + 1), (relResidual (vs m) (ws m) μ k') ^ 2 = 0 :=
    hm.resolve_left (by norm_num)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ sq_nonneg _)] at hsum
  have hk := sq_eq_zero_iff.mp (hsum k (Finset.mem_univ k))
  exact (relResidual_eq_zero_iff (hw m k)).mp hk

/-- At noiseless virtual data `vs m μStar k = ws m k` (`ws m k ≠ 0`), `μStar` is a global
minimizer of `multiLeastSquaresObj vs ws` over any admissible set `Pad`. -/
theorem isMinOn_multiLeastSquaresObj_of_eq {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μStar : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ m k, ws m k ≠ 0) (hdata : ∀ m k, vs m μStar k = ws m k)
    (Pad : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (multiLeastSquaresObj vs ws) Pad μStar := by
  intro μ _
  rw [multiLeastSquaresObj_eq_zero_of_eq hw hdata]
  exact multiLeastSquaresObj_nonneg vs ws μ

/-- When `μStar ∈ Pad` and `vs m μStar k = ws m k` (`ws m k ≠ 0`), the minimum value `0` of
`multiLeastSquaresObj vs ws` on `Pad` is attained at `μStar`. -/
theorem isLeast_image_multiLeastSquaresObj_of_eq {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μStar : EuclideanSpace ℝ (Fin d)}
    {Pad : Set (EuclideanSpace ℝ (Fin d))} (hmem : μStar ∈ Pad)
    (hw : ∀ m k, ws m k ≠ 0) (hdata : ∀ m k, vs m μStar k = ws m k) :
    IsLeast (multiLeastSquaresObj vs ws '' Pad) 0 := by
  refine ⟨⟨μStar, hmem, multiLeastSquaresObj_eq_zero_of_eq hw hdata⟩, ?_⟩
  rintro _ ⟨μ, _, rfl⟩
  exact multiLeastSquaresObj_nonneg vs ws μ

/-- Box-constrained admissible parameter set `{μ | ∀ j, lower j ≤ μ j ∧ μ j ≤ upper j}` in
`EuclideanSpace ℝ (Fin d)`. -/
def admissibleParamBox {d : ℕ} (lower upper : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {μ | ∀ j, lower j ≤ μ j ∧ μ j ≤ upper j}

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».admissibleParamBox`. -/
theorem admissibleParamBox_def {d : ℕ} (lower upper : Fin d → ℝ) :
    admissibleParamBox lower upper = {μ | ∀ j, lower j ≤ μ j ∧ μ j ≤ upper j} :=
  rfl

@[simp, grind =]
theorem mem_admissibleParamBox_iff {d : ℕ} {lower upper : Fin d → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} :
    μ ∈ admissibleParamBox lower upper ↔ ∀ j, lower j ≤ μ j ∧ μ j ≤ upper j :=
  Iff.rfl

private lemma admissibleParamBox_eq_iInter {d : ℕ} (lower upper : Fin d → ℝ) :
    admissibleParamBox lower upper =
      ⋂ j : Fin d,
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j) ⁻¹' Set.Icc (lower j) (upper j) := by
  ext μ
  simp [mem_admissibleParamBox_iff, Set.mem_Icc]

/-- The box-constrained admissible parameter set is convex. -/
theorem convex_admissibleParamBox {d : ℕ} (lower upper : Fin d → ℝ) :
    Convex ℝ (admissibleParamBox lower upper) := by
  rw [admissibleParamBox_eq_iInter]
  exact convex_iInter fun j ↦
    (convex_Icc (lower j) (upper j)).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).toLinearMap

/-- The box-constrained admissible parameter set is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_admissibleParamBox {d : ℕ} (lower upper : Fin d → ℝ) :
    IsClosed (admissibleParamBox lower upper) := by
  rw [admissibleParamBox_eq_iInter]
  exact isClosed_iInter fun j ↦
    isClosed_Icc.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).continuous

/-- The box-constrained admissible parameter set is nonempty iff `lower j ≤ upper j` for all
coordinates `j`. -/
theorem nonempty_admissibleParamBox_iff {d : ℕ} (lower upper : Fin d → ℝ) :
    (admissibleParamBox lower upper).Nonempty ↔ ∀ j, lower j ≤ upper j := by
  refine ⟨fun ⟨μ, hμ⟩ j ↦ (hμ j).1.trans (hμ j).2, fun h ↦ ?_⟩
  exact ⟨WithLp.toLp 2 lower, fun j ↦ ⟨le_rfl, h j⟩⟩

end Objective

/-! ### 2. Residual Jacobian and Exact Gauss–Newton Hessian at `μStar` -/

section GaussNewton

/-- Jacobian matrix of the relative residual vector `k ↦ relResidual v w · k` at `μ` in the
standard Euclidean basis: entry `(k, j)` is the `j`-th partial Fréchet derivative. -/
noncomputable def residualJacobian {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (K + 1)) (Fin d) ℝ :=
  Matrix.of fun k j ↦ fderiv ℝ (fun x ↦ relResidual v w x k) μ (EuclideanSpace.single j 1)

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».residualJacobian`. -/
theorem residualJacobian_def {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    residualJacobian v w μ =
      Matrix.of fun k j ↦ fderiv ℝ (fun x ↦ relResidual v w x k) μ (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem residualJacobian_apply {d K : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (k : Fin (K + 1)) (j : Fin d) :
    residualJacobian v w μ k j =
      fderiv ℝ (fun x ↦ relResidual v w x k) μ (EuclideanSpace.single j 1) :=
  rfl

/-- For nonzero data `w k ≠ 0` and differentiable forward map `v · k` at `μ`, the `(k, j)` entry
of `residualJacobian v w μ` equals the `j`-th sensitivity of `v · k` divided by `w k`. -/
theorem residualJacobian_apply_eq_div {d K : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {w : Fin (K + 1) → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {k : Fin (K + 1)} (j : Fin d)
    (hw : w k ≠ 0) (hv : DifferentiableAt ℝ (fun x ↦ v x k) μ) :
    residualJacobian v w μ k j =
      fderiv ℝ (fun x ↦ v x k) μ (EuclideanSpace.single j 1) / w k := by
  rw [eq_div_iff hw]
  have hfun : (fun x ↦ relResidual v w x k) = fun x ↦ (w k)⁻¹ * (v x k - w k) := by
    ext x
    rw [relResidual_def, div_eq_inv_mul]
  have hdiff : HasFDerivAt (fun x ↦ (w k)⁻¹ * (v x k - w k))
      ((w k)⁻¹ • fderiv ℝ (fun x ↦ v x k) μ) μ :=
    (hv.hasFDerivAt.sub_const (w k)).const_mul (w k)⁻¹
  rw [residualJacobian_apply, hfun, hdiff.fderiv, smul_apply, smul_eq_mul,
    mul_comm (w k)⁻¹, mul_assoc, inv_mul_cancel₀ hw, mul_one]

/-- Gauss–Newton matrix `∑ m, J_m(μ)ᵀ * J_m(μ)` of the multi-experiment relative least-squares
problem at `μ`. -/
noncomputable def gaussNewtonMatrix {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ m : Fin n, (residualJacobian (vs m) (ws m) μ)ᵀ * residualJacobian (vs m) (ws m) μ

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».gaussNewtonMatrix`. -/
theorem gaussNewtonMatrix_def {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonMatrix vs ws μ =
      ∑ m : Fin n, (residualJacobian (vs m) (ws m) μ)ᵀ * residualJacobian (vs m) (ws m) μ :=
  rfl

/-- The Gauss–Newton matrix is positive semidefinite as a finite sum of Gram matrices `Jᵀ * J`. -/
theorem gaussNewtonMatrix_posSemidef {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    (gaussNewtonMatrix vs ws μ).PosSemidef := by
  rw [gaussNewtonMatrix_def]
  exact Matrix.posSemidef_sum Finset.univ fun m _ ↦
    Matrix.posSemidef_transpose_mul_self (residualJacobian (vs m) (ws m) μ)

/-- The Gauss–Newton matrix is real symmetric (`Matrix.IsHermitian`). -/
theorem gaussNewtonMatrix_isHermitian {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    (gaussNewtonMatrix vs ws μ).IsHermitian :=
  (gaussNewtonMatrix_posSemidef vs ws μ).isHermitian

@[simp, grind =]
theorem gaussNewtonMatrix_snoc {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ)
    (vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (wNew : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonMatrix (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ =
      gaussNewtonMatrix vs ws μ +
        (residualJacobian vNew wNew μ)ᵀ * residualJacobian vNew wNew μ := by
  simp only [gaussNewtonMatrix_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Appending a new experiment adds a positive-semidefinite Gram increment `J_newᵀ * J_new` to
the Gauss–Newton matrix. -/
theorem gaussNewtonMatrix_succ {d K n : ℕ}
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ)
    (vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (wNew : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    (gaussNewtonMatrix (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ -
      gaussNewtonMatrix vs ws μ).PosSemidef := by
  rw [gaussNewtonMatrix_snoc, add_sub_cancel_left]
  exact Matrix.posSemidef_transpose_mul_self (residualJacobian vNew wNew μ)

private lemma contDiffAt_relResidual {d K : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {w : Fin (K + 1) → ℝ} {μ : EuclideanSpace ℝ (Fin d)} {k : Fin (K + 1)}
    (hv : ContDiffAt ℝ 2 (fun x ↦ v x k) μ) :
    ContDiffAt ℝ 2 (fun x ↦ relResidual v w x k) μ := by
  have hfun : (fun x ↦ relResidual v w x k) = fun x ↦ (w k)⁻¹ * (v x k - w k) := by
    ext x
    rw [relResidual_def, div_eq_inv_mul]
  rw [hfun]
  exact contDiffAt_const.mul (hv.sub contDiffAt_const)

private lemma fderiv_fderiv_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {g : ι → E → ℝ} {x : E}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∑ i ∈ s, g i y)) x =
      ∑ i ∈ s, fderiv ℝ (fderiv ℝ (g i)) x := by
  have hdiff_near : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (g i) y := by
    rw [Finset.eventually_all]
    intro i hi
    exact ((hg i hi).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hev : fderiv ℝ (fun y ↦ ∑ i ∈ s, g i y) =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ s, fderiv ℝ (g i) y := by
    filter_upwards [hdiff_near] with y hy
    exact fderiv_fun_sum hy
  have hD2 : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (g i)) x := fun i hi ↦
    ((hg i hi).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [hev.fderiv_eq, fderiv_fun_sum hD2]

private lemma fderiv_fderiv_half_sq_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → ℝ} {x : E} (hr : ContDiffAt ℝ 2 r x) (hr0 : r x = 0) (v₁ v₂ : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * (r y) ^ 2)) x v₁ v₂ =
      fderiv ℝ r x v₁ * fderiv ℝ r x v₂ := by
  have hfun : (fun y ↦ (1 / 2 : ℝ) * (r y) ^ 2) = (1 / 2 : ℝ) • (r * r) := by
    ext y
    simp [sq]
  rw [hfun, TauCeti.fderiv_fderiv_const_smul]
  simp only [smul_apply, smul_eq_mul]
  rw [TauCeti.fderiv_fderiv_mul_apply hr hr v₁ v₂, hr0]
  ring

private lemma contDiffAt_multiLeastSquaresObj {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m k, ContDiffAt ℝ 2 (fun x ↦ vs m x k) μ) :
    ContDiffAt ℝ 2 (multiLeastSquaresObj vs ws) μ := by
  rw [funext (multiLeastSquaresObj_def vs ws)]
  refine ContDiffAt.sum fun m _ ↦ ?_
  rw [funext (leastSquaresObj_def (vs m) (ws m))]
  refine contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦ ?_)
  exact (contDiffAt_relResidual (hv m k)).pow 2

/-- **Exact Gauss–Newton Hessian identity at `μStar`**: when every forward voltage component
`x ↦ vs m x k` is `C²` at `μStar` and the data are noiseless (`vs m μStar k = ws m k ≠ 0`),
the matrix representation of `TauCeti.hessianOperator (multiLeastSquaresObj vs ws) μStar` in
the standard orthonormal basis `EuclideanSpace.basisFun (Fin d) ℝ` equals
`gaussNewtonMatrix vs ws μStar`. -/
theorem toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μStar : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m k, ContDiffAt ℝ 2 (fun x ↦ vs m x k) μStar)
    (hw : ∀ m k, ws m k ≠ 0) (hdata : ∀ m k, vs m μStar k = ws m k) :
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    LinearMap.toMatrix b.toBasis b.toBasis
      (TauCeti.hessianOperator (multiLeastSquaresObj vs ws) μStar).toLinearMap =
      gaussNewtonMatrix vs ws μStar := by
  intro b
  ext i j
  rw [b.toMatrix_hessianOperator_apply]
  have hr : ∀ m k, ContDiffAt ℝ 2 (fun x ↦ relResidual (vs m) (ws m) x k) μStar := fun m k ↦
    contDiffAt_relResidual (hv m k)
  have hhalf : ∀ m k, ContDiffAt ℝ 2 (fun x ↦ (1 / 2 : ℝ) * (relResidual (vs m) (ws m) x k) ^ 2)
      μStar := fun m k ↦ contDiffAt_const.mul ((hr m k).pow 2)
  have hobj_eq : multiLeastSquaresObj vs ws =
      fun x ↦ ∑ m : Fin n, ∑ k : Fin (K + 1),
        (1 / 2 : ℝ) * (relResidual (vs m) (ws m) x k) ^ 2 := by
    ext x
    simp [multiLeastSquaresObj_def, leastSquaresObj_def, Finset.mul_sum]
  have hsum_m : ∀ m ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ 2 (fun x ↦ ∑ k : Fin (K + 1),
        (1 / 2 : ℝ) * (relResidual (vs m) (ws m) x k) ^ 2) μStar := fun m _ ↦
    ContDiffAt.sum fun k _ ↦ hhalf m k
  rw [hobj_eq, fderiv_fderiv_sum_eq Finset.univ hsum_m]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [gaussNewtonMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_fderiv_sum_eq Finset.univ (fun k _ ↦ hhalf m k)]
  simp only [FunLike.coe_sum, Finset.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, residualJacobian_apply, b, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hr0 : relResidual (vs m) (ws m) μStar k = 0 :=
    (relResidual_eq_zero_iff (hw m k)).mpr (hdata m k)
  rw [fderiv_fderiv_half_sq_of_eq_zero (hr m k) hr0, mul_comm]

/-- Entrywise Gauss–Newton Hessian identity in standard basis vectors `EuclideanSpace.single j 1`,
via `TauCeti.hessianOperator_single_apply`. -/
theorem hessianOperator_multiLeastSquaresObj_single_apply {d K n : ℕ}
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ} {μStar : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m k, ContDiffAt ℝ 2 (fun x ↦ vs m x k) μStar)
    (hw : ∀ m k, ws m k ≠ 0) (hdata : ∀ m k, vs m μStar k = ws m k) (i j : Fin d) :
    TauCeti.hessianOperator (multiLeastSquaresObj vs ws) μStar (EuclideanSpace.single j 1) i =
      gaussNewtonMatrix vs ws μStar i j := by
  have hC2 := contDiffAt_multiLeastSquaresObj (ws := ws) hv
  rw [TauCeti.hessianOperator_single_apply hC2 i j,
    (hC2.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  have hmat := toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton hv hw hdata
  dsimp only at hmat
  have hij := congrFun (congrFun hmat i) j
  rw [OrthonormalBasis.toMatrix_hessianOperator_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply] at hij
  exact hij

end GaussNewton

/-! ### 3. Extremal Eigenvalues, Loewner Growth, and Condition Number `β` -/

section EigenvaluesAndConditionNumber

/-- Largest eigenvalue `λ_max(H)` of a real symmetric `d × d` matrix (`d ≠ 0`). -/
noncomputable def maxEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  hH.eigenvalues₀ ⟨0, by positivity⟩

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».maxEigenvalue`. -/
theorem maxEigenvalue_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    maxEigenvalue hH = hH.eigenvalues₀ ⟨0, by positivity⟩ :=
  rfl

/-- Smallest eigenvalue `λ_min(H)` of a real symmetric `d × d` matrix (`d ≠ 0`). -/
noncomputable def minEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  hH.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».minEigenvalue`. -/
theorem minEigenvalue_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    minEigenvalue hH =
      hH.eigenvalues₀
        ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ :=
  rfl

/-- Largest eigenvalue depends only on the matrix (equality congruence). -/
theorem maxEigenvalue_congr {d : ℕ} [NeZero d] {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    maxEigenvalue hA = maxEigenvalue hB := by
  subst h; rfl

/-- Smallest eigenvalue depends only on the matrix (equality congruence). -/
theorem minEigenvalue_congr {d : ℕ} [NeZero d] {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    minEigenvalue hA = minEigenvalue hB := by
  subst h; rfl

/-- Spectral condition number `maxEigenvalue hH / minEigenvalue hH` (`λ_max(H) / λ_min(H)`) of a
real symmetric `d × d` matrix `H` (`d ≠ 0`). -/
noncomputable def condNumber {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  maxEigenvalue hH / minEigenvalue hH

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».condNumber`. -/
theorem condNumber_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    condNumber hH = maxEigenvalue hH / minEigenvalue hH :=
  rfl

/-- For any real symmetric `d × d` matrix (`d ≠ 0`), `minEigenvalue hH ≤ maxEigenvalue hH`. -/
theorem minEigenvalue_le_maxEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    minEigenvalue hH ≤ maxEigenvalue hH := by
  rw [minEigenvalue_def, maxEigenvalue_def]
  exact hH.eigenvalues₀_antitone (Fin.zero_le _)

/-- If `H` is positive definite, then `0 < minEigenvalue hH`. -/
theorem minEigenvalue_pos_of_posDef {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hpd : H.PosDef) (hH : H.IsHermitian := hpd.isHermitian) :
    0 < minEigenvalue hH := by
  rw [minEigenvalue_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hpos := hpd.eigenvalues_pos
    (e ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩)
  rwa [hH.eigenvalues_apply_equivOfCardEq] at hpos

/-- If `H` is positive definite, then `0 < maxEigenvalue hH`. -/
theorem maxEigenvalue_pos_of_posDef {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hpd : H.PosDef) (hH : H.IsHermitian := hpd.isHermitian) :
    0 < maxEigenvalue hH :=
  (minEigenvalue_pos_of_posDef hpd hH).trans_le (minEigenvalue_le_maxEigenvalue hH)

/-- If `0 < minEigenvalue hH`, then `H` is positive definite. -/
theorem posDef_of_minEigenvalue_pos {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    {hH : H.IsHermitian} (hpos : 0 < minEigenvalue hH) :
    H.PosDef := by
  rw [minEigenvalue_def] at hpos
  have hlast : (⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ :
      Fin (Fintype.card (Fin d))) =
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Fin.ext (by simp)
  rw [hlast] at hpos
  exact hH.posDef_of_eigenvalues₀_last_pos hpos

/-- A real symmetric matrix (`d ≠ 0`) is positive definite iff `0 < minEigenvalue hH`. -/
theorem posDef_iff_minEigenvalue_pos {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    H.PosDef ↔ 0 < minEigenvalue hH :=
  ⟨fun hpd ↦ minEigenvalue_pos_of_posDef hpd hH, fun hpos ↦ posDef_of_minEigenvalue_pos hpos⟩

/-- For a positive-definite real symmetric matrix (`d ≠ 0`), `1 ≤ condNumber hH`. -/
theorem one_le_condNumber_of_posDef {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hpd : H.PosDef) (hH : H.IsHermitian := hpd.isHermitian) :
    1 ≤ condNumber hH := by
  rw [condNumber_def, one_le_div (minEigenvalue_pos_of_posDef hpd hH)]
  exact minEigenvalue_le_maxEigenvalue hH

/-- Appending a new experiment cannot decrease `λ_max` of the Gauss–Newton matrix. -/
theorem maxEigenvalue_mono_of_gaussNewton {d K n : ℕ} [NeZero d]
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ)
    (vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (wNew : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    maxEigenvalue (gaussNewtonMatrix_isHermitian vs ws μ) ≤
      maxEigenvalue (gaussNewtonMatrix_isHermitian (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ) := by
  rw [maxEigenvalue_def, maxEigenvalue_def]
  exact (gaussNewtonMatrix_isHermitian vs ws μ).eigenvalues₀_mono_of_sub_posSemidef
    (gaussNewtonMatrix_isHermitian (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ)
    (gaussNewtonMatrix_succ vs ws vNew wNew μ) _

/-- Appending a new experiment cannot decrease `λ_min` of the Gauss–Newton matrix. -/
theorem minEigenvalue_mono_of_gaussNewton {d K n : ℕ} [NeZero d]
    (vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (ws : Fin n → Fin (K + 1) → ℝ)
    (vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (wNew : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    minEigenvalue (gaussNewtonMatrix_isHermitian vs ws μ) ≤
      minEigenvalue (gaussNewtonMatrix_isHermitian (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ) := by
  rw [minEigenvalue_def, minEigenvalue_def]
  exact (gaussNewtonMatrix_isHermitian vs ws μ).eigenvalues₀_mono_of_sub_posSemidef
    (gaussNewtonMatrix_isHermitian (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ)
    (gaussNewtonMatrix_succ vs ws vNew wNew μ) _

/-- If `H₁` is positive definite, `H₂ - H₁` is positive semidefinite, and the condition number
strictly decreases (`condNumber hH2 < condNumber hH1`), then `0 < minEigenvalue hH1` and
`minEigenvalue hH1 < minEigenvalue hH2`. -/
theorem minEigenvalue_lt_of_condNumber_lt {d : ℕ} [NeZero d]
    {H1 H2 : Matrix (Fin d) (Fin d) ℝ} {hH1 : H1.IsHermitian} {hH2 : H2.IsHermitian}
    (hpd : H1.PosDef) (hsub : (H2 - H1).PosSemidef) (hbeta : condNumber hH2 < condNumber hH1) :
    0 < minEigenvalue hH1 ∧ minEigenvalue hH1 < minEigenvalue hH2 := by
  have hmin1_pos : 0 < minEigenvalue hH1 := minEigenvalue_pos_of_posDef hpd hH1
  have hmax1_pos : 0 < maxEigenvalue hH1 := maxEigenvalue_pos_of_posDef hpd hH1
  have hmin_le : minEigenvalue hH1 ≤ minEigenvalue hH2 := by
    rw [minEigenvalue_def, minEigenvalue_def]
    exact hH1.eigenvalues₀_mono_of_sub_posSemidef hH2 hsub _
  have hmax_le : maxEigenvalue hH1 ≤ maxEigenvalue hH2 := by
    rw [maxEigenvalue_def, maxEigenvalue_def]
    exact hH1.eigenvalues₀_mono_of_sub_posSemidef hH2 hsub _
  have hmin2_pos : 0 < minEigenvalue hH2 := hmin1_pos.trans_le hmin_le
  rw [condNumber_def, condNumber_def, div_lt_div_iff₀ hmin2_pos hmin1_pos] at hbeta
  have hmul : maxEigenvalue hH1 * minEigenvalue hH1 ≤ maxEigenvalue hH2 * minEigenvalue hH1 :=
    mul_le_mul_of_nonneg_right hmax_le hmin1_pos.le
  exact ⟨hmin1_pos, lt_of_mul_lt_mul_left (hmul.trans_lt hbeta) hmax1_pos.le⟩

/-- Gauss–Newton specialization: when the Gauss–Newton Hessian `H_n` is positive definite and
appending a new experiment strictly decreases the condition number `β_{n+1} < β_n`, the smallest
eigenvalue strictly increases (`0 < λ_min(H_n) < λ_min(H_{n+1})`). -/
theorem minEigenvalue_gaussNewton_lt_of_condNumber_lt {d K n : ℕ} [NeZero d]
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ}
    {vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {wNew : Fin (K + 1) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hpd : (gaussNewtonMatrix vs ws μ).PosDef)
    (hbeta : condNumber (gaussNewtonMatrix_isHermitian (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ) <
      condNumber (gaussNewtonMatrix_isHermitian vs ws μ)) :
    0 < minEigenvalue (gaussNewtonMatrix_isHermitian vs ws μ) ∧
      minEigenvalue (gaussNewtonMatrix_isHermitian vs ws μ) <
        minEigenvalue (gaussNewtonMatrix_isHermitian (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ) :=
  minEigenvalue_lt_of_condNumber_lt hpd (gaussNewtonMatrix_succ vs ws vNew wNew μ) hbeta

/-- Appending an experiment preserves positive definiteness of the Gauss–Newton matrix. -/
theorem posDef_gaussNewton_succ_of_posDef {d K n : ℕ} [NeZero d]
    {vs : Fin n → EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ}
    {ws : Fin n → Fin (K + 1) → ℝ}
    (vNew : EuclideanSpace ℝ (Fin d) → Fin (K + 1) → ℝ)
    (wNew : Fin (K + 1) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (hpd : (gaussNewtonMatrix vs ws μ).PosDef) :
    (gaussNewtonMatrix (Fin.snoc vs vNew) (Fin.snoc ws wNew) μ).PosDef := by
  have hmin1 := minEigenvalue_pos_of_posDef hpd (gaussNewtonMatrix_isHermitian vs ws μ)
  have hmin2 := hmin1.trans_le (minEigenvalue_mono_of_gaussNewton vs ws vNew wNew μ)
  exact posDef_of_minEigenvalue_pos hmin2

end EigenvaluesAndConditionNumber

/-! ### 4. Concrete Non-Degenerate `d = 2` Nonlinear Smooth Forward-Model Witness -/

section Witness

/-- Reference parameter `μ* = (1, 1)` for the `d = 2` nonlinear witness. -/
noncomputable def witnessMuStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Lower box bound `(0, 0)` for the `d = 2` witness. -/
def witnessLower : Fin 2 → ℝ := ![0, 0]

/-- Upper box bound `(2, 2)` for the `d = 2` witness. -/
def witnessUpper : Fin 2 → ℝ := ![2, 2]

/-- Explicit `C²` (in fact smooth) nonlinear two-experiment forward voltage model on
`EuclideanSpace ℝ (Fin 2)` with `K = 1` (`Fin 2` time steps). -/
noncomputable def witnessVs : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ
  | ⟨0, _⟩, μ, ⟨0, _⟩ => 2 * Real.exp (2 * (μ 0 - 1)) + (μ 1 - 1) ^ 2
  | ⟨0, _⟩, μ, ⟨1, _⟩ => Real.exp (μ 1 - 1) + (μ 0 - 1) ^ 2
  | ⟨1, _⟩, μ, ⟨0, _⟩ => Real.exp (μ 1 - 1) + (μ 0 - 1) ^ 2
  | ⟨1, _⟩, μ, ⟨1, _⟩ => 3 + (μ 0 - 1) ^ 2 + (μ 1 - 1) ^ 2

/-- Noiseless virtual data vector `witnessWs m k = witnessVs m witnessMuStar k`. -/
def witnessWs : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 3

/-- Single-experiment (`n = 1`) prefix of `witnessVs`. -/
noncomputable def witnessVsPrefix : Fin 1 → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
  fun _ ↦ witnessVs 0

/-- Single-experiment (`n = 1`) prefix of `witnessWs`. -/
def witnessWsPrefix : Fin 1 → Fin 2 → ℝ :=
  fun _ ↦ witnessWs 0

private lemma witnessVs_snoc :
    Fin.snoc witnessVsPrefix (witnessVs 1) = witnessVs := by
  ext m μ k
  fin_cases m <;> rfl

private lemma witnessWs_snoc :
    Fin.snoc witnessWsPrefix (witnessWs 1) = witnessWs := by
  ext m k
  fin_cases m <;> rfl

private lemma contDiff_coord {d : ℕ} (j : Fin d) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).contDiff.of_le le_top

private lemma hasFDerivAt_coord {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).hasFDerivAt

private lemma hasFDerivAt_exp_sub_one (c : ℝ) (j : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (c * (x j - 1)))
      (c • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j) witnessMuStar := by
  have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * (x j - 1))
      (c • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j) witnessMuStar :=
    ((hasFDerivAt_coord j witnessMuStar).sub_const 1).const_mul c
  have hcomp := (Real.hasDerivAt_exp (c * (witnessMuStar j - 1))).comp_hasFDerivAt
    witnessMuStar hinner
  have hval : c * (witnessMuStar j - 1) = 0 := by
    fin_cases j <;> simp [witnessMuStar]
  rw [hval, Real.exp_zero, one_smul] at hcomp
  exact hcomp

private lemma hasFDerivAt_sq_sub_one (j : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x j - (1 : ℝ)) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) witnessMuStar := by
  have hsub := (hasFDerivAt_coord j witnessMuStar).sub_const (1 : ℝ)
  have hmul : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x j - (1 : ℝ)) * (x j - (1 : ℝ)))
      (((witnessMuStar j : ℝ) - 1) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        ((witnessMuStar j : ℝ) - 1) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      witnessMuStar :=
    hsub.mul hsub
  simp_rw [← sq] at hmul
  have hval : (witnessMuStar j : ℝ) - 1 = 0 := by
    fin_cases j <;> simp [witnessMuStar]
  rw [hval, zero_smul, add_zero] at hmul
  exact hmul

private lemma witnessVs_contDiffAt (m k : Fin 2) :
    ContDiffAt ℝ 2 (fun x ↦ witnessVs m x k) witnessMuStar := by
  have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord 0
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord 1
  fin_cases m <;> fin_cases k
  · exact ((contDiff_const.mul ((h0.sub contDiff_const).const_smul (2 : ℝ)).exp).add
      ((h1.sub contDiff_const).pow 2)).contDiffAt
  · exact (((h1.sub contDiff_const).exp).add ((h0.sub contDiff_const).pow 2)).contDiffAt
  · exact (((h1.sub contDiff_const).exp).add ((h0.sub contDiff_const).pow 2)).contDiffAt
  · exact ((contDiff_const.add ((h0.sub contDiff_const).pow 2)).add
      ((h1.sub contDiff_const).pow 2)).contDiffAt

private lemma witnessWs_ne_zero (m k : Fin 2) : witnessWs m k ≠ 0 := by
  fin_cases m <;> fin_cases k <;> simp [witnessWs]

private lemma witnessVs_eq_witnessWs (m k : Fin 2) :
    witnessVs m witnessMuStar k = witnessWs m k := by
  fin_cases m <;> fin_cases k <;> simp [witnessVs, witnessWs, witnessMuStar]

private lemma residualJacobian_witness_zero :
    residualJacobian (witnessVs 0) (witnessWs 0) witnessMuStar =
      Matrix.of (fun k j : Fin 2 ↦
        match k.val, j.val with
        | 0, 0 => (2 : ℝ)
        | 1, 1 => (1 : ℝ)
        | _, _ => (0 : ℝ)) := by
  ext k j
  have hdiff : DifferentiableAt ℝ (fun x ↦ witnessVs 0 x k) witnessMuStar :=
    (witnessVs_contDiffAt 0 k).differentiableAt (by simp)
  rw [residualJacobian_apply_eq_div j (witnessWs_ne_zero 0 k) hdiff]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · have hd : HasFDerivAt (fun x ↦ witnessVs 0 x 0)
        ((2 : ℝ) • ((2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) + 0)
        witnessMuStar :=
      ((hasFDerivAt_exp_sub_one 2 0).const_mul 2).add (hasFDerivAt_sq_sub_one 1)
    rw [hd.fderiv]
    fin_cases j <;> simp [witnessWs]
  · have hexp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1 - 1))
        ((1 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) witnessMuStar := by
      simpa only [one_mul] using hasFDerivAt_exp_sub_one 1 1
    have hd : HasFDerivAt (fun x ↦ witnessVs 0 x 1)
        ((1 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 + 0) witnessMuStar :=
      hexp1.add (hasFDerivAt_sq_sub_one 0)
    rw [hd.fderiv]
    fin_cases j <;> simp [witnessWs]

private lemma residualJacobian_witness_one :
    residualJacobian (witnessVs 1) (witnessWs 1) witnessMuStar =
      Matrix.of (fun k j : Fin 2 ↦
        match k.val, j.val with
        | 0, 1 => (1 : ℝ)
        | _, _ => (0 : ℝ)) := by
  ext k j
  have hdiff : DifferentiableAt ℝ (fun x ↦ witnessVs 1 x k) witnessMuStar :=
    (witnessVs_contDiffAt 1 k).differentiableAt (by simp)
  rw [residualJacobian_apply_eq_div j (witnessWs_ne_zero 1 k) hdiff]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · have hexp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1 - 1))
        ((1 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) witnessMuStar := by
      simpa only [one_mul] using hasFDerivAt_exp_sub_one 1 1
    have hd : HasFDerivAt (fun x ↦ witnessVs 1 x 0)
        ((1 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 + 0) witnessMuStar :=
      hexp1.add (hasFDerivAt_sq_sub_one 0)
    rw [hd.fderiv]
    fin_cases j <;> simp [witnessWs]
  · have hd : HasFDerivAt (fun x ↦ witnessVs 1 x 1) ((0 + 0) + 0) witnessMuStar :=
      ((hasFDerivAt_const (3 : ℝ) witnessMuStar).add (hasFDerivAt_sq_sub_one 0)).add
        (hasFDerivAt_sq_sub_one 1)
    rw [hd.fderiv]
    fin_cases j <;> simp [witnessWs]

private lemma gaussNewton_witnessPrefix_eq :
    gaussNewtonMatrix witnessVsPrefix witnessWsPrefix witnessMuStar =
      Matrix.diagonal ![(4 : ℝ), 1] := by
  rw [gaussNewtonMatrix_def, Fin.sum_univ_one]
  change (residualJacobian (witnessVs 0) (witnessWs 0) witnessMuStar)ᵀ *
      residualJacobian (witnessVs 0) (witnessWs 0) witnessMuStar =
    Matrix.diagonal ![(4 : ℝ), 1]
  rw [residualJacobian_witness_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  norm_num

private lemma gaussNewton_witness_eq :
    gaussNewtonMatrix witnessVs witnessWs witnessMuStar =
      Matrix.diagonal ![(4 : ℝ), 2] := by
  rw [← witnessVs_snoc, ← witnessWs_snoc, gaussNewtonMatrix_snoc]
  rw [gaussNewton_witnessPrefix_eq, residualJacobian_witness_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  norm_num

private lemma maxMin_diagonal_fin_two_of_ge {a b : ℝ} (hab : a ≤ b) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![b, a]
    let hD : D.IsHermitian := Matrix.isHermitian_diagonal ![b, a]
    maxEigenvalue hD = b ∧ minEigenvalue hD = a := by
  intro D hD
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hDe₀ : D.toEuclideanLin e₀ = b • e₀ := by
    ext j
    fin_cases j <;> simp [D, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hDe₁ : D.toEuclideanLin e₁ = a • e₁ := by
    ext j
    fin_cases j <;> simp [D, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hmax_le : maxEigenvalue hD ≤ b := by
    rw [maxEigenvalue_def]
    exact Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ by fin_cases i <;> simp [hab]
  have hb_le : b ≤ maxEigenvalue hD := by
    have hup := hD.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
    rw [hDe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm] at hup
    rw [maxEigenvalue_def]
    linarith
  have ha_le : a ≤ minEigenvalue hD := by
    rw [minEigenvalue_def]
    have hlast :
        (⟨2 - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ :
          Fin (Fintype.card (Fin 2))) =
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      Fin.ext (by simp)
    rw [hlast]
    exact Matrix.le_eigenvalues₀_last_diagonal fun i ↦ by fin_cases i <;> simp [hab]
  have hmin_le : minEigenvalue hD ≤ a := by
    have hlo := hD.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₁
    rw [hDe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm] at hlo
    have hlast :
        (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
          Fin (Fintype.card (Fin 2))) =
          ⟨2 - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ :=
      Fin.ext (by simp)
    rw [hlast] at hlo
    rw [minEigenvalue_def]
    linarith
  exact ⟨le_antisymm hmax_le hb_le, le_antisymm hmin_le ha_le⟩

/-- **Concrete `d = 2` nonlinear smooth forward-model witness**:
verifies admissibility of `witnessMuStar` in `admissibleParamBox witnessLower witnessUpper`,
`C²` regularity and noiseless nonzero virtual data `witnessWs`, nonlinearity of `witnessVs`,
exact Gauss–Newton Hessian identities via `TauCeti.hessianOperator` for both `n = 1`
(`witnessVsPrefix`) and `n = 2` (`witnessVs`), positive definiteness `H₁.PosDef` and `H₂.PosDef`,
exact eigenvalues `(4, 1)` and `(4, 2)`, condition-number reduction `β₂ = 2 < 4 = β₁`, and
strict growth of `λ_min` from `1` to `2`. -/
theorem parameterEstimation_nonlinear_fin_two_witness :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let H1 := gaussNewtonMatrix witnessVsPrefix witnessWsPrefix witnessMuStar
    let H2 := gaussNewtonMatrix witnessVs witnessWs witnessMuStar
    let hH1 := gaussNewtonMatrix_isHermitian witnessVsPrefix witnessWsPrefix witnessMuStar
    let hH2 := gaussNewtonMatrix_isHermitian witnessVs witnessWs witnessMuStar
    witnessMuStar ∈ admissibleParamBox witnessLower witnessUpper ∧
      (∀ m k, ContDiffAt ℝ 2 (fun x ↦ witnessVs m x k) witnessMuStar ∧
        witnessWs m k ≠ 0 ∧ witnessVs m witnessMuStar k = witnessWs m k) ∧
      witnessVs 0 (2 • witnessMuStar) 0 ≠ 2 * witnessVs 0 witnessMuStar 0 ∧
      LinearMap.toMatrix b.toBasis b.toBasis
        (TauCeti.hessianOperator (multiLeastSquaresObj witnessVsPrefix witnessWsPrefix)
          witnessMuStar).toLinearMap = H1 ∧
      LinearMap.toMatrix b.toBasis b.toBasis
        (TauCeti.hessianOperator (multiLeastSquaresObj witnessVs witnessWs)
          witnessMuStar).toLinearMap = H2 ∧
      H1.PosDef ∧ H2.PosDef ∧
      maxEigenvalue hH1 = 4 ∧ minEigenvalue hH1 = 1 ∧ condNumber hH1 = 4 ∧
      maxEigenvalue hH2 = 4 ∧ minEigenvalue hH2 = 2 ∧ condNumber hH2 = 2 ∧
      condNumber hH2 < condNumber hH1 ∧
      minEigenvalue hH1 < minEigenvalue hH2 := by
  dsimp only
  set H1 := gaussNewtonMatrix witnessVsPrefix witnessWsPrefix witnessMuStar
  set H2 := gaussNewtonMatrix witnessVs witnessWs witnessMuStar
  set hH1 := gaussNewtonMatrix_isHermitian witnessVsPrefix witnessWsPrefix witnessMuStar
  set hH2 := gaussNewtonMatrix_isHermitian witnessVs witnessWs witnessMuStar
  have hadm : witnessMuStar ∈ admissibleParamBox witnessLower witnessUpper := fun j ↦ by
    fin_cases j <;> simp [witnessMuStar, witnessLower, witnessUpper]
  have hdata : ∀ m k, ContDiffAt ℝ 2 (fun x ↦ witnessVs m x k) witnessMuStar ∧
      witnessWs m k ≠ 0 ∧ witnessVs m witnessMuStar k = witnessWs m k := fun m k ↦
    ⟨witnessVs_contDiffAt m k, witnessWs_ne_zero m k, witnessVs_eq_witnessWs m k⟩
  have hnonlin : witnessVs 0 (2 • witnessMuStar) 0 ≠ 2 * witnessVs 0 witnessMuStar 0 := by
    simp only [witnessVs, witnessMuStar, PiLp.smul_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq]
    norm_num
    have hexp : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    linarith
  have hgn1 := toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton
    (vs := witnessVsPrefix) (ws := witnessWsPrefix) (μStar := witnessMuStar)
    (fun _ k ↦ witnessVs_contDiffAt 0 k) (fun _ k ↦ witnessWs_ne_zero 0 k)
    (fun _ k ↦ witnessVs_eq_witnessWs 0 k)
  have hgn2 := toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton
    witnessVs_contDiffAt witnessWs_ne_zero witnessVs_eq_witnessWs
  have hD1 : H1 = Matrix.diagonal ![(4 : ℝ), 1] := gaussNewton_witnessPrefix_eq
  have hD2 : H2 = Matrix.diagonal ![(4 : ℝ), 2] := gaussNewton_witness_eq
  have hH1_pd : H1.PosDef := by
    rw [hD1]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH2_pd : H2.PosDef := by
    rw [hD2]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨hmax1_d, hmin1_d⟩ := maxMin_diagonal_fin_two_of_ge (show (1 : ℝ) ≤ 4 by norm_num)
  obtain ⟨hmax2_d, hmin2_d⟩ := maxMin_diagonal_fin_two_of_ge (show (2 : ℝ) ≤ 4 by norm_num)
  have hmax1 : maxEigenvalue hH1 = 4 := (maxEigenvalue_congr hD1 hH1 _).trans hmax1_d
  have hmin1 : minEigenvalue hH1 = 1 := (minEigenvalue_congr hD1 hH1 _).trans hmin1_d
  have hmax2 : maxEigenvalue hH2 = 4 := (maxEigenvalue_congr hD2 hH2 _).trans hmax2_d
  have hmin2 : minEigenvalue hH2 = 2 := (minEigenvalue_congr hD2 hH2 _).trans hmin2_d
  have hbeta1 : condNumber hH1 = 4 := by
    rw [condNumber_def, hmax1, hmin1, div_one]
  have hbeta2 : condNumber hH2 = 2 := by
    rw [condNumber_def, hmax2, hmin2]
    norm_num
  have hbeta_lt : condNumber hH2 < condNumber hH1 := by linarith
  have hmin_lt : minEigenvalue hH1 < minEigenvalue hH2 := by linarith
  exact ⟨hadm, hdata, hnonlin, hgn1, hgn2, hH1_pd, hH2_pd, hmax1, hmin1, hbeta1, hmax2, hmin2,
    hbeta2, hbeta_lt, hmin_lt⟩

end Witness

end Papers.arxiv_2404_15797
