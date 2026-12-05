module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Pragliola, Daniela Calvetti, and Erkki
   Somersalo, "An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023",
   arXiv:2405.03343 (v1), https://arxiv.org/abs/2405.03343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Papers.arxiv_2405_03343.BayesianModel
public import Papers.arxiv_2405_03343.CompleteElectrodeModel
public import Papers.arxiv_2405_03343.MeshIncidence
public import Papers.arxiv_2405_03343.ThetaUpdate

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Hybrid Iterative Alternating Sequential (IAS) Algorithm for Nonlinear EIT

This module formalizes the sparsity-promoting hybrid Iterative Alternating Sequential (IAS)
algorithm, its sensitivity-based scale selection, Gauss–Newton forward-model linearization,
adjoint Woodbury push-through duality, coordinate-descent monotonicity, fixed-point optimality,
and two-phase state machine from Monica Pragliola, Daniela Calvetti, and Erkki Somersalo,
*An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023*
(`arXiv:2405.03343v1`, Section 4).

## Main declarations

- **Sensitivity-based scale selection**:
  - `Papers.«arxiv-2405.03343».jacobianMatrix`: Jacobian matrix of a forward map
    `F : (n → ℝ) → (m → ℝ)` computed from its Fréchet derivative `fderiv ℝ F ξ`.
  - `Papers.«arxiv-2405.03343».sensitivityScale`: componentwise scale parameter
    `ϑ^{(1)}_j = ϑ^* / ‖(DF(0) L⁺) e_j‖₂²`.
  - `Papers.«arxiv-2405.03343».fderiv_comp_pinv_single`,
    `Papers.«arxiv-2405.03343».sensitivityScale_pos`: exact identification of the `j`-th column
    of `DF(0) L⁺` with the directional derivative `∂_{ζ_j} F(L⁺ ζ)|_{ζ = 0}`, and strict
    positivity for nonzero sensitivity columns.
- **`ζ`-subproblem, `α`-reparametrization, and constrained/unconstrained equivalence**:
  - `Papers.«arxiv-2405.03343».zetaSubObj`, `Papers.«arxiv-2405.03343».alphaSubObj`:
    fixed-variance `ζ`-update and whitened `α`-update subproblem objectives.
  - `Papers.«arxiv-2405.03343».gibbsEnergy_eq_zetaSubObj_add`,
    `Papers.«arxiv-2405.03343».gibbsEnergy_eq_data_add_sum_thetaSubObj`: exact decoupling of
    `gibbsEnergy` into the `ζ`-subproblem and `N` independent 1D `thetaSubObj` problems.
  - `Papers.«arxiv-2405.03343».alphaSubObj_eq_two_mul_zetaSubObj_on_range`,
    `Papers.«arxiv-2405.03343».isMin_alphaSubObj_iff_isMin_zetaSubObj_on_range`: strict equivalence
    between unconstrained global minimization of `alphaSubObj` over `ℝ^N` and constrained
    minimization of `zetaSubObj` over `Set.range L.mulVec` via `ζ = D_θ^{1/2} α`.
- **Gauss–Newton linearization, normal equations, and adjoint push-through duality**:
  - `Papers.«arxiv-2405.03343».gnLinearizedRhs`,
    `Papers.«arxiv-2405.03343».gnLinearizedMatrix`, `Papers.«arxiv-2405.03343».tikhonovSubObj`:
    Gauss–Newton linearized data vector `y`, Jacobian matrix `A = Σ^{-1/2} DF(ξ^k) L_θ⁺`, and
    quadratic Tikhonov subproblem objective.
  - `Papers.«arxiv-2405.03343».tikhonovNormalSol`,
    `Papers.«arxiv-2405.03343».tikhonovAdjointDual`,
    `Papers.«arxiv-2405.03343».tikhonovAdjointSol`: normal-equation update `(Aᵀ A + I_N)⁻¹ Aᵀ y`
    and low-dimensional adjoint dual update `Aᵀ (A Aᵀ + I_m)⁻¹ y`.
  - `Papers.«arxiv-2405.03343».tikhonovNormalSol_eq_tikhonovAdjointSol`,
    `Papers.«arxiv-2405.03343».isUniqueMin_tikhonovSubObj`,
    `Papers.«arxiv-2405.03343».mem_range_weightedIncidence_gnUpdate`,
    `Papers.«arxiv-2405.03343».gnLinearized_exact_linear`: exact primal-dual equivalence, unique
    global minimization, automatic range membership `α^{k+1} ∈ Set.range L_θ.mulVec`, and
    one-step exactness for linear forward models.
- **Coordinate-descent monotonicity, fixed-point MAP optimality, and two-phase Hybrid IAS**:
  - `Papers.«arxiv-2405.03343».iasThetaUpdate`,
    `Papers.«arxiv-2405.03343».gibbsEnergy_iasThetaUpdate_le`,
    `Papers.«arxiv-2405.03343».gibbsEnergy_iasThetaUpdate_eq_iff`: exact coordinatewise variance
    update and strict Gibbs energy descent.
  - `Papers.«arxiv-2405.03343».linearIasStep`,
    `Papers.«arxiv-2405.03343».gibbsEnergy_linearIasStep_le`,
    `Papers.«arxiv-2405.03343».gibbsEnergy_linearIasStep_eq_iff`,
    `Papers.«arxiv-2405.03343».isGibbsMAPEstimate_of_linearIasStep_fixed`: linear-forward IAS
    step, monotone Gibbs energy descent, strict descent away from fixed points, and global MAP
    optimality of fixed points when `1 ≤ r` and `0 < focalityParam r β`.
  - `Papers.«arxiv-2405.03343».gnInnerIter`, `Papers.«arxiv-2405.03343».relThetaChange`,
    `Papers.«arxiv-2405.03343».shouldStopIAS`, `Papers.«arxiv-2405.03343».iasPhaseLoop`,
    `Papers.«arxiv-2405.03343».hybridIAS`, `Papers.«arxiv-2405.03343».hybridIAS_invariants`,
    `Papers.«arxiv-2405.03343».exists_hybridIAS_eit_pipeline_witness`: nonlinear Gauss–Newton
    inner loop, relative-change stopping criterion, two-phase Hybrid IAS state machine preserving
    `ζ ∈ Set.range L.mulVec` and `∀ j, 0 < θ j`, and joint end-to-end instantiation connecting the
    unit-disc CEM forward operator, planar diamond mesh incidence matrix, white-noise Gibbs
    energy, and consistent KTC23 hyperparameters.

## Source correspondence

- Section 4 (`\label{sec:ias}`, `arXiv:2405.03343v1` lines 380–555):
  - `\label{eq:thstar}` (lines 446–449): `jacobianMatrix`, `fderiv_comp_pinv_single`,
    `sensitivityScale`, `sensitivityScale_pos` (reading `F(\mathsf{L}^{\dagger}\zeta_j)` as
    shorthand for differentiating `F(\mathsf{L}^{\dagger}\zeta)` with respect to `\zeta_j` at
    `\zeta = 0`, as stated on line 449).
  - `\label{eq:rcth}` (lines 463–470): `relThetaChange`, `shouldStopIAS`.
  - `\label{eq:subzeta}`, `\label{eq:subalpha}` (lines 486–506): `zetaSubObj`, `alphaSubObj`,
    `gibbsEnergy_eq_zetaSubObj_add`, `gibbsEnergy_eq_data_add_sum_thetaSubObj`,
    `alphaSubObj_eq_two_mul_zetaSubObj_on_range`,
    `isMin_alphaSubObj_iff_isMin_zetaSubObj_on_range`.
  - `\label{eq:step3a1}`, `\label{eq:step3a2}`, `\label{eq:linsys2}` (lines 507–531):
    `gnLinearizedRhs`, `gnLinearizedMatrix`, `gnLinearized_residual_eq`, `tikhonovSubObj`,
    `tikhonovNormalSol`, `tikhonovAdjointDual`, `tikhonovAdjointSol`,
    `tikhonovNormalSol_eq_tikhonovAdjointSol`, `isUniqueMin_tikhonovSubObj`,
    `mem_range_weightedIncidence_gnUpdate`, `gnLinearized_exact_linear`, `gnInnerIter` (writing
    `\xi^{k+1} = \mathsf{L}_{\theta^k}^{\dagger} \alpha^{k+1}` for the updated nodal vector).
  - `\label{update_theta}`, `\label{eq:par_hyb}`, Figure 1 (lines 386–430, 535–553):
    `iasThetaUpdate`, `gibbsEnergy_iasThetaUpdate_le`, `linearIasStep`,
    `gibbsEnergy_linearIasStep_le`, `isGibbsMAPEstimate_of_linearIasStep_fixed`, `iasPhaseLoop`,
    `hybridIAS`, `hybridIAS_invariants`, `exists_hybridIAS_eit_pipeline_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_03343

/-! ### 1. Sensitivity-based scale parameter selection -/

section SensitivityScale

variable {m n N : Type*}

/-- Jacobian matrix of a forward map `F : (n → ℝ) → (m → ℝ)` at `ξ : n → ℝ`, extracted from its
Fréchet derivative `fderiv ℝ F ξ` via the standard basis representation `LinearMap.toMatrix'`. -/
noncomputable def jacobianMatrix [Fintype n] [DecidableEq n]
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) : Matrix m n ℝ :=
  LinearMap.toMatrix' ((fderiv ℝ F ξ).toLinearMap)

/-- Definitional formula for `jacobianMatrix`. -/
theorem jacobianMatrix_def [Fintype n] [DecidableEq n] (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) :
    jacobianMatrix F ξ = LinearMap.toMatrix' ((fderiv ℝ F ξ).toLinearMap) := rfl

/-- When `F` has Fréchet derivative `DF.mulVecLin` at `ξ`, its `jacobianMatrix` at `ξ` equals
`DF`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt [Fintype n] [DecidableEq n] {F : (n → ℝ) → (m → ℝ)}
    {DF : Matrix m n ℝ} {ξ : n → ℝ}
    (hF : HasFDerivAt F (DF.mulVecLin.toContinuousLinearMap) ξ) :
    jacobianMatrix F ξ = DF := by
  rw [jacobianMatrix_def, hF.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.mulVec_single]

/-- Directional derivative of the composite forward map `ζ ↦ F (L⁺ *ᵥ ζ)` at `ζ = 0` along the
`j`-th coordinate vector `Pi.single j 1`: when `F` has Fréchet derivative `DF.mulVecLin` at `0`,
this partial derivative equals the `j`-th column of `DF * L.pinv`. -/
theorem fderiv_comp_pinv_single [Fintype n] [Fintype N] [DecidableEq N] {F : (n → ℝ) → (m → ℝ)}
    {DF : Matrix m n ℝ} (L : Matrix N n ℝ)
    (hF : HasFDerivAt F (DF.mulVecLin.toContinuousLinearMap) 0) (j : N) :
    fderiv ℝ (fun ζ : N → ℝ ↦ F (L.pinv *ᵥ ζ)) 0 (Pi.single j 1) =
      fun i ↦ (DF * L.pinv) i j := by
  have hlin : HasFDerivAt (fun ζ : N → ℝ ↦ L.pinv *ᵥ ζ)
      (L.pinv.mulVecLin.toContinuousLinearMap) 0 :=
    L.pinv.mulVecLin.toContinuousLinearMap.hasFDerivAt
  have hF0 : HasFDerivAt F (DF.mulVecLin.toContinuousLinearMap) (L.pinv *ᵥ (0 : N → ℝ)) := by
    simpa only [Matrix.mulVec_zero] using hF
  have hcomp : HasFDerivAt (fun ζ : N → ℝ ↦ F (L.pinv *ᵥ ζ))
      (DF.mulVecLin.toContinuousLinearMap.comp L.pinv.mulVecLin.toContinuousLinearMap) 0 :=
    hF0.comp 0 hlin
  rw [hcomp.fderiv]
  ext i
  change (DF *ᵥ (L.pinv *ᵥ Pi.single j 1)) i = (DF * L.pinv) i j
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

section ScaleParam

variable [Fintype m] [Fintype n] [Fintype N]

/-- Sensitivity-based Phase I scale parameter
`ϑ^{(1)}_j = ϑ^* / ∑_i ((J_zero * L.pinv) i j) ^ 2`
weighting each increment variance inversely by the squared Euclidean norm of the `j`-th sensitivity
column `∂_{ζ_j} F(L⁺ ζ)|_{ζ = 0}`. -/
noncomputable def sensitivityScale (ϑStar : ℝ) (J_zero : Matrix m n ℝ) (L : Matrix N n ℝ)
    (j : N) : ℝ :=
  ϑStar / ∑ i : m, ((J_zero * L.pinv) i j) ^ 2

/-- Definitional formula for `sensitivityScale`. -/
theorem sensitivityScale_def (ϑStar : ℝ) (J_zero : Matrix m n ℝ) (L : Matrix N n ℝ) (j : N) :
    sensitivityScale ϑStar J_zero L j =
      ϑStar / ∑ i : m, ((J_zero * L.pinv) i j) ^ 2 := rfl

/-- Equivalent norm-squared form of `sensitivityScale` in terms of `EuclideanSpace ℝ m`. -/
theorem sensitivityScale_eq_div_norm_sq (ϑStar : ℝ) (J_zero : Matrix m n ℝ)
    (L : Matrix N n ℝ) (j : N) :
    sensitivityScale ϑStar J_zero L j =
      ϑStar / ‖WithLp.toLp 2 (fun i : m ↦ (J_zero * L.pinv) i j)‖ ^ 2 := by
  rw [sensitivityScale_def, EuclideanSpace.real_norm_sq_eq]

/-- Equivalent Fréchet-derivative form of `sensitivityScale` when `F` has Jacobian `DF` at `0`. -/
theorem sensitivityScale_eq_div_norm_fderiv_sq [DecidableEq N] {F : (n → ℝ) → (m → ℝ)}
    {DF : Matrix m n ℝ} (ϑStar : ℝ) (L : Matrix N n ℝ)
    (hF : HasFDerivAt F (DF.mulVecLin.toContinuousLinearMap) 0) (j : N) :
    sensitivityScale ϑStar DF L j =
      ϑStar /
        ‖WithLp.toLp 2 (fderiv ℝ (fun ζ : N → ℝ ↦ F (L.pinv *ᵥ ζ)) 0 (Pi.single j 1))‖ ^ 2 := by
  rw [sensitivityScale_eq_div_norm_sq, fderiv_comp_pinv_single L hF j]

/-- Strict positivity of `sensitivityScale` whenever `0 < ϑStar` and the `j`-th sensitivity column
of `J_zero * L.pinv` is nonzero. -/
theorem sensitivityScale_pos {ϑStar : ℝ} {J_zero : Matrix m n ℝ} {L : Matrix N n ℝ} {j : N}
    (hϑ : 0 < ϑStar) (hcol : ∃ i : m, (J_zero * L.pinv) i j ≠ 0) :
    0 < sensitivityScale ϑStar J_zero L j := by
  rw [sensitivityScale_def]
  obtain ⟨i₀, hi₀⟩ := hcol
  have hsum_pos : 0 < ∑ i : m, ((J_zero * L.pinv) i j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ((J_zero * L.pinv) i j)) (Finset.mem_univ i₀))
  exact div_pos hϑ hsum_pos

@[simp, grind =]
theorem sensitivityScale_zero_scale (J_zero : Matrix m n ℝ) (L : Matrix N n ℝ) (j : N) :
    sensitivityScale 0 J_zero L j = 0 := by
  simp [sensitivityScale_def]

end ScaleParam

end SensitivityScale

/-! ### 2. `ζ`-subproblem, `α`-reparametrization, and constrained/unconstrained equivalence -/

section SubproblemReparametrization

variable {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]

/-- Fixed-variance `ζ`-update objective functional
`(1 / 2) * ‖Σ^{-1/2} (b - F (L⁺ ζ))‖₂² + (1 / 2) * ∑_j ζ_j² / θ_j`
minimized in Step 3a / 4a of the IAS iteration. -/
noncomputable def zetaSubObj (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (θ ζ : N → ℝ) : ℝ :=
  (1 / 2) * ∑ i : m, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ ζ))) i) ^ 2 +
    (1 / 2) * ∑ j : N, (ζ j) ^ 2 / θ j

/-- Definitional formula for `zetaSubObj`. -/
theorem zetaSubObj_def (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (θ ζ : N → ℝ) :
    zetaSubObj S_inv_sqrt b F L θ ζ =
      (1 / 2) * ∑ i : m, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ ζ))) i) ^ 2 +
        (1 / 2) * ∑ j : N, (ζ j) ^ 2 / θ j := rfl

/-- Whitened `α`-update objective functional
`‖Σ^{-1/2} (b - F (L_θ⁺ α))‖₂² + ‖α‖₂²`
obtained by the change of variables `α = D_θ^{-1/2} ζ`, `L_θ = D_θ^{-1/2} L`. -/
noncomputable def alphaSubObj [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (θ α : N → ℝ) : ℝ :=
  ∑ i : m, ((S_inv_sqrt *ᵥ (b - F ((weightedIncidence L θ).pinv *ᵥ α))) i) ^ 2 +
    ∑ j : N, (α j) ^ 2

/-- Definitional formula for `alphaSubObj`. -/
theorem alphaSubObj_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (θ α : N → ℝ) :
    alphaSubObj S_inv_sqrt b F L θ α =
      ∑ i : m, ((S_inv_sqrt *ᵥ (b - F ((weightedIncidence L θ).pinv *ᵥ α))) i) ^ 2 +
        ∑ j : N, (α j) ^ 2 := rfl

/-- Exact decomposition of `gibbsEnergy` into `zetaSubObj` plus the `ζ`-independent hyperprior
penalty: for fixed `θ`, minimizing `gibbsEnergy` in `ζ` is identical to minimizing `zetaSubObj`. -/
theorem gibbsEnergy_eq_zetaSubObj_add (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ θ : N → ℝ) :
    gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ =
      zetaSubObj S_inv_sqrt b F L θ ζ +
        ∑ j : N, ((θ j / ϑ j) ^ r - focalityParam r β * Real.log (θ j / ϑ j)) := by
  rw [gibbsEnergy_def, zetaSubObj_def, focalityParam_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Exact coordinatewise decoupling of `gibbsEnergy` for fixed `ζ`: minimizing `gibbsEnergy` in
`θ` reduces to `N` independent one-dimensional `thetaSubObj` minimizations. -/
theorem gibbsEnergy_eq_data_add_sum_thetaSubObj (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ θ : N → ℝ) :
    gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ =
      (1 / 2) * ∑ i : m, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ ζ))) i) ^ 2 +
        ∑ j : N, thetaSubObj r β (ϑ j) (ζ j) (θ j) := by
  rw [gibbsEnergy_def]
  simp only [thetaSubObj_def, focalityParam_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- On the range `α ∈ Set.range (weightedIncidence L θ).mulVec` with positive variances `θ` and
full-column-rank `L`, setting `ζ = diagSqrt θ *ᵥ α` gives `ζ ∈ Set.range L.mulVec` and
`alphaSubObj ... θ α = 2 * zetaSubObj ... θ ζ`. -/
theorem alphaSubObj_eq_two_mul_zetaSubObj_on_range [DecidableEq N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) {L : Matrix N n ℝ}
    {θ α : N → ℝ} (hL : Function.Injective L.mulVec) (hθ : ∀ j, 0 < θ j)
    (hα : α ∈ Set.range (weightedIncidence L θ).mulVec) :
    diagSqrt θ *ᵥ α ∈ Set.range L.mulVec ∧
      alphaSubObj S_inv_sqrt b F L θ α =
        2 * zetaSubObj S_inv_sqrt b F L θ (diagSqrt θ *ᵥ α) := by
  obtain ⟨hpinv, hζ_mem⟩ := pinv_mulVec_eq_weightedIncidence_pinv_of_mem_range hθ hL hα
  refine ⟨hζ_mem, ?_⟩
  rw [alphaSubObj_def, zetaSubObj_def, hpinv]
  have hpen : ∑ j : N, ((diagSqrt θ *ᵥ α) j) ^ 2 / θ j = ∑ j : N, (α j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diagSqrt_mulVec_apply, mul_pow, Real.sq_sqrt (hθ j).le,
      mul_div_cancel_left₀ _ (hθ j).ne']
  rw [hpen]
  ring

/-- Dual evaluation identity: for any `ζ ∈ Set.range L.mulVec`, positive variances `θ`, and
full-column-rank `L`, the whitened vector `α = diagInvSqrt θ *ᵥ ζ` lies in
`Set.range (weightedIncidence L θ).mulVec` and satisfies
`alphaSubObj ... θ α = 2 * zetaSubObj ... θ ζ`. -/
theorem alphaSubObj_diagInvSqrt_eq_two_mul_zetaSubObj [DecidableEq N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) {L : Matrix N n ℝ}
    {θ ζ : N → ℝ} (hL : Function.Injective L.mulVec) (hθ : ∀ j, 0 < θ j)
    (hζ : ζ ∈ Set.range L.mulVec) :
    diagInvSqrt θ *ᵥ ζ ∈ Set.range (weightedIncidence L θ).mulVec ∧
      alphaSubObj S_inv_sqrt b F L θ (diagInvSqrt θ *ᵥ ζ) =
        2 * zetaSubObj S_inv_sqrt b F L θ ζ := by
  rcases hζ with ⟨ξ, rfl⟩
  have hα_mem : diagInvSqrt θ *ᵥ (L *ᵥ ξ) ∈ Set.range (weightedIncidence L θ).mulVec :=
    ⟨ξ, weightedIncidence_mulVec L θ ξ⟩
  have hback : diagSqrt θ *ᵥ (diagInvSqrt θ *ᵥ (L *ᵥ ξ)) = L *ᵥ ξ :=
    diagSqrt_mulVec_diagInvSqrt_mulVec hθ (L *ᵥ ξ)
  refine ⟨hα_mem, ?_⟩
  simpa only [hback] using
    (alphaSubObj_eq_two_mul_zetaSubObj_on_range S_inv_sqrt b F hL hθ hα_mem).2

/-- **Equivalence between unconstrained `α`-minimization and range-constrained `ζ`-minimization.**
For full-column-rank `L` and strictly positive variances `θ`, a vector `αStar : N → ℝ` globally
minimizes `alphaSubObj` over all `ℝ^N` if and only if `ζStar = diagSqrt θ *ᵥ αStar` lies in
`Set.range L.mulVec` and globally minimizes `zetaSubObj` over `Set.range L.mulVec`. -/
theorem isMin_alphaSubObj_iff_isMin_zetaSubObj_on_range [DecidableEq N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) {L : Matrix N n ℝ}
    {θ αStar : N → ℝ} (hL : Function.Injective L.mulVec) (hθ : ∀ j, 0 < θ j) :
    (∀ α : N → ℝ, alphaSubObj S_inv_sqrt b F L θ αStar ≤ alphaSubObj S_inv_sqrt b F L θ α) ↔
      (diagSqrt θ *ᵥ αStar ∈ Set.range L.mulVec ∧
        ∀ ζ ∈ Set.range L.mulVec,
          zetaSubObj S_inv_sqrt b F L θ (diagSqrt θ *ᵥ αStar) ≤
            zetaSubObj S_inv_sqrt b F L θ ζ) := by
  have hα_norm : ∀ α : N → ℝ,
      alphaSubObj S_inv_sqrt b F L θ α =
        (∑ i : m, ((S_inv_sqrt *ᵥ (b - F ((weightedIncidence L θ).pinv *ᵥ α))) i) ^ 2) +
          ‖WithLp.toLp 2 α‖ ^ 2 := fun α ↦ by
    rw [alphaSubObj_def, EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro hmin
    have hmem := mem_range_weightedIncidence_of_isMin (L := L) (θ := θ) hθ
      (Φ := fun ξ ↦ ∑ i : m, ((S_inv_sqrt *ᵥ (b - F ξ)) i) ^ 2)
      (fun α ↦ by simpa only [← hα_norm] using hmin α)
    refine ⟨hmem.2, fun ζ hζ ↦ ?_⟩
    have h1 := (alphaSubObj_eq_two_mul_zetaSubObj_on_range S_inv_sqrt b F hL hθ hmem.1).2
    have h2 := (alphaSubObj_diagInvSqrt_eq_two_mul_zetaSubObj S_inv_sqrt b F hL hθ hζ).2
    have hle := hmin (diagInvSqrt θ *ᵥ ζ)
    linarith
  · rintro ⟨hζ_mem, hmin⟩ α
    have hα_mem : αStar ∈ Set.range (weightedIncidence L θ).mulVec := by
      rcases hζ_mem with ⟨ξ, hξ⟩
      refine ⟨ξ, ?_⟩
      rw [weightedIncidence_mulVec, hξ, diagInvSqrt_mulVec_diagSqrt_mulVec hθ]
    let p : N → ℝ := weightedIncidence L θ *ᵥ ((weightedIncidence L θ).pinv *ᵥ α)
    have hp_mem : p ∈ Set.range (weightedIncidence L θ).mulVec :=
      ⟨(weightedIncidence L θ).pinv *ᵥ α, rfl⟩
    have hp_le_α : alphaSubObj S_inv_sqrt b F L θ p ≤ alphaSubObj S_inv_sqrt b F L θ α := by
      rw [hα_norm p, hα_norm α, weightedIncidence_pinv_mulVec_proj,
        norm_sq_weightedIncidence_proj_add L θ α]
      linarith [sq_nonneg ‖WithLp.toLp 2 (α - p)‖]
    have h1 := (alphaSubObj_eq_two_mul_zetaSubObj_on_range S_inv_sqrt b F hL hθ hα_mem).2
    obtain ⟨hpζ_mem, h2⟩ := alphaSubObj_eq_two_mul_zetaSubObj_on_range S_inv_sqrt b F hL hθ hp_mem
    have hle := hmin (diagSqrt θ *ᵥ p) hpζ_mem
    linarith

end SubproblemReparametrization

/-! ### 3. Gauss–Newton linearization, normal equations, and adjoint push-through duality -/

section GaussNewtonAndDuality

variable {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]

/-- Gauss–Newton linearized right-hand side vector
`y = Σ^{-1/2} (b - F (ξ^k) + DF (ξ^k) ξ^k)` with `ξ^k = L_θ⁺ α^k`. -/
noncomputable def gnLinearizedRhs [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ αk : N → ℝ) : m → ℝ :=
  let ξk := (weightedIncidence L θ).pinv *ᵥ αk
  S_inv_sqrt *ᵥ (b - F ξk + DF ξk *ᵥ ξk)

/-- Definitional formula for `gnLinearizedRhs`. -/
theorem gnLinearizedRhs_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ αk : N → ℝ) :
    gnLinearizedRhs S_inv_sqrt b F DF L θ αk =
      let ξk := (weightedIncidence L θ).pinv *ᵥ αk
      S_inv_sqrt *ᵥ (b - F ξk + DF ξk *ᵥ ξk) := rfl

/-- Gauss–Newton linearized sensitivity matrix
`A = Σ^{-1/2} * DF (ξ^k) * L_θ⁺` with `ξ^k = L_θ⁺ α^k`. -/
noncomputable def gnLinearizedMatrix [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ)
    (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ) (θ αk : N → ℝ) : Matrix m N ℝ :=
  let ξk := (weightedIncidence L θ).pinv *ᵥ αk
  S_inv_sqrt * DF ξk * (weightedIncidence L θ).pinv

/-- Definitional formula for `gnLinearizedMatrix`. -/
theorem gnLinearizedMatrix_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ)
    (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ) (θ αk : N → ℝ) :
    gnLinearizedMatrix S_inv_sqrt DF L θ αk =
      let ξk := (weightedIncidence L θ).pinv *ᵥ αk
      S_inv_sqrt * DF ξk * (weightedIncidence L θ).pinv := rfl

/-- Exact algebraic residual identity for Gauss–Newton linearization:
`y - A α = Σ^{-1/2} (b - (F ξ^k + DF ξ^k *ᵥ (L_θ⁺ *ᵥ (α - α^k))))`. -/
theorem gnLinearized_residual_eq [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ αk α : N → ℝ) :
    gnLinearizedRhs S_inv_sqrt b F DF L θ αk -
        gnLinearizedMatrix S_inv_sqrt DF L θ αk *ᵥ α =
      let ξk := (weightedIncidence L θ).pinv *ᵥ αk
      S_inv_sqrt *ᵥ (b - (F ξk + DF ξk *ᵥ ((weightedIncidence L θ).pinv *ᵥ (α - αk)))) := by
  dsimp only [gnLinearizedRhs, gnLinearizedMatrix]
  set ξk := (weightedIncidence L θ).pinv *ᵥ αk
  have hAα : (S_inv_sqrt * DF ξk * (weightedIncidence L θ).pinv) *ᵥ α =
      S_inv_sqrt *ᵥ (DF ξk *ᵥ ((weightedIncidence L θ).pinv *ᵥ α)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hAα, ← Matrix.mulVec_sub]
  congr 1
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end GaussNewtonAndDuality

/-! ### 3b. Tikhonov normal equations and adjoint push-through system -/

section TikhonovSystems

variable {m N : Type*} [Fintype m]

/-- Quadratic Tikhonov objective `∑_i (y i - (A *ᵥ α) i) ^ 2 + ∑_j (α j) ^ 2` minimized at each
Gauss–Newton linearization step. -/
def tikhonovSubObj [Fintype N] (A : Matrix m N ℝ) (y : m → ℝ) (α : N → ℝ) : ℝ :=
  ∑ i : m, (y i - (A *ᵥ α) i) ^ 2 + ∑ j : N, (α j) ^ 2

/-- Definitional formula for `tikhonovSubObj`. -/
theorem tikhonovSubObj_def [Fintype N] (A : Matrix m N ℝ) (y : m → ℝ) (α : N → ℝ) :
    tikhonovSubObj A y α = ∑ i : m, (y i - (A *ᵥ α) i) ^ 2 + ∑ j : N, (α j) ^ 2 := rfl

@[simp, grind =]
theorem tikhonovSubObj_zero [Fintype N] (A : Matrix m N ℝ) (y : m → ℝ) :
    tikhonovSubObj A y 0 = ∑ i : m, (y i) ^ 2 := by
  simp [tikhonovSubObj_def]

/-- Exact bridge between `tikhonovSubObj A y α` and `Matrix.tikhonovObjective A (toLp 2 y) 1` on
`EuclideanSpace ℝ N`. -/
theorem tikhonovSubObj_eq_matrix_tikhonovObjective [Fintype N] [DecidableEq N]
    (A : Matrix m N ℝ) (y : m → ℝ) (α : N → ℝ) :
    tikhonovSubObj A y α =
      A.tikhonovObjective (WithLp.toLp 2 y) 1 (WithLp.toLp 2 α) := by
  rw [tikhonovSubObj_def, Matrix.tikhonovObjective_def, one_mul,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (A.toEuclideanLin (WithLp.toLp 2 α) - WithLp.toLp 2 y) i =
      (A *ᵥ α) i - y i := rfl
  rw [hcomp]
  ring

/-- Positive definiteness of the primal damped normal matrix `Aᵀ * A + 1`. -/
theorem posDef_transpose_mul_self_add_one [Finite N] [DecidableEq N] (A : Matrix m N ℝ) :
    (Aᵀ * A + 1).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul] using
    Matrix.posDef_conjTranspose_mul_self_add_smul_one A zero_lt_one

/-- Invertibility (`IsUnit`) of the primal damped normal matrix `Aᵀ * A + 1`. -/
theorem isUnit_transpose_mul_self_add_one [Fintype N] [DecidableEq N] (A : Matrix m N ℝ) :
    IsUnit (Aᵀ * A + 1) :=
  (posDef_transpose_mul_self_add_one A).isUnit

/-- Positive definiteness of the dual adjoint system matrix `A * Aᵀ + 1`. -/
theorem posDef_self_mul_transpose_add_one {m' : Type*} [Finite m'] [DecidableEq m'] [Fintype N]
    (A : Matrix m' N ℝ) :
    (A * Aᵀ + 1).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul] using
    Matrix.posDef_self_mul_conjTranspose_add_smul_one A zero_lt_one

/-- Invertibility (`IsUnit`) of the dual adjoint system matrix `A * Aᵀ + 1`. -/
theorem isUnit_self_mul_transpose_add_one [DecidableEq m] [Fintype N] (A : Matrix m N ℝ) :
    IsUnit (A * Aᵀ + 1) :=
  (posDef_self_mul_transpose_add_one A).isUnit

section TikhonovSolutions

variable [Fintype N]

/-- Primal normal-equation Tikhonov update `α^{k+1} = (Aᵀ * A + 1)⁻¹ *ᵥ (Aᵀ *ᵥ y)`. -/
noncomputable def tikhonovNormalSol [DecidableEq N] (A : Matrix m N ℝ) (y : m → ℝ) : N → ℝ :=
  (Aᵀ * A + 1)⁻¹ *ᵥ (Aᵀ *ᵥ y)

/-- Definitional formula for `tikhonovNormalSol`. -/
theorem tikhonovNormalSol_def [DecidableEq N] (A : Matrix m N ℝ) (y : m → ℝ) :
    tikhonovNormalSol A y = (Aᵀ * A + 1)⁻¹ *ᵥ (Aᵀ *ᵥ y) := rfl

@[simp, grind =]
theorem tikhonovNormalSol_zero_rhs [DecidableEq N] (A : Matrix m N ℝ) :
    tikhonovNormalSol A 0 = 0 := by
  simp [tikhonovNormalSol_def]

/-- Adjoint dual variable `w = (A * Aᵀ + 1)⁻¹ *ᵥ y` solving the `m × m` dual system
`(A Aᵀ + I_m) w = y`. -/
noncomputable def tikhonovAdjointDual [DecidableEq m] (A : Matrix m N ℝ) (y : m → ℝ) : m → ℝ :=
  (A * Aᵀ + 1)⁻¹ *ᵥ y

/-- Definitional formula for `tikhonovAdjointDual`. -/
theorem tikhonovAdjointDual_def [DecidableEq m] (A : Matrix m N ℝ) (y : m → ℝ) :
    tikhonovAdjointDual A y = (A * Aᵀ + 1)⁻¹ *ᵥ y := rfl

/-- Adjoint push-through update `α^{k+1} = Aᵀ *ᵥ w` with `w = (A * Aᵀ + 1)⁻¹ *ᵥ y`. -/
noncomputable def tikhonovAdjointSol [DecidableEq m] (A : Matrix m N ℝ) (y : m → ℝ) : N → ℝ :=
  Aᵀ *ᵥ tikhonovAdjointDual A y

/-- Definitional formula for `tikhonovAdjointSol`. -/
theorem tikhonovAdjointSol_def [DecidableEq m] (A : Matrix m N ℝ) (y : m → ℝ) :
    tikhonovAdjointSol A y = Aᵀ *ᵥ tikhonovAdjointDual A y := rfl

/-- `tikhonovNormalSol A y` solves the normal linear system `(Aᵀ * A + 1) *ᵥ α = Aᵀ *ᵥ y`. -/
theorem mulVec_tikhonovNormalSol [DecidableEq N] (A : Matrix m N ℝ) (y : m → ℝ) :
    (Aᵀ * A + 1) *ᵥ tikhonovNormalSol A y = Aᵀ *ᵥ y := by
  have hdet : IsUnit (Aᵀ * A + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_add_one A)
  rw [tikhonovNormalSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- `tikhonovAdjointDual A y` solves the dual adjoint system `(A * Aᵀ + 1) *ᵥ w = y`. -/
theorem mulVec_tikhonovAdjointDual [DecidableEq m] (A : Matrix m N ℝ) (y : m → ℝ) :
    (A * Aᵀ + 1) *ᵥ tikhonovAdjointDual A y = y := by
  have hdet : IsUnit (A * Aᵀ + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_self_mul_transpose_add_one A)
  rw [tikhonovAdjointDual_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Bridge identifying `tikhonovNormalSol A y` with `(A.tikhonovMatrix 1) *ᵥ y`. -/
theorem tikhonovNormalSol_eq_tikhonovMatrix_mulVec [DecidableEq N] (A : Matrix m N ℝ)
    (y : m → ℝ) :
    tikhonovNormalSol A y = A.tikhonovMatrix 1 *ᵥ y := by
  rw [tikhonovNormalSol_def, Matrix.tikhonovMatrix_def, Matrix.mulVec_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul]

/-- **Exact equivalence of the primal normal-equation update and the adjoint push-through update.**
For every matrix `A : Matrix m N ℝ` and right-hand side `y : m → ℝ`,
`(Aᵀ * A + 1)⁻¹ *ᵥ (Aᵀ *ᵥ y) = Aᵀ *ᵥ ((A * Aᵀ + 1)⁻¹ *ᵥ y)`. -/
theorem tikhonovNormalSol_eq_tikhonovAdjointSol [DecidableEq m] [DecidableEq N]
    (A : Matrix m N ℝ) (y : m → ℝ) :
    tikhonovNormalSol A y = tikhonovAdjointSol A y := by
  rw [tikhonovNormalSol_eq_tikhonovMatrix_mulVec,
    Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv A zero_lt_one,
    tikhonovAdjointSol_def, tikhonovAdjointDual_def, Matrix.mulVec_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul]

/-- **Unique global minimization of the linearized Tikhonov subproblem.**
`tikhonovNormalSol A y` is the unique global minimizer of `tikhonovSubObj A y` on `N → ℝ`. -/
theorem isUniqueMin_tikhonovSubObj [DecidableEq N] (A : Matrix m N ℝ) (y : m → ℝ) :
    (∀ α : N → ℝ, tikhonovSubObj A y (tikhonovNormalSol A y) ≤ tikhonovSubObj A y α) ∧
      ∀ α : N → ℝ,
        tikhonovSubObj A y α = tikhonovSubObj A y (tikhonovNormalSol A y) ↔
          α = tikhonovNormalSol A y := by
  classical
  have hsol : WithLp.toLp 2 (tikhonovNormalSol A y) =
      (A.tikhonovMatrix 1).toEuclideanLin (WithLp.toLp 2 y) := by
    apply (WithLp.ofLp_injective 2)
    exact tikhonovNormalSol_eq_tikhonovMatrix_mulVec A y
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩
  · rw [tikhonovSubObj_eq_matrix_tikhonovObjective, tikhonovSubObj_eq_matrix_tikhonovObjective,
      hsol]
    exact (Matrix.isLeast_tikhonovObjective A (WithLp.toLp 2 y) zero_lt_one).2
      ⟨WithLp.toLp 2 α, rfl⟩
  · rw [tikhonovSubObj_eq_matrix_tikhonovObjective, tikhonovSubObj_eq_matrix_tikhonovObjective,
      hsol, Matrix.tikhonovObjective_eq_iff A (WithLp.toLp 2 y) zero_lt_one, ← hsol]
    exact (WithLp.toLp_injective 2).eq_iff

/-- **Automatic range membership of every Gauss–Newton linearized update.**
For any `θ` with `∀ j, 0 < θ j`, `DF`, `αk`, and right-hand side `y`, the Tikhonov update
`αNext = tikhonovNormalSol (gnLinearizedMatrix S_inv_sqrt DF L θ αk) y` automatically lies in
`Set.range (weightedIncidence L θ).mulVec`, and its rescaled increment `diagSqrt θ *ᵥ αNext`
automatically lies in `Set.range L.mulVec`. -/
theorem mem_range_weightedIncidence_gnUpdate {n : Type*} [Fintype n] [DecidableEq N]
    (S_inv_sqrt : Matrix m m ℝ) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    {θ : N → ℝ} (hθ : ∀ j, 0 < θ j) (αk : N → ℝ) (y : m → ℝ) :
    let A := gnLinearizedMatrix S_inv_sqrt DF L θ αk
    tikhonovNormalSol A y ∈ Set.range (weightedIncidence L θ).mulVec ∧
      diagSqrt θ *ᵥ tikhonovNormalSol A y ∈ Set.range L.mulVec := by
  intro A
  let ξk := (weightedIncidence L θ).pinv *ᵥ αk
  let B : Matrix m n ℝ := S_inv_sqrt * DF ξk
  have hA_mul : ∀ α : N → ℝ, A *ᵥ α = B *ᵥ ((weightedIncidence L θ).pinv *ᵥ α) := fun α ↦ by
    change (B * (weightedIncidence L θ).pinv) *ᵥ α = B *ᵥ ((weightedIncidence L θ).pinv *ᵥ α)
    exact (Matrix.mulVec_mulVec α B (weightedIncidence L θ).pinv).symm
  refine mem_range_weightedIncidence_of_isMin (L := L) (θ := θ) hθ
    (Φ := fun ξ ↦ ∑ i : m, (y i - (B *ᵥ ξ) i) ^ 2) fun α ↦ ?_
  have hrew : ∀ v : N → ℝ,
      (∑ i : m, (y i - (B *ᵥ ((weightedIncidence L θ).pinv *ᵥ v)) i) ^ 2) +
        ‖WithLp.toLp 2 v‖ ^ 2 = tikhonovSubObj A y v := fun v ↦ by
    rw [tikhonovSubObj_def, EuclideanSpace.real_norm_sq_eq]
    simp_rw [hA_mul v]
  rw [hrew, hrew]
  exact (isUniqueMin_tikhonovSubObj A y).1 α

/-- **Linear forward model exactness of Gauss–Newton linearization.**
When `F ξ = F₀ *ᵥ ξ` with constant Jacobian `DF _ = F₀`, the Gauss–Newton linearized right-hand
side reduces identically to `S_inv_sqrt *ᵥ b` (independent of `αk`), `tikhonovSubObj` coincides
identically with `alphaSubObj`, and a single step of `tikhonovNormalSol` computes the unique global
minimizer of `alphaSubObj` over `ℝ^N` (and, after scaling by `diagSqrt θ`, the unique global
minimizer of `zetaSubObj` over `Set.range L.mulVec`). -/
theorem gnLinearized_exact_linear {n : Type*} [Fintype n] [DecidableEq N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ αk : N → ℝ) :
    let y := gnLinearizedRhs S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) (fun _ ↦ F₀) L θ αk
    let A := gnLinearizedMatrix S_inv_sqrt (fun _ ↦ F₀) L θ αk
    y = S_inv_sqrt *ᵥ b ∧
      A = S_inv_sqrt * F₀ * (weightedIncidence L θ).pinv ∧
      (∀ α : N → ℝ,
        tikhonovSubObj A y α = alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ α) ∧
      (∀ α : N → ℝ,
        alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ (tikhonovNormalSol A y) ≤
          alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ α) := by
  intro y A
  have hy : y = S_inv_sqrt *ᵥ b := by
    dsimp [y, gnLinearizedRhs]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hobj : ∀ α : N → ℝ,
      tikhonovSubObj A y α = alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ α := fun α ↦ by
    rw [hy, tikhonovSubObj_def, alphaSubObj_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hres : (S_inv_sqrt *ᵥ b) i - (A *ᵥ α) i =
        (S_inv_sqrt *ᵥ (b - F₀ *ᵥ ((weightedIncidence L θ).pinv *ᵥ α))) i := by
      dsimp [A, gnLinearizedMatrix]
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hres]
  refine ⟨hy, rfl, hobj, fun α ↦ ?_⟩
  rw [← hobj, ← hobj]
  exact (isUniqueMin_tikhonovSubObj A y).1 α

end TikhonovSolutions

end TikhonovSystems

/-! ### 4. IAS coordinate descent, monotonicity, fixed-point MAP optimality, and Hybrid IAS -/

section IASTheta

variable {N : Type*}

/-- Componentwise IAS variance update `θ^{k+1}_j = thetaUpdateSol r β (ϑ j) (ζ j)`. -/
noncomputable def iasThetaUpdate (r β : ℝ) (ϑ ζ : N → ℝ) : N → ℝ :=
  fun j ↦ thetaUpdateSol r β (ϑ j) (ζ j)

/-- Definitional formula for `iasThetaUpdate`. -/
theorem iasThetaUpdate_def (r β : ℝ) (ϑ ζ : N → ℝ) :
    iasThetaUpdate r β ϑ ζ = fun j ↦ thetaUpdateSol r β (ϑ j) (ζ j) := rfl

@[simp, grind =]
theorem iasThetaUpdate_apply (r β : ℝ) (ϑ ζ : N → ℝ) (j : N) :
    iasThetaUpdate r β ϑ ζ j = thetaUpdateSol r β (ϑ j) (ζ j) := rfl

/-- Strict positivity of every component of `iasThetaUpdate r β ϑ ζ` in the admissible
generalized-gamma parameter regime. -/
theorem iasThetaUpdate_pos {r β : ℝ} {ϑ : N → ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β))
    (hϑ : ∀ j, 0 < ϑ j) (ζ : N → ℝ) (j : N) :
    0 < iasThetaUpdate r β ϑ ζ j :=
  thetaUpdateSol_pos hrβ (hϑ j) (ζ j)

end IASTheta

section IASAlgorithm

variable {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]

/-- Monotonicity of `gibbsEnergy` under the `θ`-update step: for any fixed `ζ` and any positive
variance vector `θ`, `iasThetaUpdate r β ϑ ζ` globally minimizes `gibbsEnergy` in `θ`. -/
theorem gibbsEnergy_iasThetaUpdate_le (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) {r β : ℝ} {ϑ ζ θ : N → ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β))
    (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    gibbsEnergy S_inv_sqrt b F L r β ϑ ζ (iasThetaUpdate r β ϑ ζ) ≤
      gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ := by
  rw [gibbsEnergy_eq_data_add_sum_thetaSubObj, gibbsEnergy_eq_data_add_sum_thetaSubObj]
  gcongr with j _
  exact thetaUpdateSol_isMin hrβ (hϑ j) (ζ j) (hθ j)

/-- Strict-descent characterization of the `θ`-update step: equality of Gibbs energy holds if and
only if `θ` already equals `iasThetaUpdate r β ϑ ζ`. -/
theorem gibbsEnergy_iasThetaUpdate_eq_iff (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) {r β : ℝ} {ϑ ζ θ : N → ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β))
    (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    gibbsEnergy S_inv_sqrt b F L r β ϑ ζ (iasThetaUpdate r β ϑ ζ) =
        gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ ↔
      θ = iasThetaUpdate r β ϑ ζ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [gibbsEnergy_eq_data_add_sum_thetaSubObj, gibbsEnergy_eq_data_add_sum_thetaSubObj,
    add_right_inj] at heq
  have hle : ∀ j ∈ (Finset.univ : Finset N),
      thetaSubObj r β (ϑ j) (ζ j) (iasThetaUpdate r β ϑ ζ j) ≤
        thetaSubObj r β (ϑ j) (ζ j) (θ j) :=
    fun j _ ↦ thetaUpdateSol_isMin hrβ (hϑ j) (ζ j) (hθ j)
  have hcoord : ∀ j : N,
      thetaSubObj r β (ϑ j) (ζ j) (iasThetaUpdate r β ϑ ζ j) =
        thetaSubObj r β (ϑ j) (ζ j) (θ j) := by
    intro j
    by_contra hne
    have hlt : thetaSubObj r β (ϑ j) (ζ j) (iasThetaUpdate r β ϑ ζ j) <
        thetaSubObj r β (ϑ j) (ζ j) (θ j) := lt_of_le_of_ne (hle j (Finset.mem_univ j)) hne
    have hsum_lt := Finset.sum_lt_sum hle ⟨j, Finset.mem_univ j, hlt⟩
    linarith
  ext j
  have hmin_θ : IsMinOn (thetaSubObj r β (ϑ j) (ζ j)) (Set.Ioi 0) (θ j) := by
    intro u hu
    rw [← hcoord j]
    exact thetaUpdateSol_isMin hrβ (hϑ j) (ζ j) hu
  have hr_ne : r ≠ 0 := by
    rcases hrβ with ⟨hr, _⟩ | ⟨hr, _⟩ <;> [exact hr.ne'; exact hr.ne]
  have huniq := (isUniqueMin_of_thetaFirstOrderRes_eq_zero hr_ne (hϑ j)
    (thetaUpdateSol_pos hrβ (hϑ j) (ζ j)) (thetaFirstOrderRes_thetaUpdateSol hrβ (hϑ j) (ζ j))).2
  exact (huniq (θ j) (hθ j)).mp hmin_θ

/-- Exact `ζ`-update for a linear forward model `F(ξ) = F₀ *ᵥ ξ` at fixed variance vector `θ`:
solves the whitened Tikhonov system `(Aᵀ A + I) α = Aᵀ y` with `A = S_inv_sqrt * F₀ * L_θ⁺` and
`y = S_inv_sqrt *ᵥ b`, then maps back `ζ = D_θ^{1/2} α`. -/
noncomputable def linearIasZetaUpdate [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ) (θ : N → ℝ) : N → ℝ :=
  diagSqrt θ *ᵥ
    tikhonovNormalSol (S_inv_sqrt * F₀ * (weightedIncidence L θ).pinv) (S_inv_sqrt *ᵥ b)

/-- Definitional formula for `linearIasZetaUpdate`. -/
theorem linearIasZetaUpdate_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ) (θ : N → ℝ) :
    linearIasZetaUpdate S_inv_sqrt b F₀ L θ =
      diagSqrt θ *ᵥ
        tikhonovNormalSol (S_inv_sqrt * F₀ * (weightedIncidence L θ).pinv) (S_inv_sqrt *ᵥ b) := rfl

/-- `linearIasZetaUpdate` always produces an increment vector in `Set.range L.mulVec` whenever
`∀ j, 0 < θ j`. -/
theorem mem_range_linearIasZetaUpdate [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ) {θ : N → ℝ} (hθ : ∀ j, 0 < θ j) :
    linearIasZetaUpdate S_inv_sqrt b F₀ L θ ∈ Set.range L.mulVec :=
  (mem_range_weightedIncidence_gnUpdate S_inv_sqrt (fun _ ↦ F₀) L hθ 0 (S_inv_sqrt *ᵥ b)).2

/-- `linearIasZetaUpdate` uniquely minimizes `zetaSubObj` over `Set.range L.mulVec` when `L` has
full column rank and `∀ j, 0 < θ j`. -/
theorem isUniqueMin_linearIasZetaUpdate [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) {L : Matrix N n ℝ} {θ : N → ℝ}
    (hL : Function.Injective L.mulVec) (hθ : ∀ j, 0 < θ j) :
    (∀ ζ ∈ Set.range L.mulVec,
        zetaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ
            (linearIasZetaUpdate S_inv_sqrt b F₀ L θ) ≤
          zetaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ ζ) ∧
      ∀ ζ ∈ Set.range L.mulVec,
        zetaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ ζ =
            zetaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ
              (linearIasZetaUpdate S_inv_sqrt b F₀ L θ) ↔
          ζ = linearIasZetaUpdate S_inv_sqrt b F₀ L θ := by
  let A := S_inv_sqrt * F₀ * (weightedIncidence L θ).pinv
  let y := S_inv_sqrt *ᵥ b
  let αStar := tikhonovNormalSol A y
  have hexact := gnLinearized_exact_linear S_inv_sqrt b F₀ L θ 0
  have hα_min : ∀ α : N → ℝ,
      alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ αStar ≤
        alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ α := by
    simpa only [hexact.1, hexact.2.1] using hexact.2.2.2
  have hζ_min := (isMin_alphaSubObj_iff_isMin_zetaSubObj_on_range
    S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) hL hθ).mp hα_min
  refine ⟨hζ_min.2, fun ζ hζ ↦ ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hα_mem : αStar ∈ Set.range (weightedIncidence L θ).mulVec :=
    (mem_range_weightedIncidence_gnUpdate S_inv_sqrt (fun _ ↦ F₀) L hθ 0 y).1
  have h1 := (alphaSubObj_eq_two_mul_zetaSubObj_on_range
    S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) hL hθ hα_mem).2
  have h2 := (alphaSubObj_diagInvSqrt_eq_two_mul_zetaSubObj
    S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) hL hθ hζ).2
  have hobj_eq : ∀ α : N → ℝ,
      tikhonovSubObj A y α = alphaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ α := by
    simpa only [hexact.1, hexact.2.1] using hexact.2.2.1
  have htik_eq : tikhonovSubObj A y (diagInvSqrt θ *ᵥ ζ) = tikhonovSubObj A y αStar := by
    rw [hobj_eq, hobj_eq, h1, h2]
    change 2 * zetaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ ζ =
      2 * zetaSubObj S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L θ
        (linearIasZetaUpdate S_inv_sqrt b F₀ L θ)
    rw [heq]
  have hα_eq : diagInvSqrt θ *ᵥ ζ = αStar :=
    (isUniqueMin_tikhonovSubObj A y).2 (diagInvSqrt θ *ᵥ ζ) |>.mp htik_eq
  calc ζ = diagSqrt θ *ᵥ (diagInvSqrt θ *ᵥ ζ) :=
        (diagSqrt_mulVec_diagInvSqrt_mulVec hθ ζ).symm
    _ = linearIasZetaUpdate S_inv_sqrt b F₀ L θ := by rw [hα_eq]; rfl

/-- One complete alternating IAS coordinate-descent step `(ζ^k, θ^k) ↦ (ζ^{k+1}, θ^{k+1})` for a
linear forward model `F(ξ) = F₀ *ᵥ ξ`:
1. `ζ^{k+1} = linearIasZetaUpdate S_inv_sqrt b F₀ L θ^k`,
2. `θ^{k+1} = iasThetaUpdate r β ϑ ζ^{k+1}`. -/
noncomputable def linearIasStep [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ) (r β : ℝ) (ϑ : N → ℝ)
    (state : (N → ℝ) × (N → ℝ)) : (N → ℝ) × (N → ℝ) :=
  let ζNext := linearIasZetaUpdate S_inv_sqrt b F₀ L state.2
  (ζNext, iasThetaUpdate r β ϑ ζNext)

/-- Definitional formula for `linearIasStep`. -/
theorem linearIasStep_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ) (r β : ℝ) (ϑ : N → ℝ)
    (state : (N → ℝ) × (N → ℝ)) :
    linearIasStep S_inv_sqrt b F₀ L r β ϑ state =
      let ζNext := linearIasZetaUpdate S_inv_sqrt b F₀ L state.2
      (ζNext, iasThetaUpdate r β ϑ ζNext) := rfl

/-- **Monotone Gibbs energy descent for linear-forward IAS.**
Starting from any feasible pair `(ζk, θk) ∈ Set.range L.mulVec × (0, ∞)^N` in the admissible
hyperprior regime, a single `linearIasStep` preserves feasibility (`ζNext ∈ Set.range L.mulVec`
and `∀ j, 0 < θNext j`) and decreases the Gibbs energy monotonically at both half-steps:
`G(ζNext, θNext) ≤ G(ζNext, θk) ≤ G(ζk, θk)`. -/
theorem gibbsEnergy_linearIasStep_le [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) {L : Matrix N n ℝ} {r β : ℝ} {ϑ ζk θk : N → ℝ}
    (hL : Function.Injective L.mulVec)
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β))
    (hϑ : ∀ j, 0 < ϑ j) (hζk : ζk ∈ Set.range L.mulVec) (hθk : ∀ j, 0 < θk j) :
    let next := linearIasStep S_inv_sqrt b F₀ L r β ϑ (ζk, θk)
    next.1 ∈ Set.range L.mulVec ∧
      (∀ j, 0 < next.2 j) ∧
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 next.2 ≤
        gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 θk ∧
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 θk ≤
        gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζk θk := by
  intro next
  have hζNext : next.1 ∈ Set.range L.mulVec :=
    mem_range_linearIasZetaUpdate S_inv_sqrt b F₀ L hθk
  have hθNext : ∀ j, 0 < next.2 j := iasThetaUpdate_pos hrβ hϑ next.1
  have hstep2 : gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 next.2 ≤
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 θk :=
    gibbsEnergy_iasThetaUpdate_le S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L hrβ hϑ hθk
  have hstep1 : gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 θk ≤
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζk θk := by
    rw [gibbsEnergy_eq_zetaSubObj_add, gibbsEnergy_eq_zetaSubObj_add]
    gcongr
    exact (isUniqueMin_linearIasZetaUpdate S_inv_sqrt b F₀ hL hθk).1 ζk hζk
  exact ⟨hζNext, hθNext, hstep2, hstep1⟩

/-- **Strict descent and fixed-point characterization for linear-forward IAS.**
For a feasible state `(ζk, θk)`, one step of `linearIasStep` leaves the Gibbs energy unchanged
if and only if `(ζk, θk)` is a fixed point of `linearIasStep`. -/
theorem gibbsEnergy_linearIasStep_eq_iff [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F₀ : Matrix m n ℝ) {L : Matrix N n ℝ} {r β : ℝ} {ϑ ζk θk : N → ℝ}
    (hL : Function.Injective L.mulVec)
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β))
    (hϑ : ∀ j, 0 < ϑ j) (hζk : ζk ∈ Set.range L.mulVec) (hθk : ∀ j, 0 < θk j) :
    let next := linearIasStep S_inv_sqrt b F₀ L r β ϑ (ζk, θk)
    gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 next.2 =
        gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζk θk ↔
      next.1 = ζk ∧ next.2 = θk := by
  intro next
  obtain ⟨_, _, hstep2, hstep1⟩ :=
    gibbsEnergy_linearIasStep_le S_inv_sqrt b F₀ hL hrβ hϑ hζk hθk
  constructor
  · intro heq
    have h1_eq : gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 θk =
        gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζk θk :=
      le_antisymm hstep1 (heq ▸ hstep2)
    have h2_eq : gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 next.2 =
        gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ next.1 θk :=
      le_antisymm hstep2 (heq.symm ▸ hstep1)
    rw [gibbsEnergy_eq_zetaSubObj_add, gibbsEnergy_eq_zetaSubObj_add, add_left_inj] at h1_eq
    have hζ_eq : next.1 = ζk :=
      ((isUniqueMin_linearIasZetaUpdate S_inv_sqrt b F₀ hL hθk).2 ζk hζk).mp h1_eq.symm |>.symm
    have hθ_eq : next.2 = θk :=
      ((gibbsEnergy_iasThetaUpdate_eq_iff S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L hrβ hϑ hθk).mp
        h2_eq).symm
    exact ⟨hζ_eq, hθ_eq⟩
  · rintro ⟨hζ_eq, hθ_eq⟩
    rw [hζ_eq, hθ_eq]

private lemma deriv_linearGibbs_along_line
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F₀ : Matrix m n ℝ) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ ζ₀ θ₀ ζ₁ θ₁ : N → ℝ} (hϑ : ∀ j, 0 < ϑ j) (hθ₀ : ∀ j, 0 < θ₀ j) :
    let g : ℝ → ℝ := fun t ↦
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ
        (ζ₀ + t • (ζ₁ - ζ₀)) (θ₀ + t • (θ₁ - θ₀))
    let gζ : ℝ → ℝ := fun t ↦
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ (ζ₀ + t • (ζ₁ - ζ₀)) θ₀
    let gθ : ℝ → ℝ := fun t ↦
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζ₀ (θ₀ + t • (θ₁ - θ₀))
    ∃ dζ dθ : ℝ,
      HasDerivAt gζ dζ 0 ∧ HasDerivAt gθ dθ 0 ∧ HasDerivAt g (dζ + dθ) 0 := by
  intro g gζ gθ
  let M : Matrix m N ℝ := S_inv_sqrt * F₀ * L.pinv
  let r₀ : m → ℝ := S_inv_sqrt *ᵥ b - M *ᵥ ζ₀
  let u : m → ℝ := M *ᵥ (ζ₁ - ζ₀)
  have hres : ∀ t : ℝ, ∀ i : m,
      (S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ (ζ₀ + t • (ζ₁ - ζ₀))))) i = r₀ i - t * u i := by
    intro t i
    have h1 : S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ (ζ₀ + t • (ζ₁ - ζ₀)))) =
        S_inv_sqrt *ᵥ b - M *ᵥ (ζ₀ + t • (ζ₁ - ζ₀)) := by
      rw [Matrix.mulVec_sub]
      congr 1
      dsimp [M]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul]
    change (S_inv_sqrt *ᵥ b) i - (M *ᵥ ζ₀ + t • (M *ᵥ (ζ₁ - ζ₀))) i = r₀ i - t * u i
    dsimp [r₀, u]
    ring
  have hdata_deriv : HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * ∑ i : m,
        ((S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ (ζ₀ + t • (ζ₁ - ζ₀))))) i) ^ 2)
      ((1 / 2) * ∑ i : m, 2 * r₀ i * (-u i)) 0 := by
    have hfun : (fun t : ℝ ↦ (1 / 2) * ∑ i : m,
          ((S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ (ζ₀ + t • (ζ₁ - ζ₀))))) i) ^ 2) =
        fun t : ℝ ↦ (1 / 2) * ∑ i : m, (r₀ i - t * u i) ^ 2 := by
      ext t; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hres t i]
    rw [hfun]
    refine HasDerivAt.const_mul (1 / 2) (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have haff : HasDerivAt (fun t : ℝ ↦ r₀ i - t * u i) (-u i) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (r₀ i)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).mul_const (u i))
      simpa using h1
    have hsq := haff.fun_pow 2
    convert hsq using 1
    ring
  let dData : ℝ := (1 / 2) * ∑ i : m, 2 * r₀ i * (-u i)
  let dPriorζ : ℝ := (1 / 2) * ∑ j : N, 2 * ζ₀ j * (ζ₁ j - ζ₀ j) / θ₀ j
  let dPriorθ : ℝ := (1 / 2) * ∑ j : N, -((ζ₀ j) ^ 2 * (θ₁ j - θ₀ j) / (θ₀ j) ^ 2)
  let dPenθ : ℝ := ∑ j : N,
    ((r / ϑ j) * (θ₀ j / ϑ j) ^ (r - 1) - focalityParam r β / θ₀ j) * (θ₁ j - θ₀ j)
  have hpriorζ_deriv : HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * ∑ j : N, ((ζ₀ + t • (ζ₁ - ζ₀)) j) ^ 2 / θ₀ j) dPriorζ 0 := by
    refine HasDerivAt.const_mul (1 / 2) (HasDerivAt.fun_sum fun j _ ↦ ?_)
    have haff : HasDerivAt (fun t : ℝ ↦ ζ₀ j + t * (ζ₁ j - ζ₀ j)) (ζ₁ j - ζ₀ j) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (ζ₀ j)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (ζ₁ j - ζ₀ j))
    have hsq := (haff.fun_pow 2).div_const (θ₀ j)
    convert hsq using 1
    ring
  have hpriorθ_deriv : HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * ∑ j : N, (ζ₀ j) ^ 2 / (θ₀ + t • (θ₁ - θ₀)) j) dPriorθ 0 := by
    refine HasDerivAt.const_mul (1 / 2) (HasDerivAt.fun_sum fun j _ ↦ ?_)
    have haff : HasDerivAt (fun t : ℝ ↦ θ₀ j + t * (θ₁ j - θ₀ j)) (θ₁ j - θ₀ j) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (θ₀ j)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (θ₁ j - θ₀ j))
    have hdiv := (hasDerivAt_const (0 : ℝ) ((ζ₀ j) ^ 2)).fun_div haff
      (by simpa using (hθ₀ j).ne')
    convert hdiv using 1
    ring
  have hprior_joint_deriv : HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * ∑ j : N,
        ((ζ₀ + t • (ζ₁ - ζ₀)) j) ^ 2 / (θ₀ + t • (θ₁ - θ₀)) j) (dPriorζ + dPriorθ) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j : N, ((ζ₀ + t • (ζ₁ - ζ₀)) j) ^ 2 / (θ₀ + t • (θ₁ - θ₀)) j)
        (∑ j : N, (2 * ζ₀ j * (ζ₁ j - ζ₀ j) / θ₀ j +
          -((ζ₀ j) ^ 2 * (θ₁ j - θ₀ j) / (θ₀ j) ^ 2))) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hnum_aff : HasDerivAt (fun t : ℝ ↦ ζ₀ j + t * (ζ₁ j - ζ₀ j)) (ζ₁ j - ζ₀ j) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (ζ₀ j)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (ζ₁ j - ζ₀ j))
      have hden_aff : HasDerivAt (fun t : ℝ ↦ θ₀ j + t * (θ₁ j - θ₀ j)) (θ₁ j - θ₀ j) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (θ₀ j)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (θ₁ j - θ₀ j))
      have hdiv := (hnum_aff.fun_pow 2).fun_div hden_aff (by simpa using (hθ₀ j).ne')
      convert hdiv using 1
      have hθj : θ₀ j ≠ 0 := (hθ₀ j).ne'
      simp only [zero_mul, add_zero]
      field_simp [hθj]
      ring
    have hmul := hsum.const_mul (1 / 2)
    convert hmul using 1
    dsimp [dPriorζ, dPriorθ]
    rw [Finset.sum_add_distrib, mul_add]
  have hpen_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ j : N,
        (((θ₀ + t • (θ₁ - θ₀)) j / ϑ j) ^ r -
          focalityParam r β * Real.log ((θ₀ + t • (θ₁ - θ₀)) j / ϑ j))) dPenθ 0 := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hdiv_pos : 0 < θ₀ j / ϑ j := div_pos (hθ₀ j) (hϑ j)
    have haff : HasDerivAt (fun t : ℝ ↦ (θ₀ j + t * (θ₁ j - θ₀ j)) / ϑ j)
        ((θ₁ j - θ₀ j) / ϑ j) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (θ₀ j)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (θ₁ j - θ₀ j))).div_const (ϑ j)
      simpa using h1
    have hrpow := haff.rpow_const (p := r) (Or.inl (by simpa using hdiv_pos.ne'))
    have hlog := (haff.log (by simpa using hdiv_pos.ne')).const_mul (focalityParam r β)
    convert hrpow.fun_sub hlog using 1
    have hϑj : ϑ j ≠ 0 := (hϑ j).ne'
    have hθj : θ₀ j ≠ 0 := (hθ₀ j).ne'
    simp only [zero_mul, add_zero]
    field_simp [hϑj, hθj]
  have hgζ_eq : gζ = fun t : ℝ ↦
      ((1 / 2) * ∑ i : m, ((S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ (ζ₀ + t • (ζ₁ - ζ₀))))) i) ^ 2 +
        (1 / 2) * ∑ j : N, ((ζ₀ + t • (ζ₁ - ζ₀)) j) ^ 2 / θ₀ j) +
      ∑ j : N, ((θ₀ j / ϑ j) ^ r - focalityParam r β * Real.log (θ₀ j / ϑ j)) := by
    ext t; exact gibbsEnergy_eq_zetaSubObj_add S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ _ θ₀
  have hgθ_eq : gθ = fun t : ℝ ↦
      ((1 / 2) * ∑ i : m, ((S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ ζ₀))) i) ^ 2 +
        (1 / 2) * ∑ j : N, (ζ₀ j) ^ 2 / (θ₀ + t • (θ₁ - θ₀)) j) +
      ∑ j : N, (((θ₀ + t • (θ₁ - θ₀)) j / ϑ j) ^ r -
        focalityParam r β * Real.log ((θ₀ + t • (θ₁ - θ₀)) j / ϑ j)) := by
    ext t; exact gibbsEnergy_eq_zetaSubObj_add S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζ₀ _
  have hg_eq : g = fun t : ℝ ↦
      ((1 / 2) * ∑ i : m, ((S_inv_sqrt *ᵥ (b - F₀ *ᵥ (L.pinv *ᵥ (ζ₀ + t • (ζ₁ - ζ₀))))) i) ^ 2 +
        (1 / 2) * ∑ j : N, ((ζ₀ + t • (ζ₁ - ζ₀)) j) ^ 2 / (θ₀ + t • (θ₁ - θ₀)) j) +
      ∑ j : N, (((θ₀ + t • (θ₁ - θ₀)) j / ϑ j) ^ r -
        focalityParam r β * Real.log ((θ₀ + t • (θ₁ - θ₀)) j / ϑ j)) := by
    ext t; exact gibbsEnergy_eq_zetaSubObj_add S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ _ _
  refine ⟨dData + dPriorζ, dPriorθ + dPenθ, ?_, ?_, ?_⟩
  · rw [hgζ_eq]
    simpa only [add_zero] using (hdata_deriv.fun_add hpriorζ_deriv).fun_add (hasDerivAt_const 0 _)
  · rw [hgθ_eq]
    simpa only [zero_add] using ((hasDerivAt_const 0 _).fun_add hpriorθ_deriv).fun_add hpen_deriv
  · rw [hg_eq]
    convert (hdata_deriv.fun_add hprior_joint_deriv).fun_add hpen_deriv using 1
    ring

/-- **Global MAP optimality of fixed points for convex linear-forward IAS (`1 ≤ r`, `η > 0`).**
If `(ζStar, θStar) ∈ Set.range L.mulVec × (0, ∞)^N` is a fixed point of `linearIasStep` with
full-column-rank `L`, `1 ≤ r`, `0 < focalityParam r β`, and `∀ j, 0 < ϑ j`, then `(ζStar, θStar)`
is the unique global MAP estimator (`IsGibbsMAPEstimate`) of `gibbsEnergy`. -/
theorem isGibbsMAPEstimate_of_linearIasStep_fixed [DecidableEq N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F₀ : Matrix m n ℝ) {L : Matrix N n ℝ}
    {r β : ℝ} {ϑ ζStar θStar : N → ℝ}
    (hL : Function.Injective L.mulVec) (hr : 1 ≤ r) (hη : 0 < focalityParam r β)
    (hϑ : ∀ j, 0 < ϑ j) (hζStar : ζStar ∈ Set.range L.mulVec) (hθStar : ∀ j, 0 < θStar j)
    (hfix : linearIasStep S_inv_sqrt b F₀ L r β ϑ (ζStar, θStar) = (ζStar, θStar)) :
    IsGibbsMAPEstimate S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζStar θStar := by
  have hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β) :=
    Or.inl ⟨lt_of_lt_of_le zero_lt_one hr, hη⟩
  have hfix_ζ : linearIasZetaUpdate S_inv_sqrt b F₀ L θStar = ζStar := congrArg Prod.fst hfix
  have hfix_θ : iasThetaUpdate r β ϑ ζStar = θStar := by
    have h2 : iasThetaUpdate r β ϑ (linearIasZetaUpdate S_inv_sqrt b F₀ L θStar) = θStar :=
      congrArg Prod.snd hfix
    rwa [hfix_ζ] at h2
  refine ⟨hζStar, hθStar, fun ζ hζ θ hθ ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦
    gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ
      (ζStar + t • (ζ - ζStar)) (θStar + t • (θ - θStar))
  let gζ : ℝ → ℝ := fun t ↦
    gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ (ζStar + t • (ζ - ζStar)) θStar
  let gθ : ℝ → ℝ := fun t ↦
    gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζStar (θStar + t • (θ - θStar))
  obtain ⟨dζ, dθ, hdζ, hdθ, hdg⟩ :=
    deriv_linearGibbs_along_line S_inv_sqrt b F₀ L (r := r) (β := β) (ϑ := ϑ)
      (ζ₀ := ζStar) (θ₀ := θStar) (ζ₁ := ζ) (θ₁ := θ) hϑ hθStar
  have hmin_gζ : IsLocalMin gζ 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp [gζ]
    rw [zero_smul, add_zero, gibbsEnergy_eq_zetaSubObj_add, gibbsEnergy_eq_zetaSubObj_add]
    gcongr
    have hmem_t : ζStar + t • (ζ - ζStar) ∈ Set.range L.mulVec := by
      rcases hζStar with ⟨ξ₀, rfl⟩
      rcases hζ with ⟨ξ₁, rfl⟩
      refine ⟨ξ₀ + t • (ξ₁ - ξ₀), ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    have hmin_ζ := (isUniqueMin_linearIasZetaUpdate S_inv_sqrt b F₀ hL hθStar).1 _ hmem_t
    rwa [hfix_ζ] at hmin_ζ
  have hmin_gθ : IsLocalMin gθ 0 := by
    have hpos_nhds : ∀ᶠ t : ℝ in nhds 0, ∀ j : N, 0 < (θStar + t • (θ - θStar)) j := by
      have hcoord : ∀ j : N, ∀ᶠ t : ℝ in nhds 0, 0 < θStar j + t * (θ j - θStar j) := fun j ↦ by
        have hcont : ContinuousAt (fun t : ℝ ↦ θStar j + t * (θ j - θStar j)) 0 := by fun_prop
        exact hcont.eventually (Ioi_mem_nhds (by simpa using hθStar j))
      rw [Filter.eventually_all]
      exact hcoord
    filter_upwards [hpos_nhds] with t ht
    dsimp [gθ]
    rw [zero_smul, add_zero]
    have hmin_θ := gibbsEnergy_iasThetaUpdate_le S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L
      (ζ := ζStar) hrβ hϑ ht
    rwa [hfix_θ] at hmin_θ
  have hdζ0 : dζ = 0 := hmin_gζ.hasDerivAt_eq_zero hdζ
  have hdθ0 : dθ = 0 := hmin_gθ.hasDerivAt_eq_zero hdθ
  have hdg0 : HasDerivAt g 0 0 := by simpa only [hdζ0, hdθ0, add_zero] using hdg
  have hsc := strictConvexOn_gibbsEnergy_linear_range S_inv_sqrt b F₀ L hr
    (by simpa only [focalityParam_def] using hη) hϑ
  have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ g 1 - g 0 := by
    intro t ht
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hcomb : (1 - t) + t = 1 := by ring
    have hconv := hsc.convexOn.2
      (show (ζStar, θStar) ∈ Set.range L.mulVec ×ˢ {q : N → ℝ | ∀ j, 0 < q j} from
        ⟨hζStar, hθStar⟩)
      (show (ζ, θ) ∈ Set.range L.mulVec ×ˢ {q : N → ℝ | ∀ j, 0 < q j} from ⟨hζ, hθ⟩)
      h1mt ht.1.le hcomb
    have hpt1 : (1 - t) • ζStar + t • ζ = ζStar + t • (ζ - ζStar) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hpt2 : (1 - t) • θStar + t • θ = θStar + t • (θ - θStar) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hgt_le : g t ≤ (1 - t) * g 0 + t * g 1 := by
      dsimp only [g, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv ⊢
      rw [zero_smul, add_zero, zero_smul, add_zero, one_smul, one_smul,
        add_sub_cancel, add_sub_cancel]
      simpa only [hpt1, hpt2] using hconv
    rw [div_le_iff₀ ht.1]
    linarith
  have htend : Filter.Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hdg0
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t (ht : 0 < t) ↦ ht.ne'
    have hmono := hslope.mono_left (nhdsWithin_mono 0 hsub)
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, sub_zero]
  have hge0 : 0 ≤ g 1 - g 0 := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hslope_le t ht
  have hg0 : g 0 = gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζStar θStar := by
    simp [g]
  have hg1 : g 1 = gibbsEnergy S_inv_sqrt b (fun ξ ↦ F₀ *ᵥ ξ) L r β ϑ ζ θ := by
    simp [g]
  linarith

/-! ### 5. Nonlinear Gauss–Newton inner loop, stopping criterion, and two-phase Hybrid IAS -/

/-- One Gauss–Newton linearization update step in `α`-space for a nonlinear forward map `F` with
Jacobian map `DF` at fixed variance vector `θ`. -/
noncomputable def gnLinearizedStep [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ αk : N → ℝ) : N → ℝ :=
  tikhonovNormalSol
    (gnLinearizedMatrix S_inv_sqrt DF L θ αk)
    (gnLinearizedRhs S_inv_sqrt b F DF L θ αk)

/-- Definitional formula for `gnLinearizedStep`. -/
theorem gnLinearizedStep_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ αk : N → ℝ) :
    gnLinearizedStep S_inv_sqrt b F DF L θ αk =
      tikhonovNormalSol
        (gnLinearizedMatrix S_inv_sqrt DF L θ αk)
        (gnLinearizedRhs S_inv_sqrt b F DF L θ αk) := rfl

/-- Inner Gauss–Newton loop of Step 3a / 4a performing `nLin` alternating linearizations and
Tikhonov updates starting from `α₀ = D_θ^{-1/2} ζ₀` and returning the updated increment vector
`ζ = D_θ^{1/2} α_{nLin}`. -/
noncomputable def gnInnerIter [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ : N → ℝ) (nLin : ℕ) (ζ₀ : N → ℝ) : N → ℝ :=
  diagSqrt θ *ᵥ
    (gnLinearizedStep S_inv_sqrt b F DF L θ)^[nLin] (diagInvSqrt θ *ᵥ ζ₀)

/-- Definitional formula for `gnInnerIter`. -/
theorem gnInnerIter_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (θ : N → ℝ) (nLin : ℕ) (ζ₀ : N → ℝ) :
    gnInnerIter S_inv_sqrt b F DF L θ nLin ζ₀ =
      diagSqrt θ *ᵥ
        (gnLinearizedStep S_inv_sqrt b F DF L θ)^[nLin] (diagInvSqrt θ *ᵥ ζ₀) := rfl

/-- Zero inner linearizations leaves `ζ₀` unchanged whenever `∀ j, 0 < θ j`. -/
theorem gnInnerIter_zero [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    {θ : N → ℝ} (hθ : ∀ j, 0 < θ j) (ζ₀ : N → ℝ) :
    gnInnerIter S_inv_sqrt b F DF L θ 0 ζ₀ = ζ₀ := by
  rw [gnInnerIter_def, Function.iterate_zero_apply, diagSqrt_mulVec_diagInvSqrt_mulVec hθ]

/-- Every positive number `nLin ≥ 1` of Gauss–Newton inner linearizations produces an increment
vector automatically in `Set.range L.mulVec` whenever `∀ j, 0 < θ j`. -/
theorem mem_range_gnInnerIter_of_pos [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    {θ : N → ℝ} (hθ : ∀ j, 0 < θ j) {nLin : ℕ} (hn : 0 < nLin) (ζ₀ : N → ℝ) :
    gnInnerIter S_inv_sqrt b F DF L θ nLin ζ₀ ∈ Set.range L.mulVec := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [gnInnerIter_def, Function.iterate_succ_apply']
  exact (mem_range_weightedIncidence_gnUpdate S_inv_sqrt DF L hθ _ _).2

/-- Preservation of `Set.range L.mulVec` under `gnInnerIter` for any `nLin : ℕ` (including
`nLin = 0`) whenever `ζ₀ ∈ Set.range L.mulVec` and `∀ j, 0 < θ j`. -/
theorem mem_range_gnInnerIter [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    {θ ζ₀ : N → ℝ} (hθ : ∀ j, 0 < θ j) (hζ₀ : ζ₀ ∈ Set.range L.mulVec) (nLin : ℕ) :
    gnInnerIter S_inv_sqrt b F DF L θ nLin ζ₀ ∈ Set.range L.mulVec := by
  rcases Nat.eq_zero_or_pos nLin with rfl | hn
  · rwa [gnInnerIter_zero S_inv_sqrt b F DF L hθ]
  · exact mem_range_gnInnerIter_of_pos S_inv_sqrt b F DF L hθ hn ζ₀

/-- Relative Euclidean change `δθ^k = ‖θ^{k+1} - θ^k‖₂ / ‖θ^k‖₂` of the prior variance vector
used in the IAS stopping criterion. -/
noncomputable def relThetaChange (θ_prev θ_next : N → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (θ_next - θ_prev)‖ / ‖WithLp.toLp 2 θ_prev‖

/-- Definitional formula for `relThetaChange`. -/
theorem relThetaChange_def (θ_prev θ_next : N → ℝ) :
    relThetaChange θ_prev θ_next =
      ‖WithLp.toLp 2 (θ_next - θ_prev)‖ / ‖WithLp.toLp 2 θ_prev‖ := rfl

@[simp, grind =]
theorem relThetaChange_self (θ : N → ℝ) : relThetaChange θ θ = 0 := by
  simp [relThetaChange_def]

/-- `relThetaChange` is always nonnegative. -/
theorem relThetaChange_nonneg (θ_prev θ_next : N → ℝ) : 0 ≤ relThetaChange θ_prev θ_next :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- IAS phase stopping criterion: stop after iteration `k` if either `relThetaChange θ_prev θ_next <
tol` or `kMax ≤ k`. -/
def shouldStopIAS (tol : ℝ) (kMax k : ℕ) (θ_prev θ_next : N → ℝ) : Prop :=
  relThetaChange θ_prev θ_next < tol ∨ kMax ≤ k

/-- Definitional unfolding of `shouldStopIAS`. -/
theorem shouldStopIAS_def (tol : ℝ) (kMax k : ℕ) (θ_prev θ_next : N → ℝ) :
    shouldStopIAS tol kMax k θ_prev θ_next ↔
      relThetaChange θ_prev θ_next < tol ∨ kMax ≤ k := Iff.rfl

@[simp, grind =]
theorem shouldStopIAS_iff {tol : ℝ} {kMax k : ℕ} {θ_prev θ_next : N → ℝ} :
    shouldStopIAS tol kMax k θ_prev θ_next ↔
      relThetaChange θ_prev θ_next < tol ∨ kMax ≤ k := Iff.rfl

/-- One nonlinear IAS outer iteration combining `nLin` Gauss–Newton inner updates (Step 3a / 4a)
with the exact coordinatewise variance update (Step 3b / 4b). -/
noncomputable def nonlinearIasStep [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (r β : ℝ) (ϑ : N → ℝ) (state : (N → ℝ) × (N → ℝ)) : (N → ℝ) × (N → ℝ) :=
  let ζNext := gnInnerIter S_inv_sqrt b F DF L state.2 nLin state.1
  (ζNext, iasThetaUpdate r β ϑ ζNext)

/-- Definitional formula for `nonlinearIasStep`. -/
theorem nonlinearIasStep_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (r β : ℝ) (ϑ : N → ℝ) (state : (N → ℝ) × (N → ℝ)) :
    nonlinearIasStep S_inv_sqrt b F DF L nLin r β ϑ state =
      let ζNext := gnInnerIter S_inv_sqrt b F DF L state.2 nLin state.1
      (ζNext, iasThetaUpdate r β ϑ ζNext) := rfl

/-- Bounded single-phase IAS loop executing up to `rem` outer iterations of `nonlinearIasStep`
and terminating early as soon as `relThetaChange θ_prev θ_next < tol`. -/
noncomputable def iasPhaseLoop [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol : ℝ) (r β : ℝ) (ϑ : N → ℝ) :
    ℕ → (N → ℝ) × (N → ℝ) → (N → ℝ) × (N → ℝ)
  | 0, state => state
  | rem + 1, state =>
    let next := nonlinearIasStep S_inv_sqrt b F DF L nLin r β ϑ state
    by
      classical
      exact if relThetaChange state.2 next.2 < tol then next
      else iasPhaseLoop S_inv_sqrt b F DF L nLin tol r β ϑ rem next

@[simp, grind =]
theorem iasPhaseLoop_zero [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol r β : ℝ) (ϑ : N → ℝ) (state : (N → ℝ) × (N → ℝ)) :
    iasPhaseLoop S_inv_sqrt b F DF L nLin tol r β ϑ 0 state = state := rfl

/-- Feasibility preservation for `iasPhaseLoop`: starting from any `ζ₀ ∈ Set.range L.mulVec` and
strictly positive `θ₀`, every single-phase IAS execution preserves `ζ ∈ Set.range L.mulVec` and
strict positivity of all variance components `θ j > 0`. -/
theorem iasPhaseLoop_invariants [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol : ℝ) {r β : ℝ} {ϑ : N → ℝ}
    (hrβ : (0 < r ∧ 0 < focalityParam r β) ∨ (r < 0 ∧ 0 < β))
    (hϑ : ∀ j, 0 < ϑ j) (kMax : ℕ) :
    ∀ state : (N → ℝ) × (N → ℝ),
      state.1 ∈ Set.range L.mulVec → (∀ j, 0 < state.2 j) →
      let out := iasPhaseLoop S_inv_sqrt b F DF L nLin tol r β ϑ kMax state
      out.1 ∈ Set.range L.mulVec ∧ ∀ j, 0 < out.2 j := by
  induction kMax with
  | zero =>
    intro state hζ hθ
    exact ⟨hζ, hθ⟩
  | succ rem ih =>
    intro state hζ hθ
    dsimp only [iasPhaseLoop]
    set next := nonlinearIasStep S_inv_sqrt b F DF L nLin r β ϑ state
    have hnext_ζ : next.1 ∈ Set.range L.mulVec :=
      mem_range_gnInnerIter S_inv_sqrt b F DF L hθ hζ nLin
    have hnext_θ : ∀ j, 0 < next.2 j := iasThetaUpdate_pos hrβ hϑ next.1
    classical
    split_ifs
    · exact ⟨hnext_ζ, hnext_θ⟩
    · exact ih next hnext_ζ hnext_θ

/-- Two-phase **Hybrid IAS** algorithm: runs Phase I with gamma hyperprior `(1, β₁, ϑ₁)` for up
to `kMax₁` iterations (stopping early when `relThetaChange < tol`), and warm-starts Phase II with
hyperprior `(r₂, β₂, ϑ₂)` for up to `kMax₂` iterations. -/
noncomputable def hybridIAS [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol : ℝ)
    (β₁ : ℝ) (ϑ₁ : N → ℝ) (kMax₁ : ℕ)
    (r₂ β₂ : ℝ) (ϑ₂ : N → ℝ) (kMax₂ : ℕ)
    (init : (N → ℝ) × (N → ℝ)) : (N → ℝ) × (N → ℝ) :=
  let phase1 := iasPhaseLoop S_inv_sqrt b F DF L nLin tol 1 β₁ ϑ₁ kMax₁ init
  iasPhaseLoop S_inv_sqrt b F DF L nLin tol r₂ β₂ ϑ₂ kMax₂ phase1

/-- Definitional formula for `hybridIAS`. -/
theorem hybridIAS_def [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol β₁ : ℝ) (ϑ₁ : N → ℝ) (kMax₁ : ℕ)
    (r₂ β₂ : ℝ) (ϑ₂ : N → ℝ) (kMax₂ : ℕ) (init : (N → ℝ) × (N → ℝ)) :
    hybridIAS S_inv_sqrt b F DF L nLin tol β₁ ϑ₁ kMax₁ r₂ β₂ ϑ₂ kMax₂ init =
      let phase1 := iasPhaseLoop S_inv_sqrt b F DF L nLin tol 1 β₁ ϑ₁ kMax₁ init
      iasPhaseLoop S_inv_sqrt b F DF L nLin tol r₂ β₂ ϑ₂ kMax₂ phase1 := rfl

/-- **Global feasibility invariants of the two-phase Hybrid IAS algorithm.**
Whenever the Phase I gamma parameters satisfy `3 / 2 < β₁`, `∀ j, 0 < ϑ₁ j`, the Phase II
parameters lie in the admissible generalized-gamma regime with `∀ j, 0 < ϑ₂ j`, and the initial
state satisfies `init.1 ∈ Set.range L.mulVec` and `∀ j, 0 < init.2 j`, the Hybrid IAS output
satisfies both `out.1 ∈ Set.range L.mulVec` and `∀ j, 0 < out.2 j`. -/
theorem hybridIAS_invariants [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol : ℝ)
    {β₁ : ℝ} {ϑ₁ : N → ℝ} (hβ₁ : 3 / 2 < β₁) (hϑ₁ : ∀ j, 0 < ϑ₁ j) (kMax₁ : ℕ)
    {r₂ β₂ : ℝ} {ϑ₂ : N → ℝ}
    (hrβ₂ : (0 < r₂ ∧ 0 < focalityParam r₂ β₂) ∨ (r₂ < 0 ∧ 0 < β₂))
    (hϑ₂ : ∀ j, 0 < ϑ₂ j) (kMax₂ : ℕ)
    {init : (N → ℝ) × (N → ℝ)}
    (hζ₀ : init.1 ∈ Set.range L.mulVec) (hθ₀ : ∀ j, 0 < init.2 j) :
    let out := hybridIAS S_inv_sqrt b F DF L nLin tol β₁ ϑ₁ kMax₁ r₂ β₂ ϑ₂ kMax₂ init
    out.1 ∈ Set.range L.mulVec ∧ ∀ j, 0 < out.2 j := by
  have hrβ₁ : (0 < (1 : ℝ) ∧ 0 < focalityParam 1 β₁) ∨ ((1 : ℝ) < 0 ∧ 0 < β₁) :=
    Or.inl ⟨zero_lt_one, by rw [focalityParam_one]; linarith⟩
  have h1 := iasPhaseLoop_invariants S_inv_sqrt b F DF L nLin tol hrβ₁ hϑ₁ kMax₁ init hζ₀ hθ₀
  exact iasPhaseLoop_invariants S_inv_sqrt b F DF L nLin tol hrβ₂ hϑ₂ kMax₂ _ h1.1 h1.2

/-- Specialization of `hybridIAS_invariants` to the consistent `(r₁ = 1, r₂ = 1 / 2)` hybrid IAS
parameter switch determined by `hybridPhase2BetaHalf` and `hybridPhase2ScaleHalf`. -/
theorem hybridIAS_half_invariants [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol : ℝ) {β₁ : ℝ} {ϑ₁ : N → ℝ}
    (hβ₁ : 3 / 2 < β₁) (hϑ₁ : ∀ j, 0 < ϑ₁ j) (kMax₁ kMax₂ : ℕ)
    {init : (N → ℝ) × (N → ℝ)}
    (hζ₀ : init.1 ∈ Set.range L.mulVec) (hθ₀ : ∀ j, 0 < init.2 j) :
    let β₂ := hybridPhase2BetaHalf β₁
    let ϑ₂ : N → ℝ := fun j ↦ hybridPhase2ScaleHalf β₁ (ϑ₁ j)
    let out := hybridIAS S_inv_sqrt b F DF L nLin tol β₁ ϑ₁ kMax₁ (1 / 2) β₂ ϑ₂ kMax₂ init
    (∀ j, SatisfiesHybridConsistency 1 β₁ (ϑ₁ j) (1 / 2) β₂ (ϑ₂ j)) ∧
      out.1 ∈ Set.range L.mulVec ∧ ∀ j, 0 < out.2 j := by
  intro β₂ ϑ₂ out
  have hβ₂ : 3 < β₂ := hybridPhase2BetaHalf_gt_three hβ₁
  have hϑ₂ : ∀ j, 0 < ϑ₂ j := fun j ↦ hybridPhase2ScaleHalf_pos hβ₁ (hϑ₁ j)
  have hrβ₂ : (0 < (1 / 2 : ℝ) ∧ 0 < focalityParam (1 / 2) β₂) ∨ ((1 / 2 : ℝ) < 0 ∧ 0 < β₂) :=
    Or.inl ⟨by norm_num, by rw [focalityParam_half]; linarith⟩
  have hinv := hybridIAS_invariants S_inv_sqrt b F DF L nLin tol hβ₁ hϑ₁ kMax₁ hrβ₂ hϑ₂ kMax₂
    hζ₀ hθ₀
  exact ⟨fun j ↦ satisfiesHybridConsistency_hybridPhase2Half hβ₁ (hϑ₁ j), hinv.1, hinv.2⟩

/-- Specialization of `hybridIAS_invariants` to the consistent `(r₁ = 1, r₂ = -1)` gamma-to-inverse-
gamma hybrid IAS parameter switch determined by `hybridPhase2BetaInvGamma` and
`hybridPhase2ScaleInvGamma`. -/
theorem hybridIAS_invGamma_invariants [DecidableEq N] (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (DF : (n → ℝ) → Matrix m n ℝ) (L : Matrix N n ℝ)
    (nLin : ℕ) (tol : ℝ) {β₁ : ℝ} {ϑ₁ : N → ℝ}
    (hβ₁ : 3 / 2 < β₁) (hϑ₁ : ∀ j, 0 < ϑ₁ j) (kMax₁ kMax₂ : ℕ)
    {init : (N → ℝ) × (N → ℝ)}
    (hζ₀ : init.1 ∈ Set.range L.mulVec) (hθ₀ : ∀ j, 0 < init.2 j) :
    let β₂ := hybridPhase2BetaInvGamma β₁
    let ϑ₂ : N → ℝ := fun j ↦ hybridPhase2ScaleInvGamma β₁ (ϑ₁ j)
    let out := hybridIAS S_inv_sqrt b F DF L nLin tol β₁ ϑ₁ kMax₁ (-1) β₂ ϑ₂ kMax₂ init
    (∀ j, SatisfiesHybridConsistency 1 β₁ (ϑ₁ j) (-1) β₂ (ϑ₂ j)) ∧
      out.1 ∈ Set.range L.mulVec ∧ ∀ j, 0 < out.2 j := by
  intro β₂ ϑ₂ out
  have hβ₂ : 1 < β₂ := hybridPhase2BetaInvGamma_gt_one hβ₁
  have hϑ₂ : ∀ j, 0 < ϑ₂ j := fun j ↦ hybridPhase2ScaleInvGamma_pos hβ₁ (hϑ₁ j)
  have hrβ₂ : (0 < (-1 : ℝ) ∧ 0 < focalityParam (-1) β₂) ∨ ((-1 : ℝ) < 0 ∧ 0 < β₂) :=
    Or.inr ⟨by norm_num, lt_trans zero_lt_one hβ₂⟩
  have hinv := hybridIAS_invariants S_inv_sqrt b F DF L nLin tol hβ₁ hϑ₁ kMax₁ hrβ₂ hϑ₂ kMax₂
    hζ₀ hθ₀
  exact ⟨fun j ↦ satisfiesHybridConsistency_hybridPhase2InvGamma hβ₁ (hϑ₁ j), hinv.1, hinv.2⟩

end IASAlgorithm

/-! ### 6. Joint intended-domain non-vacuity witness across the full EIT Hybrid IAS pipeline -/

section JointPipelineWitness

/-- **Joint intended-domain non-vacuity witness for the complete EIT Hybrid IAS pipeline.**
Instantiates simultaneously:
1. the continuous and Galerkin discrete Complete Electrode Model on `TauCeti.unitDisc` with two
   disjoint circular-arc electrodes of positive finite arc-length measure and nonzero current
   `I = (1, -1)` (`exists_cem_unitDisc_witness`),
2. the planar 5-vertex `P_1` diamond triangulation and full-column-rank interior-edge incidence
   matrix `diamondIncidence` (`injective_mulVec_diamondIncidence`, `pinv_diamondIncidence`),
3. scaled white-noise covariance `Σ = ω^2 I` with `ω = 4 / 1000` (`covInvSqrt_whiteNoise`) and the
   hierarchical Gibbs energy (`gibbsEnergy`, `posteriorKernel_eq_jointPriorNormConst_mul_exp`),
4. consistent Phase I/II KTC23 hyperparameters (`η₁ = 3 × 10⁻⁴`, `ϑ₁ = 0.03`, `r₂ = 1 / 2`,
   `SatisfiesHybridConsistency`), and
5. two-phase `hybridIAS` execution (`nLin = 2`, `kMax₁ = 5`, `kMax₂ = 5`) from `(0, ϑ₁)` producing
   an admissible output `(ζOut, θOut)` in `Set.range diamondIncidence.mulVec × (0, ∞)^4` with
   exact nodal recovery `diamondIncidence *ᵥ (diamondIncidence.pinv *ᵥ ζOut) = ζOut`. -/
theorem exists_hybridIAS_eit_pipeline_witness
    (F : ({v : Fin 5 // isDiamondInterior v} → ℝ) → (Fin 2 → ℝ))
    (DF : ({v : Fin 5 // isDiamondInterior v} → ℝ) →
      Matrix (Fin 2) {v : Fin 5 // isDiamondInterior v} ℝ)
    (b : Fin 2 → ℝ) (tol : ℝ) :
    let σ₀ : ℝ := 79 / 100
    let z₀ : ℝ := 1 / 1000000
    let ω : ℝ := 4 / 1000
    let β₁ : ℝ := 3 / 2 + 3 / 10000
    let ϑ₁ : Fin 4 → ℝ := fun _ ↦ 3 / 100
    let β₂ : ℝ := hybridPhase2BetaHalf β₁
    let ϑ₂ : Fin 4 → ℝ := fun _ ↦ hybridPhase2ScaleHalf β₁ (3 / 100)
    let out := hybridIAS (ω⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) b F DF
      diamondIncidence 2 tol β₁ ϑ₁ 5 (1 / 2) β₂ ϑ₂ 5 (0, ϑ₁)
    (∃! p : CEMState TauCeti.unitDisc 2, ∀ q : CEMState TauCeti.unitDisc 2,
      cemBilinForm (TauCeti.isLipschitzDomainWith_unitDisc (L := 1) one_pos)
        TauCeti.isBounded_unitDisc (MeasureTheory.memLp_top_const σ₀) (fun _ ↦ z₀)
        unitDiscElectrodes p q = cemCurrentFunctional unitDiscCurrent q) ∧
      Function.Injective diamondIncidence.mulVec ∧
      (∀ j : Fin 4, SatisfiesHybridConsistency 1 β₁ (ϑ₁ j) (1 / 2) β₂ (ϑ₂ j)) ∧
      out.1 ∈ Set.range diamondIncidence.mulVec ∧
      diamondIncidence *ᵥ (diamondIncidence.pinv *ᵥ out.1) = out.1 ∧
      (∀ j : Fin 4, 0 < out.2 j) ∧
      0 < posteriorKernel (ω⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) b F
        diamondIncidence 1 β₁ ϑ₁ out.1 out.2 := by
  intro σ₀ z₀ ω β₁ ϑ₁ β₂ ϑ₂ out
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; norm_num
  have hz₀ : 0 < z₀ := by dsimp [z₀]; norm_num
  have hβ₁ : 3 / 2 < β₁ := by dsimp [β₁]; norm_num
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; norm_num
  have hϑ₁ : ∀ j : Fin 4, 0 < ϑ₁ j := fun _ ↦ by dsimp [ϑ₁]; norm_num
  have hζ₀ : (0 : Fin 4 → ℝ) ∈ Set.range diamondIncidence.mulVec :=
    ⟨0, Matrix.mulVec_zero diamondIncidence⟩
  have hcem := (exists_cem_unitDisc_witness hσ₀ hz₀).2.2.1
  have hhyb := hybridIAS_half_invariants
    (ω⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) b F DF diamondIncidence
    2 tol hβ₁ hϑ₁ 5 5 (init := (0, ϑ₁)) hζ₀ hϑ₁
  have hrec : diamondIncidence *ᵥ (diamondIncidence.pinv *ᵥ out.1) = out.1 :=
    (mem_range_mulVec_iff_mul_pinv diamondIncidence out.1).mp hhyb.2.1
  have hpost : 0 < posteriorKernel (ω⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) b F
      diamondIncidence 1 β₁ ϑ₁ out.1 out.2 := by
    rw [posteriorKernel_eq_jointPriorNormConst_mul_exp _ _ _ _ hβ₁_pos one_ne_zero hϑ₁ hhyb.2.2]
    exact mul_pos (jointPriorNormConst_pos hβ₁_pos one_ne_zero hϑ₁) (Real.exp_pos _)
  exact ⟨hcem, injective_mulVec_diamondIncidence, hhyb.1, hhyb.2.1, hrec, hhyb.2.2, hpost⟩

end JointPipelineWitness

end Papers.arxiv_2405_03343
