module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2407_09901.StandardEquations
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Real.Basic

/-!
# Periodic Covariances, Spectral Diagonalization, and Lyapunov Bridges

This module formalizes the deterministic linear periodic ODE, diffusion Gramian, periodic
covariance, spectral diagonalization, and autonomous Lyapunov results of Section 3 and Section 4 of
`arXiv:2407.09901` under standard Lean axioms:

1. Fundamental matrix `fundamentalMatrix C t` (`\boldsymbol{\Phi}_C(t)`), its inverse
   `fundamentalMatrixInv C t` (`\boldsymbol{\Phi}_C^{-1}(t)`), diffusion Gramian
   `diffusionGramian C Γ t`, periodic covariance `periodicCovariance C Γ S₀ ε t`
   (`(3.7)`--`(3.10)`), zero-mean periodicity uniqueness under `\overline{\mathbf{CM}}(n)`
   (`(3.8)(i)`), and orthogonal spectral diagonalization `(3.1)` / `(4.3)`
   (`exists_orthogonal_diagUnit_of_posSemidef`, `exists_orthogonal_diagUnit_diffusionGramian`).
2. Autonomous continuous-time Lyapunov bridge (`Proposition 3.1`, `(3.36)`--`(3.40)`, and
   `Remark 3.3`): `hasDerivAt_periodicCovariance_const`,
   `periodicCovariance_discreteLyapunov_const`, `prop3_1_continuousLyapunov_const`, and
   `rem3_3_stationary_const`.

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Eqs. `(3.1)`, `(4.3)`: `exists_orthogonal_diagUnit_of_posSemidef`,
    `exists_orthogonal_diagUnit_diffusionGramian`.
  - Eqs. `(3.7)`--`(3.10)`: `fundamentalMatrix`, `fundamentalMatrixInv`, `diffusionGramian`,
    `periodicCovariance`, `periodic_mean_eq_zero_of_isContractingInvertible`,
    `periodicCovariance_posDef_of_posDef_zero`, `periodicCovariance_add_period`.
  - Proposition 3.1 (, Eqs. `(3.36)`--`(3.40)`):
    `hasDerivAt_periodicCovariance_const`, `periodicCovariance_discreteLyapunov_const`,
    `prop3_1_continuousLyapunov_const`.
  - Remark 3.3: `rem3_3_stationary_const`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset TauCeti
open scoped Matrix Topology

namespace Papers.arxiv_2407_09901

/-! ### 1. Fundamental Matrix, Diffusion Gramian, and Spectral Diagonalization -/

section Fundamental

open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- Fundamental matrix `\boldsymbol{\Phi}_C(t)` solving `\Phi'(t) = C(t) \Phi(t)` with
`\Phi(0) = I_n`. -/
def fundamentalMatrix (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft C t

theorem fundamentalMatrix_def (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    fundamentalMatrix C t = TauCeti.dysonSeriesLeft C t := by rfl

@[simp, grind =]
theorem fundamentalMatrix_apply (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    fundamentalMatrix C t i j = TauCeti.dysonSeriesLeft C t i j := by rfl

theorem fundamentalMatrix_zero (C : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    fundamentalMatrix C 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero C

theorem hasDerivAt_fundamentalMatrix {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) :
    HasDerivAt (fundamentalMatrix C) (C t * fundamentalMatrix C t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft hC t

theorem continuous_fundamentalMatrix {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) : Continuous (fundamentalMatrix C) :=
  TauCeti.continuous_dysonSeriesLeft hC

theorem isUnit_fundamentalMatrix {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) : IsUnit (fundamentalMatrix C t) :=
  TauCeti.isUnit_dysonSeriesLeft hC t

theorem det_fundamentalMatrix {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) :
    (fundamentalMatrix C t).det = Real.exp (∫ s in (0 : ℝ)..t, (C s).trace) :=
  TauCeti.det_dysonSeriesLeft_matrix hC t

@[simp]
theorem fundamentalMatrix_const (C₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    fundamentalMatrix (fun _ ↦ C₀) t = NormedSpace.exp (t • C₀) :=
  TauCeti.dysonSeriesLeft_const C₀ t

theorem fundamentalMatrix_add_of_periodic {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) {θ : ℝ} (hper : Function.Periodic C θ) (t : ℝ) :
    fundamentalMatrix C (t + θ) = fundamentalMatrix C t * fundamentalMatrix C θ :=
  TauCeti.dysonSeriesLeft_add_of_periodic hC hper t

/-- Any fixed vector of a Schur-stable matrix is zero. -/
theorem mulVec_eq_self_imp_zero_of_isSchurStable {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSchurStable) {v : Fin n → ℝ} (hv : A *ᵥ v = v) : v = 0 := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hv]
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  have hlim : Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ v) atTop (𝓝 ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)) :=
    hcont.continuousAt.tendsto.comp (Matrix.isSchurStable_iff.mp hA)
  simpa only [hpow, Matrix.zero_mulVec, tendsto_const_nhds_iff] using hlim

/-- When the monodromy matrix `\Phi_C(\theta)` lies in `\overline{\mathbf{CM}}(n)`, the only
initial mean vector `\mu_0` satisfying `\Phi_C(\theta) \mu_0 = \mu_0` is `0`, so `\Phi_C(t) \mu_0`
vanishes identically. -/
theorem periodic_mean_eq_zero_of_isContractingInvertible {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {θ : ℝ} (hstab : IsContractingInvertible (fundamentalMatrix C θ))
    {μ₀ : Fin n → ℝ} (hper_mean : fundamentalMatrix C θ *ᵥ μ₀ = μ₀) :
    μ₀ = 0 ∧ ∀ t : ℝ, fundamentalMatrix C t *ᵥ μ₀ = 0 := by
  have h0 : μ₀ = 0 := mulVec_eq_self_imp_zero_of_isSchurStable hstab.isSchurStable hper_mean
  exact ⟨h0, fun t ↦ by simp [h0]⟩

/-- Inverse fundamental matrix `\boldsymbol{\Phi}_C^{-1}(t)` solving `\Psi'(t) = -\Psi(t) C(t)`
with `\Psi(0) = I_n`. -/
def fundamentalMatrixInv (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeries (-C) t

theorem fundamentalMatrixInv_def (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    fundamentalMatrixInv C t = TauCeti.dysonSeries (-C) t := by rfl

@[simp, grind =]
theorem fundamentalMatrixInv_apply (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    fundamentalMatrixInv C t i j = TauCeti.dysonSeries (-C) t i j := by rfl

theorem fundamentalMatrixInv_zero (C : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    fundamentalMatrixInv C 0 = 1 :=
  TauCeti.dysonSeries_zero (-C)

theorem hasDerivAt_fundamentalMatrixInv {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) :
    HasDerivAt (fundamentalMatrixInv C) (-(fundamentalMatrixInv C t * C t)) t := by
  refine (TauCeti.hasDerivAt_dysonSeries hC.neg t).congr_deriv ?_
  change dysonSeries (-C) t * (-C t) = -(dysonSeries (-C) t * C t)
  exact mul_neg _ _

theorem continuous_fundamentalMatrixInv {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) : Continuous (fundamentalMatrixInv C) :=
  TauCeti.continuous_dysonSeries hC.neg

@[simp]
theorem fundamentalMatrixInv_mul_fundamentalMatrix {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) :
    fundamentalMatrixInv C t * fundamentalMatrix C t = 1 :=
  TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hC t

@[simp]
theorem fundamentalMatrix_mul_fundamentalMatrixInv {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) :
    fundamentalMatrix C t * fundamentalMatrixInv C t = 1 :=
  TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hC t

theorem fundamentalMatrixInv_eq_inv {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) (t : ℝ) :
    fundamentalMatrixInv C t = (fundamentalMatrix C t)⁻¹ := by
  have hu : IsUnit (fundamentalMatrix C t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fundamentalMatrix hC t)
  calc fundamentalMatrixInv C t
      = fundamentalMatrixInv C t * (fundamentalMatrix C t * (fundamentalMatrix C t)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (fundamentalMatrix C t)⁻¹ := by
          rw [← Matrix.mul_assoc, fundamentalMatrixInv_mul_fundamentalMatrix hC t, Matrix.one_mul]

@[simp]
theorem fundamentalMatrixInv_const (C₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    fundamentalMatrixInv (fun _ ↦ C₀) t = NormedSpace.exp ((-t) • C₀) := by
  have heq : -(fun _ : ℝ ↦ C₀) = fun _ : ℝ ↦ (-C₀) := rfl
  rw [fundamentalMatrixInv_def, heq, TauCeti.dysonSeries_const, smul_neg, ← neg_smul]
  rfl

theorem fundamentalMatrixInv_add_of_periodic {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC : Continuous C) {θ : ℝ} (hper : Function.Periodic C θ) (t : ℝ) :
    fundamentalMatrixInv C (t + θ) = fundamentalMatrixInv C θ * fundamentalMatrixInv C t := by
  have hl : (fundamentalMatrixInv C θ * fundamentalMatrixInv C t) * fundamentalMatrix C (t + θ) =
      1 := by
    rw [fundamentalMatrix_add_of_periodic hC hper t, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fundamentalMatrixInv C t),
      fundamentalMatrixInv_mul_fundamentalMatrix hC t, Matrix.one_mul,
      fundamentalMatrixInv_mul_fundamentalMatrix hC θ]
  calc fundamentalMatrixInv C (t + θ)
      = 1 * fundamentalMatrixInv C (t + θ) := (Matrix.one_mul _).symm
    _ = (fundamentalMatrixInv C θ * fundamentalMatrixInv C t * fundamentalMatrix C (t + θ)) *
          fundamentalMatrixInv C (t + θ) := by rw [hl]
    _ = fundamentalMatrixInv C θ * fundamentalMatrixInv C t := by
          rw [Matrix.mul_assoc (fundamentalMatrixInv C θ * fundamentalMatrixInv C t),
            fundamentalMatrix_mul_fundamentalMatrixInv hC (t + θ), Matrix.mul_one]

end Fundamental

section GramianAndSpectral

open scoped Matrix.Norms.L2Operator

variable {n N : ℕ}

/-- Integrated diffusion Gramian
`\int_0^t (\Phi_C^{-1}(s) \Gamma(s)) (\Phi_C^{-1}(s) \Gamma(s))^\top ds`. -/
def diffusionGramian (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in (0 : ℝ)..t,
    (fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ

theorem diffusionGramian_def (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (t : ℝ) :
    diffusionGramian C Γ t =
      ∫ s in (0 : ℝ)..t,
        (fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ := by rfl

@[simp, grind =]
theorem diffusionGramian_apply (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (t : ℝ) (i j : Fin n) :
    diffusionGramian C Γ t i j =
      (∫ s in (0 : ℝ)..t,
        (fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ) i j := by rfl

theorem diffusionGramian_zero (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) :
    diffusionGramian C Γ 0 = 0 := by
  simp [diffusionGramian_def]

private def entryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private def transposeCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

private def conjMatrixCLM (L R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { toFun := fun X ↦ L * X * R
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    cont := (continuous_const.mul continuous_id).mul continuous_const }

private def quadFormCLM (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ v ⬝ᵥ M *ᵥ v
    map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const) }

theorem continuous_diffusionIntegrand {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ) :
    Continuous fun s : ℝ ↦
      (fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ := by
  have h1 : Continuous fun s : ℝ ↦ fundamentalMatrixInv C s * Γ s :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ ↦
        ((continuous_apply_apply i k).comp (continuous_fundamentalMatrixInv hC)).mul
          ((continuous_apply_apply k j).comp hΓ)
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_apply_apply i k).comp h1).mul ((continuous_apply_apply j k).comp h1)

theorem diffusionGramian_entry {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    (t : ℝ) (i j : Fin n) :
    diffusionGramian C Γ t i j =
      ∫ s in (0 : ℝ)..t,
        ((fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ) i j := by
  rw [diffusionGramian_def]
  exact ((entryCLM i j).intervalIntegral_comp_comm
    ((continuous_diffusionIntegrand hC hΓ).intervalIntegrable (μ := volume) 0 t)).symm

theorem dotProduct_diffusionGramian_mulVec {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    (v : Fin n → ℝ) (t : ℝ) :
    v ⬝ᵥ (diffusionGramian C Γ t *ᵥ v) =
      ∫ s in (0 : ℝ)..t,
        v ⬝ᵥ (((fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ) *ᵥ v) := by
  rw [diffusionGramian_def]
  exact ((quadFormCLM v).intervalIntegral_comp_comm
    ((continuous_diffusionIntegrand hC hΓ).intervalIntegrable (μ := volume) 0 t)).symm

theorem isSymm_diffusionGramian {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ) (t : ℝ) :
    (diffusionGramian C Γ t).IsSymm := by
  rw [Matrix.IsSymm, diffusionGramian_def]
  have hc := (transposeCLM (n := n)).intervalIntegral_comp_comm
    ((continuous_diffusionIntegrand hC hΓ).intervalIntegrable (μ := volume) 0 t)
  change transposeCLM (∫ s in (0 : ℝ)..t, _) = _
  rw [← hc]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ((fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem posSemidef_diffusionGramian {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    {t : ℝ} (ht : 0 ≤ t) : (diffusionGramian C Γ t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial _).trans
    (isSymm_diffusionGramian hC hΓ t), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_diffusionGramian_mulVec hC hΓ v t]
  refine intervalIntegral.integral_nonneg ht fun s _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

theorem continuous_diffusionGramian {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ) :
    Continuous (diffusionGramian C Γ) := by
  have hint := continuous_diffusionIntegrand hC hΓ
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ hint.intervalIntegrable (μ := volume) a b) 0

theorem hasDerivAt_diffusionGramian {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ) (t : ℝ) :
    HasDerivAt (diffusionGramian C Γ)
      ((fundamentalMatrixInv C t * Γ t) * (fundamentalMatrixInv C t * Γ t)ᵀ) t := by
  have hc := continuous_diffusionIntegrand hC hΓ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem fundamentalMatrix_mul_diffusionGramian_mul_transpose_eq
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ) (t : ℝ) :
    fundamentalMatrix C t * diffusionGramian C Γ t * (fundamentalMatrix C t)ᵀ =
      ∫ s in (0 : ℝ)..t,
        (fundamentalMatrix C t * fundamentalMatrixInv C s * Γ s) *
          (fundamentalMatrix C t * fundamentalMatrixInv C s * Γ s)ᵀ := by
  let L := conjMatrixCLM (fundamentalMatrix C t) (fundamentalMatrix C t)ᵀ
  have hc := L.intervalIntegral_comp_comm
    ((continuous_diffusionIntegrand hC hΓ).intervalIntegrable (μ := volume) 0 t)
  change L (diffusionGramian C Γ t) = _
  rw [diffusionGramian_def, ← hc]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change fundamentalMatrix C t *
      ((fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ) *
      (fundamentalMatrix C t)ᵀ =
    (fundamentalMatrix C t * fundamentalMatrixInv C s * Γ s) *
      (fundamentalMatrix C t * fundamentalMatrixInv C s * Γ s)ᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Periodic covariance matrix `\Sigma_\epsilon^c(t)` given by
`\Phi_C(t) (S_0 + \epsilon G(t)) \Phi_C(t)^\top`. -/
def periodicCovariance (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fundamentalMatrix C t * (S₀ + ε • diffusionGramian C Γ t) * (fundamentalMatrix C t)ᵀ

theorem periodicCovariance_def (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) :
    periodicCovariance C Γ S₀ ε t =
      fundamentalMatrix C t * (S₀ + ε • diffusionGramian C Γ t) * (fundamentalMatrix C t)ᵀ := by
  rfl

@[simp, grind =]
theorem periodicCovariance_apply (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ)
    (i j : Fin n) :
    periodicCovariance C Γ S₀ ε t i j =
      (fundamentalMatrix C t * (S₀ + ε • diffusionGramian C Γ t) *
        (fundamentalMatrix C t)ᵀ) i j := by rfl

theorem periodicCovariance_zero (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    periodicCovariance C Γ S₀ ε 0 = S₀ := by
  simp [periodicCovariance_def, fundamentalMatrix_zero, diffusionGramian_zero]

theorem isSymm_periodicCovariance {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsSymm) (ε t : ℝ) :
    (periodicCovariance C Γ S₀ ε t).IsSymm := by
  rw [Matrix.IsSymm, periodicCovariance_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_smul,
    hS₀.eq, (isSymm_diffusionGramian hC hΓ t).eq, Matrix.mul_assoc]

theorem posSemidef_periodicCovariance {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    (periodicCovariance C Γ S₀ ε t).PosSemidef := by
  have hinner : (S₀ + ε • diffusionGramian C Γ t).PosSemidef :=
    hS₀.add ((posSemidef_diffusionGramian hC hΓ ht).smul hε)
  simpa only [periodicCovariance_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hinner.mul_mul_conjTranspose_same (fundamentalMatrix C t)

theorem periodicCovariance_posDef_of_posDef_zero {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    (periodicCovariance C Γ S₀ ε t).PosDef := by
  have hinner : (S₀ + ε • diffusionGramian C Γ t).PosDef :=
    hS₀.add_posSemidef ((posSemidef_diffusionGramian hC hΓ ht).smul hε)
  have hvec : Function.Injective (fundamentalMatrix C t).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr (isUnit_fundamentalMatrix hC t)
  simpa only [periodicCovariance_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hinner.mul_mul_conjTranspose_same hvec

/-- **Periodicity of the covariance matrix**: when `C` and `Γ` are continuous and `θ`-periodic
and `S₀` solves the periodic discrete Lyapunov equation at `θ`,
`\Sigma_\epsilon^c(t + θ) = \Sigma_\epsilon^c(t)` for all `t`. -/
theorem periodicCovariance_add_period {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ) {θ : ℝ}
    (hCper : Function.Periodic C θ) (hΓper : Function.Periodic Γ θ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hlyap : discreteLyapunovOp S₀ (fundamentalMatrix C θ)
      (ε • (fundamentalMatrix C θ * diffusionGramian C Γ θ * (fundamentalMatrix C θ)ᵀ)) = 0)
    (t : ℝ) :
    periodicCovariance C Γ S₀ ε (t + θ) = periodicCovariance C Γ S₀ ε t := by
  let Φθ := fundamentalMatrix C θ
  have hlyap_eq : Φθ * S₀ * Φθᵀ + ε • (Φθ * diffusionGramian C Γ θ * Φθᵀ) = S₀ := by
    have h : Φθ * S₀ * Φθᵀ - S₀ + ε • (Φθ * diffusionGramian C Γ θ * Φθᵀ) = 0 := by
      simpa only [discreteLyapunovOp_def, Φθ] using hlyap
    calc Φθ * S₀ * Φθᵀ + ε • (Φθ * diffusionGramian C Γ θ * Φθᵀ)
        = (Φθ * S₀ * Φθᵀ - S₀ + ε • (Φθ * diffusionGramian C Γ θ * Φθᵀ)) + S₀ := by abel
      _ = S₀ := by rw [h, zero_add]
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    (fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ
  have hf_int : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦
    (continuous_diffusionIntegrand hC hΓ).intervalIntegrable (μ := volume) a b
  have hsplit : diffusionGramian C Γ (t + θ) =
      diffusionGramian C Γ θ + ∫ s in θ..t + θ, f s := by
    rw [diffusionGramian_def, diffusionGramian_def]
    exact (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 θ)
      (hf_int θ (t + θ))).symm
  have hshift : ∫ s in θ..t + θ, f s = ∫ u in (0 : ℝ)..t, f (u + θ) := by
    simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right f θ (a := 0) (b := t)).symm
  let Lθ := conjMatrixCLM Φθ Φθᵀ
  have hconj_tail : Φθ * (∫ u in (0 : ℝ)..t, f (u + θ)) * Φθᵀ = diffusionGramian C Γ t := by
    have hf_shift : Continuous (fun u : ℝ ↦ f (u + θ)) :=
      (continuous_diffusionIntegrand hC hΓ).comp (continuous_id.add continuous_const)
    have hcomm := Lθ.intervalIntegral_comp_comm (hf_shift.intervalIntegrable (μ := volume) 0 t)
    change Lθ (∫ u in (0 : ℝ)..t, f (u + θ)) = _
    rw [← hcomm, diffusionGramian_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change Φθ * f (u + θ) * Φθᵀ = f u
    dsimp only [f, Φθ]
    rw [fundamentalMatrixInv_add_of_periodic hC hCper u, hΓper u,
      Matrix.mul_assoc (fundamentalMatrixInv C θ)]
    have hleft : fundamentalMatrix C θ *
        (fundamentalMatrixInv C θ * (fundamentalMatrixInv C u * Γ u)) =
        fundamentalMatrixInv C u * Γ u := by
      rw [← Matrix.mul_assoc, fundamentalMatrix_mul_fundamentalMatrixInv hC θ, Matrix.one_mul]
    have hright : (fundamentalMatrixInv C u * Γ u)ᵀ * (fundamentalMatrixInv C θ)ᵀ *
        (fundamentalMatrix C θ)ᵀ = (fundamentalMatrixInv C u * Γ u)ᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul,
        fundamentalMatrix_mul_fundamentalMatrixInv hC θ, Matrix.transpose_one, Matrix.mul_one]
    calc fundamentalMatrix C θ *
          (fundamentalMatrixInv C θ * (fundamentalMatrixInv C u * Γ u) *
            (fundamentalMatrixInv C θ * (fundamentalMatrixInv C u * Γ u))ᵀ) *
          (fundamentalMatrix C θ)ᵀ
        = (fundamentalMatrix C θ *
            (fundamentalMatrixInv C θ * (fundamentalMatrixInv C u * Γ u))) *
            (((fundamentalMatrixInv C u * Γ u)ᵀ * (fundamentalMatrixInv C θ)ᵀ) *
              (fundamentalMatrix C θ)ᵀ) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (fundamentalMatrixInv C u * Γ u) * (fundamentalMatrixInv C u * Γ u)ᵀ := by
          rw [hleft, hright]
  rw [periodicCovariance_def, periodicCovariance_def, fundamentalMatrix_add_of_periodic hC hCper t,
    Matrix.transpose_mul, hsplit, hshift]
  change (fundamentalMatrix C t * Φθ) *
      (S₀ + ε • (diffusionGramian C Γ θ + ∫ u in (0 : ℝ)..t, f (u + θ))) *
      (Φθᵀ * (fundamentalMatrix C t)ᵀ) = _
  calc (fundamentalMatrix C t * Φθ) *
        (S₀ + ε • (diffusionGramian C Γ θ + ∫ u in (0 : ℝ)..t, f (u + θ))) *
        (Φθᵀ * (fundamentalMatrix C t)ᵀ)
      = fundamentalMatrix C t *
          ((Φθ * S₀ * Φθᵀ + ε • (Φθ * diffusionGramian C Γ θ * Φθᵀ)) +
            ε • (Φθ * (∫ u in (0 : ℝ)..t, f (u + θ)) * Φθᵀ)) *
          (fundamentalMatrix C t)ᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        abel
    _ = fundamentalMatrix C t * (S₀ + ε • diffusionGramian C Γ t) * (fundamentalMatrix C t)ᵀ := by
        rw [hlyap_eq, hconj_tail]

/-- **Spectral diagonalization of a positive-semidefinite matrix**: any symmetric
positive-semidefinite matrix `M : Matrix (Fin n) (Fin n) ℝ` can be orthogonally conjugated to a
positive linear combination of strictly increasing elementary diagonal projections
`diagUnit n (φ k)`. -/
theorem exists_orthogonal_diagUnit_of_posSemidef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    ∃ (𝒢₀ : Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ) (_ : ξ ≤ n) (φ : Fin ξ → Fin n)
      (lam : Fin ξ → ℝ),
      𝒢₀ * 𝒢₀ᵀ = 1 ∧ 𝒢₀ᵀ * 𝒢₀ = 1 ∧ StrictMono φ ∧ (∀ k, 0 < lam k) ∧
        𝒢₀ * M * 𝒢₀ᵀ = ∑ k : Fin ξ, lam k • diagUnit n (φ k) := by
  have hH : M.IsHermitian := hM.isHermitian
  let U : Matrix.unitaryGroup (Fin n) ℝ := hH.eigenvectorUnitary
  let 𝒢₀ : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hG_coe : 𝒢₀ᵀ = (U : Matrix (Fin n) (Fin n) ℝ) := Matrix.transpose_transpose _
  have hUstar : star (U : Matrix (Fin n) (Fin n) ℝ) = 𝒢₀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  have hG_right : 𝒢₀ * 𝒢₀ᵀ = 1 := by
    have h := Unitary.coe_star_mul_self U; rwa [hUstar, ← hG_coe] at h
  have hG_left : 𝒢₀ᵀ * 𝒢₀ = 1 := by
    have h : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by simp
    rwa [hUstar, ← hG_coe] at h
  have hconj : 𝒢₀ * M * 𝒢₀ᵀ = Matrix.diagonal hH.eigenvalues := by
    have hstar : (star (U : Matrix (Fin n) (Fin n) ℝ)) * M * (U : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal hH.eigenvalues := by
      simpa [Unitary.conjStarAlgAut_apply] using hH.conjStarAlgAut_star_eigenvectorUnitary
    rwa [hUstar, ← hG_coe] at hstar
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0
  let ξ : ℕ := S.card
  have hξ : ξ ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let φ : Fin ξ ↪o Fin n := S.orderEmbOfFin rfl
  let lam : Fin ξ → ℝ := fun k ↦ hH.eigenvalues (φ k)
  refine ⟨𝒢₀, ξ, hξ, φ, lam, hG_right, hG_left, φ.strictMono, fun k ↦ ?_, ?_⟩
  · have hne : hH.eigenvalues (φ k) ≠ 0 :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl k)).2
    exact (hM.eigenvalues_nonneg (φ k)).lt_of_ne' hne
  · rw [hconj]; ext r c
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      diagUnit_apply]
    by_cases hrc : r = c
    · subst hrc
      by_cases hrS : r ∈ S
      · have hr_range : r ∈ Set.range φ := by rw [Finset.range_orderEmbOfFin]; exact hrS
        obtain ⟨k, hk⟩ := hr_range
        rw [Finset.sum_eq_single k]
        · simp [lam, hk]
        · intro j _ hjk
          have hjne : r ≠ φ j := fun h ↦ hjk (φ.injective (hk.trans h).symm)
          simp [hjne]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      · have hzero : hH.eigenvalues r = 0 := by
          by_contra hne; exact hrS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
        simp only [reduceIte, hzero]; symm
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hne : r ≠ φ k := fun h ↦ hrS (h ▸ Finset.orderEmbOfFin_mem S rfl k)
          simp [hne]
    · simp only [hrc, reduceIte]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : r = φ k ∧ c = φ k
        · exact absurd (hk.1.trans hk.2.symm) hrc
        · simp [hk]

/-- Orthogonal spectral diagonalization specialized to
`\Phi_C(\theta) G(\theta) \Phi_C(\theta)^\top` for `0 ≤ θ`. -/
theorem exists_orthogonal_diagUnit_diffusionGramian {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ (𝒢₀ : Matrix (Fin n) (Fin n) ℝ) (ξ : ℕ) (_ : ξ ≤ n) (φ : Fin ξ → Fin n)
      (lam : Fin ξ → ℝ),
      𝒢₀ * 𝒢₀ᵀ = 1 ∧ 𝒢₀ᵀ * 𝒢₀ = 1 ∧ StrictMono φ ∧ (∀ k, 0 < lam k) ∧
        𝒢₀ * (fundamentalMatrix C θ * diffusionGramian C Γ θ * (fundamentalMatrix C θ)ᵀ) *
          𝒢₀ᵀ = ∑ k : Fin ξ, lam k • diagUnit n (φ k) := by
  have hpsd : (fundamentalMatrix C θ * diffusionGramian C Γ θ *
      (fundamentalMatrix C θ)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diffusionGramian hC hΓ hθ).mul_mul_conjTranspose_same (fundamentalMatrix C θ)
  exact exists_orthogonal_diagUnit_of_posSemidef hpsd

end GramianAndSpectral

/-! ### 2. Autonomous Continuous Lyapunov Bridge (`Prop 3.1`, `(3.36)`--`(3.40)`, `Rem 3.3`) -/

section AutonomousLyapunov

open scoped Matrix.Norms.L2Operator

variable {n N : ℕ}

private lemma exp_smul_mul_exp_neg_smul (C₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • C₀) * NormedSpace.exp ((-t) • C₀) = 1 := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hcomm : Commute (t • C₀) ((-t) • C₀) := (Commute.refl C₀).smul_left t |>.smul_right (-t)
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma exp_sub_smul_eq (C₀ : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    NormedSpace.exp ((a - b) • C₀) = NormedSpace.exp (a • C₀) * NormedSpace.exp ((-b) • C₀) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hcomm : Commute (a • C₀) ((-b) • C₀) := (Commute.refl C₀).smul_left a |>.smul_right (-b)
  rw [sub_eq_add_neg, add_smul, NormedSpace.exp_add_of_commute hcomm]

/-- **Time derivative of `\Sigma_\epsilon^c(t)` in the autonomous-drift case**:
when `C(t) ≡ C₀`, `d\Sigma_\epsilon^c(t)/dt = C₀ \Sigma_\epsilon^c(t) + \Sigma_\epsilon^c(t) C₀^\top
+ \epsilon \Gamma(t) \Gamma(t)^\top`. -/
theorem hasDerivAt_periodicCovariance_const (C₀ : Matrix (Fin n) (Fin n) ℝ)
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hΓ : Continuous Γ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) :
    HasDerivAt (periodicCovariance (fun _ ↦ C₀) Γ S₀ ε)
      (C₀ * periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t +
        periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t * C₀ᵀ + ε • (Γ t * (Γ t)ᵀ)) t := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let L : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp (s • C₀)
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ S₀ + ε • diffusionGramian (fun _ ↦ C₀) Γ s
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp (s • C₀ᵀ)
  let K : Matrix (Fin n) (Fin n) ℝ :=
    (fundamentalMatrixInv (fun _ ↦ C₀) t * Γ t) * (fundamentalMatrixInv (fun _ ↦ C₀) t * Γ t)ᵀ
  have hL : HasDerivAt L (C₀ * L t) t := hasDerivAt_exp_smul_const' C₀ t
  have hM : HasDerivAt M (ε • K) t :=
    ((hasDerivAt_diffusionGramian continuous_const hΓ t).const_smul ε).const_add S₀
  have hR : HasDerivAt R (R t * C₀ᵀ) t := hasDerivAt_exp_smul_const C₀ᵀ t
  have hLMR : HasDerivAt (fun s ↦ L s * M s * R s)
      (((C₀ * L t) * M t + L t * (ε • K)) * R t + (L t * M t) * (R t * C₀ᵀ)) t :=
    (hL.mul hM).mul hR
  have heq_fn : periodicCovariance (fun _ ↦ C₀) Γ S₀ ε = fun s ↦ L s * M s * R s := by
    funext s; dsimp only [L, M, R]
    rw [periodicCovariance_def, fundamentalMatrix_const, ← Matrix.transpose_smul,
      Matrix.exp_transpose]
  have hcancel : L t * (fundamentalMatrixInv (fun _ ↦ C₀) t * Γ t) = Γ t := by
    dsimp only [L]
    rw [fundamentalMatrixInv_const, ← Matrix.mul_assoc, exp_smul_mul_exp_neg_smul, Matrix.one_mul]
  have hR_eq : R t = (NormedSpace.exp (t • C₀))ᵀ := by
    dsimp only [R]; rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  have hdiff_term : L t * (ε • K) * R t = ε • (Γ t * (Γ t)ᵀ) := by
    have hcancelT : (fundamentalMatrixInv (fun _ ↦ C₀) t * Γ t)ᵀ * (NormedSpace.exp (t • C₀))ᵀ =
        (Γ t)ᵀ := by rw [← Matrix.transpose_mul, hcancel]
    dsimp only [K]
    rw [Matrix.mul_smul, Matrix.smul_mul, hR_eq, ← Matrix.mul_assoc (L t), hcancel,
      Matrix.mul_assoc (Γ t), hcancelT]
  have hderiv_eq :
      ((C₀ * L t) * M t + L t * (ε • K)) * R t + (L t * M t) * (R t * C₀ᵀ) =
      C₀ * periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t +
        periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t * C₀ᵀ + ε • (Γ t * (Γ t)ᵀ) := by
    rw [congrFun heq_fn t]
    calc ((C₀ * L t) * M t + L t * (ε • K)) * R t + (L t * M t) * (R t * C₀ᵀ)
        = C₀ * (L t * M t * R t) + (L t * M t * R t) * C₀ᵀ + L t * (ε • K) * R t := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = C₀ * (L t * M t * R t) + (L t * M t * R t) * C₀ᵀ + ε • (Γ t * (Γ t)ᵀ) := by
          rw [hdiff_term]
  rw [heq_fn] at hderiv_eq ⊢
  exact hLMR.congr_deriv hderiv_eq

/-- **Autonomous discrete Lyapunov characterization**: when `C(t) ≡ C₀`, `Γ` is continuous and
`θ`-periodic, and `S₀` solves the periodic discrete Lyapunov equation at `θ`, `\Sigma_\epsilon^c(t)`
satisfies the shifted discrete Lyapunov equation at `NormedSpace.exp (θ • C₀)` for every `t`. -/
theorem periodicCovariance_discreteLyapunov_const (C₀ : Matrix (Fin n) (Fin n) ℝ)
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hΓ : Continuous Γ) {θ : ℝ}
    (hΓper : Function.Periodic Γ θ) {S₀ : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hlyap : discreteLyapunovOp S₀ (fundamentalMatrix (fun _ ↦ C₀) θ)
      (ε • (fundamentalMatrix (fun _ ↦ C₀) θ * diffusionGramian (fun _ ↦ C₀) Γ θ *
        (fundamentalMatrix (fun _ ↦ C₀) θ)ᵀ)) = 0)
    (t : ℝ) :
    discreteLyapunovOp (periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t) (NormedSpace.exp (θ • C₀))
      (ε • ∫ s in (0 : ℝ)..θ,
        (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s)) *
          (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s))ᵀ) = 0 := by
  have hper_cov : periodicCovariance (fun _ ↦ C₀) Γ S₀ ε (t + θ) =
      periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t :=
    periodicCovariance_add_period continuous_const hΓ (fun _ ↦ rfl) hΓper hlyap t
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    (fundamentalMatrixInv (fun _ ↦ C₀) s * Γ s) * (fundamentalMatrixInv (fun _ ↦ C₀) s * Γ s)ᵀ
  have hf_cont : Continuous f := continuous_diffusionIntegrand continuous_const hΓ
  have hsplit : diffusionGramian (fun _ ↦ C₀) Γ (t + θ) =
      diffusionGramian (fun _ ↦ C₀) Γ t + ∫ u in t..t + θ, f u := by
    rw [diffusionGramian_def, diffusionGramian_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 t)
      (hf_cont.intervalIntegrable (μ := volume) t (t + θ))).symm
  have hcomp : ∫ u in t..t + θ, f u = ∫ s in (0 : ℝ)..θ, f (t + s) := by
    simpa only [add_zero] using (intervalIntegral.integral_comp_add_left f t (a := 0) (b := θ)).symm
  let L := conjMatrixCLM (NormedSpace.exp ((t + θ) • C₀)) (NormedSpace.exp ((t + θ) • C₀))ᵀ
  have hf_tshift : Continuous (fun s : ℝ ↦ f (t + s)) :=
    hf_cont.comp (continuous_const.add continuous_id)
  have hcomm := L.intervalIntegral_comp_comm (hf_tshift.intervalIntegrable (μ := volume) 0 θ)
  have htail :
      NormedSpace.exp ((t + θ) • C₀) * (∫ s in (0 : ℝ)..θ, f (t + s)) *
          (NormedSpace.exp ((t + θ) • C₀))ᵀ =
        ∫ s in (0 : ℝ)..θ,
          (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s)) *
            (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s))ᵀ := by
    change L (∫ s in (0 : ℝ)..θ, f (t + s)) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change NormedSpace.exp ((t + θ) • C₀) * f (t + s) * (NormedSpace.exp ((t + θ) • C₀))ᵀ = _
    dsimp only [f]
    rw [fundamentalMatrixInv_const]
    have hfac : NormedSpace.exp ((t + θ) • C₀) *
        NormedSpace.exp ((-(t + s)) • C₀) * Γ (t + s) =
        NormedSpace.exp ((θ - s) • C₀) * Γ (t + s) := by
      rw [← exp_sub_smul_eq, show (t + θ) - (t + s) = θ - s by ring]
    calc NormedSpace.exp ((t + θ) • C₀) *
          (NormedSpace.exp ((-(t + s)) • C₀) * Γ (t + s) *
            (NormedSpace.exp ((-(t + s)) • C₀) * Γ (t + s))ᵀ) *
          (NormedSpace.exp ((t + θ) • C₀))ᵀ
        = (NormedSpace.exp ((t + θ) • C₀) *
            NormedSpace.exp ((-(t + s)) • C₀) * Γ (t + s)) *
            (NormedSpace.exp ((t + θ) • C₀) *
              NormedSpace.exp ((-(t + s)) • C₀) * Γ (t + s))ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s)) *
            (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s))ᵀ := by rw [hfac]
  have hexp_add : NormedSpace.exp ((t + θ) • C₀) =
      NormedSpace.exp (θ • C₀) * NormedSpace.exp (t • C₀) := by
    have h := fundamentalMatrix_add_of_periodic (C := fun _ : ℝ ↦ C₀) continuous_const
      (fun _ ↦ rfl) (θ := t) θ
    simpa only [fundamentalMatrix_const, add_comm] using h
  have hshift :
      periodicCovariance (fun _ ↦ C₀) Γ S₀ ε (t + θ) =
        NormedSpace.exp (θ • C₀) * periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t *
            (NormedSpace.exp (θ • C₀))ᵀ +
          ε • ∫ s in (0 : ℝ)..θ,
            (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s)) *
              (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s))ᵀ := by
    rw [periodicCovariance_def, periodicCovariance_def, fundamentalMatrix_const,
      fundamentalMatrix_const, hexp_add, Matrix.transpose_mul, hsplit, hcomp]
    calc (NormedSpace.exp (θ • C₀) * NormedSpace.exp (t • C₀)) *
          (S₀ + ε • (diffusionGramian (fun _ ↦ C₀) Γ t + ∫ s in (0 : ℝ)..θ, f (t + s))) *
          ((NormedSpace.exp (t • C₀))ᵀ * (NormedSpace.exp (θ • C₀))ᵀ)
        = NormedSpace.exp (θ • C₀) *
            (NormedSpace.exp (t • C₀) * (S₀ + ε • diffusionGramian (fun _ ↦ C₀) Γ t) *
              (NormedSpace.exp (t • C₀))ᵀ) *
            (NormedSpace.exp (θ • C₀))ᵀ +
          ε • (NormedSpace.exp ((t + θ) • C₀) * (∫ s in (0 : ℝ)..θ, f (t + s)) *
            (NormedSpace.exp ((t + θ) • C₀))ᵀ) := by
          rw [hexp_add, Matrix.transpose_mul]
          simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
          abel
      _ = _ := by rw [htail]
  rw [discreteLyapunovOp_def]
  calc NormedSpace.exp (θ • C₀) * periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t *
          (NormedSpace.exp (θ • C₀))ᵀ -
        periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t +
      ε • ∫ s in (0 : ℝ)..θ,
        (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s)) *
          (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s))ᵀ
      = (NormedSpace.exp (θ • C₀) * periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t *
            (NormedSpace.exp (θ • C₀))ᵀ +
          ε • ∫ s in (0 : ℝ)..θ,
            (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s)) *
              (NormedSpace.exp ((θ - s) • C₀) * Γ (t + s))ᵀ) -
        periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t := by abel
    _ = 0 := by rw [← hshift, hper_cov, sub_self]

/-- **Differential continuous-time Lyapunov equation in the autonomous-drift case**: when
`C(t) ≡ C₀`, the periodic covariance `\Sigma_\epsilon^c(t)` solves
`\Im_c(\Sigma_\epsilon^c(t), C₀, \epsilon \Gamma(t)\Gamma(t)^\top - d\Sigma_\epsilon^c(t)/dt) = 0`.
-/
theorem prop3_1_continuousLyapunov_const (C₀ : Matrix (Fin n) (Fin n) ℝ)
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hΓ : Continuous Γ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) :
    continuousLyapunovOp (periodicCovariance (fun _ ↦ C₀) Γ S₀ ε t) C₀
      (ε • (Γ t * (Γ t)ᵀ) - deriv (periodicCovariance (fun _ ↦ C₀) Γ S₀ ε) t) = 0 := by
  rw [continuousLyapunovOp_def, (hasDerivAt_periodicCovariance_const C₀ hΓ S₀ ε t).deriv]
  abel

/-- **Stationary autonomous specialization**: when both `C(t) ≡ C₀` and `Γ(t) ≡ Γ₀` are constant
with `C₀.IsHurwitzStable` and `0 < θ`, any solution `S₀` of the periodic discrete Lyapunov equation
at `θ` equals `\epsilon \int_0^\infty e^{C₀ s} \Gamma₀ \Gamma₀^\top e^{C₀^\top s} ds`,
`\Sigma_\epsilon^c(t)` is constant in `t` with derivative `0`, and
`\Im_c(\Sigma_\epsilon^c(t), C₀, \epsilon \Gamma₀ \Gamma₀^\top) = 0`. -/
theorem rem3_3_stationary_const {C₀ : Matrix (Fin n) (Fin n) ℝ} (hC₀ : C₀.IsHurwitzStable)
    (Γ₀ : Matrix (Fin n) (Fin N) ℝ) {θ : ℝ} (hθ : 0 < θ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (ε : ℝ)
    (hlyap : discreteLyapunovOp S₀ (fundamentalMatrix (fun _ ↦ C₀) θ)
      (ε • (fundamentalMatrix (fun _ ↦ C₀) θ *
        diffusionGramian (fun _ ↦ C₀) (fun _ ↦ Γ₀) θ *
        (fundamentalMatrix (fun _ ↦ C₀) θ)ᵀ)) = 0) :
    S₀ = ε • Matrix.infiniteControllabilityGramian C₀ Γ₀ ∧
      (∀ t : ℝ, periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) S₀ ε t =
        ε • Matrix.infiniteControllabilityGramian C₀ Γ₀) ∧
      (∀ t : ℝ, deriv (periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) S₀ ε) t = 0) ∧
      (∀ t : ℝ, continuousLyapunovOp
        (periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) S₀ ε t) C₀
        (ε • (Γ₀ * Γ₀ᵀ)) = 0) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let Ginf := Matrix.infiniteControllabilityGramian C₀ Γ₀
  let Gterm : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    ε • (fundamentalMatrix (fun _ ↦ C₀) s *
      diffusionGramian (fun _ ↦ C₀) (fun _ ↦ Γ₀) s *
      (fundamentalMatrix (fun _ ↦ C₀) s)ᵀ)
  have hlyap_inf : C₀ * Ginf + Ginf * C₀ᵀ = -(Γ₀ * Γ₀ᵀ) :=
    hC₀.mul_infiniteControllabilityGramian_add_mul_transpose Γ₀
  have hftc : ∀ s : ℝ,
      NormedSpace.exp (s • C₀) * (ε • Ginf) * (NormedSpace.exp (s • C₀))ᵀ + Gterm s = ε • Ginf := by
    intro s
    let F : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun u ↦ NormedSpace.exp (u • C₀) * (ε • Ginf) * NormedSpace.exp (u • C₀ᵀ)
    let g : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun u ↦ -(ε • (NormedSpace.exp (u • C₀) * (Γ₀ * Γ₀ᵀ) * NormedSpace.exp (u • C₀ᵀ)))
    have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt F (g u) u := fun u _ ↦ by
      refine (Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose' C₀ (ε • Ginf) u).congr_deriv ?_
      dsimp only [g]
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hlyap_inf, smul_neg, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hg_cont : Continuous g := Continuous.neg (Continuous.const_smul
      (((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
        continuous_const).mul
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))) ε)
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hg_cont.intervalIntegrable (μ := volume) 0 s)
    have hFs : NormedSpace.exp (s • C₀) * (ε • Ginf) * (NormedSpace.exp (s • C₀))ᵀ = F s := by
      dsimp only [F]; rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    have hgram :
        Gterm s = ε • ∫ u in (0 : ℝ)..s,
          NormedSpace.exp (u • C₀) * (Γ₀ * Γ₀ᵀ) * NormedSpace.exp (u • C₀ᵀ) := by
      dsimp only [Gterm]; congr 1
      rw [fundamentalMatrix_mul_diffusionGramian_mul_transpose_eq continuous_const continuous_const]
      have hrev := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ NormedSpace.exp (u • C₀) * (Γ₀ * Γ₀ᵀ) * NormedSpace.exp (u • C₀ᵀ))
        (a := 0) (b := s) s
      simp only [sub_zero, sub_self] at hrev
      rw [← hrev]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [fundamentalMatrix_const, fundamentalMatrixInv_const, ← exp_sub_smul_eq,
        Matrix.transpose_mul, ← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.mul_assoc]
    have h_int_g :
        ε • ∫ u in (0 : ℝ)..s,
          NormedSpace.exp (u • C₀) * (Γ₀ * Γ₀ᵀ) * NormedSpace.exp (u • C₀ᵀ) =
        -(∫ u in (0 : ℝ)..s, g u) := by
      dsimp only [g]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul, neg_neg]
    have hF0 : F 0 = ε • Ginf := by simp [F]
    rw [hFs, hgram, h_int_g, h_int, hF0]; abel
  have hS₀ : S₀ = ε • Ginf := by
    let A := NormedSpace.exp (θ • C₀)
    have hA_S₀ : A * S₀ * Aᵀ + Gterm θ = S₀ := by
      have hsub : A * S₀ * Aᵀ - S₀ + Gterm θ = 0 := by
        simpa only [discreteLyapunovOp_def, A, Gterm, fundamentalMatrix_const] using hlyap
      calc A * S₀ * Aᵀ + Gterm θ = (A * S₀ * Aᵀ - S₀ + Gterm θ) + S₀ := by abel
        _ = S₀ := by rw [hsub, zero_add]
    have hA_inf : A * (ε • Ginf) * Aᵀ + Gterm θ = ε • Ginf := hftc θ
    let D := S₀ - ε • Ginf
    have hD_step : A * D * Aᵀ = D := by
      dsimp only [D]; rw [Matrix.mul_sub, Matrix.sub_mul]
      calc A * S₀ * Aᵀ - A * (ε • Ginf) * Aᵀ
          = (A * S₀ * Aᵀ + Gterm θ) - (A * (ε • Ginf) * Aᵀ + Gterm θ) := by abel
        _ = S₀ - ε • Ginf := by rw [hA_S₀, hA_inf]
    have hD_iter : ∀ k : ℕ,
        NormedSpace.exp (((k : ℝ) * θ) • C₀) * D * NormedSpace.exp (((k : ℝ) * θ) • C₀ᵀ) = D := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hstep1 : NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * θ) • C₀) =
            A * NormedSpace.exp (((k : ℝ) * θ) • C₀) := by
          have hadd : (((k + 1 : ℕ) : ℝ) * θ) = θ + (k : ℝ) * θ := by push_cast; ring
          have hcomm : Commute (θ • C₀) (((k : ℝ) * θ) • C₀) :=
            (Commute.refl C₀).smul_left θ |>.smul_right ((k : ℝ) * θ)
          rw [hadd, add_smul, NormedSpace.exp_add_of_commute hcomm]
        have hA_T : NormedSpace.exp (θ • C₀ᵀ) = Aᵀ := by
          dsimp only [A]; rw [← Matrix.transpose_smul, Matrix.exp_transpose]
        have hstep2 : NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * θ) • C₀ᵀ) =
            NormedSpace.exp (((k : ℝ) * θ) • C₀ᵀ) * Aᵀ := by
          have hadd : (((k + 1 : ℕ) : ℝ) * θ) = (k : ℝ) * θ + θ := by push_cast; ring
          have hcomm : Commute (((k : ℝ) * θ) • C₀ᵀ) (θ • C₀ᵀ) :=
            (Commute.refl C₀ᵀ).smul_left ((k : ℝ) * θ) |>.smul_right θ
          rw [hadd, add_smul, NormedSpace.exp_add_of_commute hcomm, hA_T]
        calc NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * θ) • C₀) * D *
              NormedSpace.exp ((((k + 1 : ℕ) : ℝ) * θ) • C₀ᵀ)
            = A * (NormedSpace.exp (((k : ℝ) * θ) • C₀) * D *
                NormedSpace.exp (((k : ℝ) * θ) • C₀ᵀ)) * Aᵀ := by
              rw [hstep1, hstep2]; simp only [Matrix.mul_assoc]
          _ = D := by rw [ih, hD_step]
    have hscale : Tendsto (fun k : ℕ ↦ (k : ℝ) * θ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hθ
    have hlim : Tendsto
        (fun k : ℕ ↦
          NormedSpace.exp (((k : ℝ) * θ) • C₀) * D * NormedSpace.exp (((k : ℝ) * θ) • C₀ᵀ))
        atTop (𝓝 (0 * D * 0)) :=
      ((hC₀.tendsto_exp_smul_atTop_zero.comp hscale).mul tendsto_const_nhds).mul
        (hC₀.transpose.tendsto_exp_smul_atTop_zero.comp hscale)
    have hlimD : Tendsto (fun _ : ℕ ↦ D) atTop (𝓝 0) := by
      simpa only [hD_iter, Matrix.zero_mul, Matrix.mul_zero] using hlim
    exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp hlimD)
  have hcov_const : ∀ t : ℝ,
      periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) S₀ ε t = ε • Ginf := by
    intro t
    rw [periodicCovariance_def, hS₀, Matrix.mul_add, Matrix.add_mul, fundamentalMatrix_const,
      Matrix.mul_smul (NormedSpace.exp (t • C₀)) ε (diffusionGramian _ _ t),
      Matrix.smul_mul ε (NormedSpace.exp (t • C₀) * diffusionGramian _ _ t)
        (NormedSpace.exp (t • C₀))ᵀ]
    simpa only [Gterm, fundamentalMatrix_const] using hftc t
  have hderiv_zero : ∀ t : ℝ,
      deriv (periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) S₀ ε) t = 0 := by
    intro t; rw [show periodicCovariance (fun _ ↦ C₀) (fun _ ↦ Γ₀) S₀ ε = fun _ ↦ ε • Ginf from
      funext hcov_const, deriv_const]
  refine ⟨hS₀, hcov_const, hderiv_zero, fun t ↦ ?_⟩
  have hprop := prop3_1_continuousLyapunov_const C₀ (Γ := fun _ ↦ Γ₀) continuous_const S₀ ε t
  rwa [hderiv_zero t, sub_zero] at hprop

/-- If `0 < θ` and the constant-coefficient fundamental matrix `\Phi_{C₀}(\theta)` is Schur
stable, then `C₀` is Hurwitz stable. -/
theorem isHurwitzStable_of_fundamentalMatrix_const_isSchurStable
    {C₀ : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hschur : (fundamentalMatrix (fun _ ↦ C₀) θ).IsSchurStable) :
    C₀.IsHurwitzStable := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hev
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℂ) :=
    { toFun := fun M ↦ (M.map (algebraMap ℝ ℂ)) *ᵥ v
      map_add' := fun M₁ M₂ ↦ by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Pi.add_apply,
          map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        ext i
        simp only [RingHom.id_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Complex.real_smul,
          Complex.coe_algebraMap, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
      cont := by
        have hmap : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) :=
          continuous_pi fun i ↦ continuous_pi fun j ↦
            Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
        exact hmap.matrix_mulVec continuous_const }
  let w : ℝ → (Fin n → ℂ) := fun s ↦
    Complex.exp (-(s : ℂ) * z) • L (NormedSpace.exp (s • C₀))
  have hw : ∀ s : ℝ, HasDerivAt w 0 s := fun s ↦ by
    have hcoe : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * z) (-z) s := by
      simpa using (hcoe.neg.mul_const z)
    have hexp_c : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ) * z))
        (Complex.exp (-(s : ℂ) * z) * (-z)) s :=
      (Complex.hasDerivAt_exp (-(s : ℂ) * z)).comp s harg
    have hexp_m : HasDerivAt (fun u : ℝ ↦ L (NormedSpace.exp (u • C₀)))
        (z • L (NormedSpace.exp (s • C₀))) s := by
      have hm := (L.hasFDerivAt (x := NormedSpace.exp (s • C₀))).comp_hasDerivAt s
        (hasDerivAt_exp_smul_const C₀ s)
      refine hm.congr_deriv ?_
      change L (NormedSpace.exp (s • C₀) * C₀) = z • L (NormedSpace.exp (s • C₀))
      dsimp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul]
    refine (hexp_c.smul hexp_m).congr_deriv ?_
    simp only [smul_smul, ← add_smul]
    rw [show Complex.exp (-(s : ℂ) * z) * z + Complex.exp (-(s : ℂ) * z) * -z = 0 by ring,
      zero_smul]
  have hw_eq : ∀ s : ℝ, L (NormedSpace.exp (s • C₀)) = Complex.exp ((s : ℂ) * z) • v := fun s ↦ by
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hw u).differentiableAt)
      (fun u ↦ (hw u).deriv) s 0
    have hw0 : w 0 = v := by simp [w, L]
    rw [hw0] at hconst
    have hmul := congrArg (fun x : Fin n → ℂ ↦ Complex.exp ((s : ℂ) * z) • x) hconst
    simpa [w, smul_smul, ← Complex.exp_add] using hmul
  have hexp_pow : ∀ k : ℕ,
      NormedSpace.exp (((k : ℝ) * θ) • C₀) = (NormedSpace.exp (θ • C₀)) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomm : Commute (((k : ℝ) * θ) • C₀) (θ • C₀) :=
        (Commute.refl C₀).smul_left _ |>.smul_right _
      rw [Nat.cast_succ, add_mul, one_mul, add_smul, NormedSpace.exp_add_of_commute hcomm, ih,
        pow_succ]
  have hlim_vec : Tendsto (fun k : ℕ ↦ (Complex.exp ((θ : ℂ) * z)) ^ k • v) atTop (𝓝 0) := by
    have hschur' : (NormedSpace.exp (θ • C₀)).IsSchurStable := by
      simpa only [fundamentalMatrix_const] using hschur
    have hpow := Matrix.isSchurStable_iff.mp hschur'
    have hL := L.continuous.continuousAt.tendsto.comp hpow
    rw [map_zero] at hL
    refine hL.congr fun k ↦ ?_
    change L ((NormedSpace.exp (θ • C₀)) ^ k) = (Complex.exp ((θ : ℂ) * z)) ^ k • v
    rw [← hexp_pow k, hw_eq ((k : ℝ) * θ), ← Complex.exp_nat_mul]
    push_cast
    simp [mul_assoc]
  have hlim_norm : Tendsto (fun k : ℕ ↦ ‖Complex.exp ((θ : ℂ) * z)‖ ^ k) atTop (𝓝 0) := by
    have hn := continuous_norm.continuousAt.tendsto.comp hlim_vec
    simp only [norm_zero] at hn
    have hsmul := hn.const_mul (‖v‖⁻¹)
    rw [mul_zero] at hsmul
    have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine hsmul.congr fun k ↦ ?_
    change ‖v‖⁻¹ * ‖(Complex.exp ((θ : ℂ) * z)) ^ k • v‖ = ‖Complex.exp ((θ : ℂ) * z)‖ ^ k
    rw [norm_smul, norm_pow, mul_comm (‖v‖⁻¹), mul_assoc, mul_inv_cancel₀ hv_ne, mul_one]
  have hlt1 : ‖Complex.exp ((θ : ℂ) * z)‖ < 1 := by
    have habs := tendsto_pow_atTop_nhds_zero_iff.mp hlim_norm
    rwa [abs_of_nonneg (norm_nonneg _)] at habs
  rw [Complex.norm_exp] at hlt1
  have hre : ((θ : ℂ) * z).re < 0 := Real.exp_lt_one_iff.mp hlt1
  have hre' : θ * z.re < 0 := by simpa using hre
  nlinarith

end AutonomousLyapunov

end Papers.arxiv_2407_09901
