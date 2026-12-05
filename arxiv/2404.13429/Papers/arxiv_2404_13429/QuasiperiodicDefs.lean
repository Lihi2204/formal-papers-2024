module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.TorusCalculus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Quasiperiodic Invariant Tori, Variational Propagators, and Hyperbolic Projections

This module defines the canonical state-space carriers for quasiperiodic invariant `(m + 1)`-tori of
autonomous ODEs `x' = T f(x)` in `EuclideanSpace ℝ (Fin n)` from Section 3.1, Section 3.1.2, and
Appendix A of Ahsan, Dankowicz, and Kuehn (`arXiv:2404.13429v1`) under standard Lean axioms:

- `QuasiperiodicTorus`: quasiperiodic torus `γ(φ, t)` with tangent frame `nablaMat`, variational
  propagator `fundMat`, inverse `fundMatInv`, cocycle identities, tangent conservation laws, and
  shift-defect operators `gammaZeroOp` and `gammaTimeOp`.
- `NormallyHyperbolicTorus`: quasiperiodic torus equipped with `C¹` `ℤ^m`-periodic covector fields
  `wTime` and `wPhase` (assembled into `omegaMat`), projection family `proj`, transversal section
  space `transversalSections`, and adjoint fields `adjointTime`, `adjointPhase` (assembled into
  `lambdaMat`).

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.1 (lines 669–706), Section 3.1.2 (lines 912–918, 972–974), and
  Appendix A (lines 1176–1180) of `AhsanDankowiczKuehn.tex`: `\label{eq:determtorus}`,
  `\label{eq:varprobquasi}`.

-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section Helpers

private noncomputable def matrixPiCLE (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j
      invFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} {k : WithTop ℕ∞} {M : E → Matrix (Fin a) (Fin b) ℝ} :
    ContDiff ℝ k M ↔ ∀ i j, ContDiff ℝ k (fun x ↦ M x i j) := by
  constructor
  · intro hM i j
    have h1 : ContDiff ℝ k (fun x ↦ matrixPiCLE a b (M x)) :=
      (matrixPiCLE a b).contDiff.comp hM
    exact contDiff_pi.mp (contDiff_pi.mp h1 i) j
  · intro h
    have h1 : ContDiff ℝ k (fun x (i : Fin a) (j : Fin b) ↦ M x i j) :=
      contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ h i j
    exact (matrixPiCLE a b).symm.contDiff.comp h1

private noncomputable def toEuclideanCLE' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private noncomputable def transposeCLE' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv

private theorem coe_symm_toEuclideanCLE' {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (toEuclideanCLE' n).symm L = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L := by rfl

private theorem contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {M : E → Matrix (Fin a) (Fin b) ℝ} {N : E → Matrix (Fin b) (Fin c) ℝ}
    (hM : ContDiff ℝ 1 M) (hN : ContDiff ℝ 1 N) :
    ContDiff ℝ 1 (fun x ↦ M x * N x) := by
  refine contDiff_matrix_iff.mpr fun i k ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun j _ ↦
    (contDiff_matrix_iff.mp hM i j).mul (contDiff_matrix_iff.mp hN j k)

end Helpers

/-! ### Part 1: Quasiperiodic Invariant Tori and Variational Propagators -/

/-- A quasiperiodic invariant `(m + 1)`-torus `γ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)` of
the autonomous ODE `x' = T • f(x)` with `T > 0`, `f ∈ C²`, `γ ∈ C²`, `ℤ^m`-periodicity in `φ`,
quasiperiodicity `γ(φ, t + 1) = γ(φ + ρ, t)`, and linearly independent tangent vectors
`(∂_t γ(φ, 0), ∂_{φ_1} γ(φ, 0), …, ∂_{φ_m} γ(φ, 0))` at every `φ`. -/
@[ext] structure QuasiperiodicTorus (n m : ℕ) where
  /-- Autonomous vector field on `ℝ^n`. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Positive time-scaling period `T > 0`. -/
  T : ℝ
  /-- Rotation vector `ρ ∈ ℝ^m`. -/
  ρ : Fin m → ℝ
  /-- Quasiperiodic torus parametrization `γ(φ, t) ∈ ℝ^n`. -/
  γ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Positivity `0 < T`. -/
  hT : 0 < T
  /-- `C²` regularity of `f`. -/
  hf : ContDiff ℝ 2 f
  /-- Joint `C²` regularity of `γ` on `(Fin m → ℝ) × ℝ`. -/
  hγ_smooth : ContDiff ℝ 2 (Function.uncurry γ)
  /-- Coordinatewise `ℤ^m`-periodicity in `φ`. -/
  hγ_per : ∀ t, IsZPeriodic (fun φ ↦ γ φ t)
  /-- Quasiperiodic shift identity `γ(φ, t + 1) = γ(φ + ρ, t)`. -/
  hγ_qper : ∀ φ t, γ φ (t + 1) = γ (φ + ρ) t
  /-- Autonomous ODE `∂_t γ(φ, t) = T • f(γ(φ, t))`. -/
  hγ_ode : ∀ φ t, HasDerivAt (γ φ) (T • f (γ φ t)) t
  /-- Linear independence of `(∂_t γ(φ, 0), ∂_{φ_1} γ(φ, 0), …, ∂_{φ_m} γ(φ, 0))` at each `φ`. -/
  hγ_indep : ∀ φ, LinearIndependent ℝ
    (Fin.cases (deriv (γ φ) 0)
      (fun i : Fin m ↦ fderiv ℝ (fun ψ ↦ γ ψ 0) φ (Pi.single i (1 : ℝ))))

namespace QuasiperiodicTorus

variable {n m : ℕ} (o : QuasiperiodicTorus n m)

/-- Time partial derivative `∂_t γ(φ, t)`. -/
noncomputable def derivTime (φ : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv (o.γ φ) t

theorem derivTime_def (φ : Fin m → ℝ) (t : ℝ) :
    o.derivTime φ t = deriv (o.γ φ) t := by rfl

/-- ODE identity `∂_t γ(φ, t) = T • f(γ(φ, t))`. -/
theorem derivTime_eq_smul_f (φ : Fin m → ℝ) (t : ℝ) :
    o.derivTime φ t = o.T • o.f (o.γ φ t) :=
  (o.hγ_ode φ t).deriv

/-- Phase partial derivative `∂_{φ_i} γ(φ, t)`. -/
noncomputable def derivPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun ψ ↦ o.γ ψ t) φ (Pi.single i (1 : ℝ))

theorem derivPhase_def (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    o.derivPhase i φ t = fderiv ℝ (fun ψ ↦ o.γ ψ t) φ (Pi.single i (1 : ℝ)) := by rfl

/-- Indexed `(m + 1)`-tuple of tangent vectors `(∂_t γ, ∂_{φ_1} γ, …, ∂_{φ_m} γ)`. -/
noncomputable def tangentVec (φ : Fin m → ℝ) (t : ℝ) (idx : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  Fin.cases (o.derivTime φ t) (fun i ↦ o.derivPhase i φ t) idx

@[simp] theorem tangentVec_zero (φ : Fin m → ℝ) (t : ℝ) :
    o.tangentVec φ t 0 = o.derivTime φ t := by rfl

@[simp] theorem tangentVec_succ (φ : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    o.tangentVec φ t i.succ = o.derivPhase i φ t := by rfl

/-- Tangent matrix `∇(φ, t) = (∂_t γ(φ, t)  ∂_{φ_1} γ(φ, t) … ∂_{φ_m} γ(φ, t)) ∈ ℝ^{n × (m+1)}`. -/
noncomputable def nablaMat (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun r idx ↦ (o.tangentVec φ t idx).ofLp r

@[simp] theorem nablaMat_apply (φ : Fin m → ℝ) (t : ℝ) (r : Fin n) (idx : Fin (m + 1)) :
    o.nablaMat φ t r idx = (o.tangentVec φ t idx).ofLp r := by rfl

/-- Multi-period shift `γ(φ, k + t) = γ(φ + k • ρ, t)` for `k : ℕ`. -/
theorem γ_natCast_add (φ : Fin m → ℝ) (k : ℕ) (t : ℝ) :
    o.γ φ ((k : ℝ) + t) = o.γ (φ + (k : ℝ) • o.ρ) t := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) + t = ((k : ℝ) + t) + 1 := by push_cast; ring
    have h2 : φ + ((k + 1 : ℕ) : ℝ) • o.ρ = (φ + o.ρ) + (k : ℝ) • o.ρ := by
      ext j; simp [add_smul]; ring
    rw [h1, o.hγ_qper, ih (φ + o.ρ), h2]

/-- Joint `C¹` regularity of `o.derivTime`. -/
theorem contDiff_derivTime_uncurry : ContDiff ℝ 1 (Function.uncurry o.derivTime) := by
  have heq : Function.uncurry o.derivTime = fun z : (Fin m → ℝ) × ℝ ↦ o.T • o.f (o.γ z.1 z.2) :=
    funext fun ⟨φ, t⟩ ↦ o.derivTime_eq_smul_f φ t
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  rw [heq]
  exact ((o.hf.of_le h12).comp (o.hγ_smooth.of_le h12)).const_smul o.T

/-- Joint `C¹` regularity of `o.derivPhase i`. -/
theorem contDiff_derivPhase_uncurry (i : Fin m) :
    ContDiff ℝ 1 (Function.uncurry (o.derivPhase i)) := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by decide
  have hfd : Function.uncurry (o.derivPhase i) =
      fun z : (Fin m → ℝ) × ℝ ↦ fderiv ℝ (Function.uncurry o.γ) z (Pi.single i (1 : ℝ), 0) :=
    funext fun ⟨φ, t⟩ ↦ by
      have hmap : HasFDerivAt (fun ψ : Fin m → ℝ ↦ (ψ, t))
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) φ :=
        (hasFDerivAt_id φ).prodMk (hasFDerivAt_const t φ)
      have h0 := (o.hγ_smooth.differentiable h20 (φ, t)).hasFDerivAt.comp φ hmap
      have h1 : HasFDerivAt (fun ψ ↦ o.γ ψ t)
          ((fderiv ℝ (Function.uncurry o.γ) (φ, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ)) φ := h0
      dsimp [Function.uncurry]
      rw [o.derivPhase_def, h1.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
  rw [hfd]
  exact (o.hγ_smooth.fderiv_right (m := 1) h11).clm_apply contDiff_const

/-- `ℤ^m`-periodicity of `o.derivTime` in `φ`. -/
theorem isZPeriodic_derivTime (t : ℝ) : IsZPeriodic (fun φ ↦ o.derivTime φ t) := fun k φ ↦ by
  simp only [derivTime_eq_smul_f, o.hγ_per t k φ]

/-- `ℤ^m`-periodicity of `o.derivPhase i` in `φ`. -/
theorem isZPeriodic_derivPhase (i : Fin m) (t : ℝ) :
    IsZPeriodic (fun φ ↦ o.derivPhase i φ t) := fun k φ ↦ by
  let v : Fin m → ℝ := fun j ↦ (k j : ℝ)
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have htr : HasFDerivAt (fun ψ : Fin m → ℝ ↦ ψ + v)
      (ContinuousLinearMap.id ℝ (Fin m → ℝ)) φ :=
    ((hasFDerivAt_id φ).add (hasFDerivAt_const v φ)).congr_fderiv (add_zero _)
  have hslice : ContDiff ℝ 1 (fun ψ ↦ o.γ ψ t) :=
    (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk contDiff_const)
  have h0 := (hslice.differentiable one_ne_zero (φ + v)).hasFDerivAt.comp φ htr
  have hcomp : HasFDerivAt (fun ψ ↦ o.γ (ψ + v) t)
      ((fderiv ℝ (fun ψ ↦ o.γ ψ t) (φ + v)).comp (ContinuousLinearMap.id ℝ (Fin m → ℝ))) φ := h0
  have heq : (fun ψ ↦ o.γ (ψ + v) t) = fun ψ ↦ o.γ ψ t := funext (o.hγ_per t k)
  dsimp
  change o.derivPhase i (φ + v) t = o.derivPhase i φ t
  rw [o.derivPhase_def i φ t, ← heq, hcomp.fderiv, ContinuousLinearMap.comp_id, ← o.derivPhase_def]

/-- Quasiperiodicity `∂_t γ(φ, t + 1) = ∂_t γ(φ + ρ, t)`. -/
theorem derivTime_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.derivTime φ (t + 1) = o.derivTime (φ + o.ρ) t := by
  simp only [derivTime_eq_smul_f, o.hγ_qper φ t]

/-- Quasiperiodicity `∂_{φ_i} γ(φ, t + 1) = ∂_{φ_i} γ(φ + ρ, t)`. -/
theorem derivPhase_add_one (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    o.derivPhase i φ (t + 1) = o.derivPhase i (φ + o.ρ) t := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have htr : HasFDerivAt (fun ψ : Fin m → ℝ ↦ ψ + o.ρ)
      (ContinuousLinearMap.id ℝ (Fin m → ℝ)) φ :=
    ((hasFDerivAt_id φ).add (hasFDerivAt_const o.ρ φ)).congr_fderiv (add_zero _)
  have hslice : ContDiff ℝ 1 (fun ψ ↦ o.γ ψ t) :=
    (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk contDiff_const)
  have h0 := (hslice.differentiable one_ne_zero (φ + o.ρ)).hasFDerivAt.comp φ htr
  have hcomp : HasFDerivAt (fun ψ ↦ o.γ (ψ + o.ρ) t)
      ((fderiv ℝ (fun ψ ↦ o.γ ψ t) (φ + o.ρ)).comp (ContinuousLinearMap.id ℝ (Fin m → ℝ))) φ := h0
  have heq : (fun ψ ↦ o.γ ψ (t + 1)) = fun ψ ↦ o.γ (ψ + o.ρ) t := funext fun ψ ↦ o.hγ_qper ψ t
  rw [o.derivPhase_def, o.derivPhase_def, heq, hcomp.fderiv, ContinuousLinearMap.comp_id]

/-- Quasiperiodicity `∇(φ, t + 1) = ∇(φ + ρ, t)`. -/
theorem nablaMat_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.nablaMat φ (t + 1) = o.nablaMat (φ + o.ρ) t := by
  ext r idx
  refine Fin.cases ?_ ?_ idx
  · simp [o.derivTime_add_one]
  · intro i; simp [o.derivPhase_add_one]

/-- `ℤ^m`-periodicity of `o.nablaMat` in `φ`. -/
theorem isZPeriodic_nablaMat (t : ℝ) : IsZPeriodic (fun φ ↦ o.nablaMat φ t) := fun k φ ↦ by
  ext r idx
  refine Fin.cases ?_ ?_ idx
  · simp [o.isZPeriodic_derivTime t k φ]
  · intro i; simp [o.isZPeriodic_derivPhase i t k φ]

/-- Jacobian matrix `Df(γ(φ, t))` along the torus. -/
noncomputable def jacobianMat (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ o.f (o.γ φ t))

theorem jacobianMat_def (φ : Fin m → ℝ) (t : ℝ) :
    o.jacobianMat φ t = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ o.f (o.γ φ t)) := by rfl

@[simp] theorem toEuclideanCLM_jacobianMat (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.jacobianMat φ t) = fderiv ℝ o.f (o.γ φ t) := by
  rw [jacobianMat_def, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]

/-- Scaled variational coefficient matrix `T • Df(γ(φ, t))`. -/
noncomputable def varCoeff (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.T • o.jacobianMat φ t

theorem varCoeff_def (φ : Fin m → ℝ) (t : ℝ) :
    o.varCoeff φ t = o.T • o.jacobianMat φ t := by rfl

@[simp] theorem toEuclideanCLM_varCoeff (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t) = o.T • fderiv ℝ o.f (o.γ φ t) := by
  rw [varCoeff_def, map_smul, toEuclideanCLM_jacobianMat]

/-- Joint `C¹` regularity of `o.varCoeff`. -/
theorem contDiff_varCoeff_uncurry : ContDiff ℝ 1 (Function.uncurry o.varCoeff) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by decide
  have hj : ContDiff ℝ 1 (Function.uncurry o.jacobianMat) := by
    have heq : Function.uncurry o.jacobianMat =
        fun z : (Fin m → ℝ) × ℝ ↦ (toEuclideanCLE' n).symm (fderiv ℝ o.f (o.γ z.1 z.2)) :=
      funext fun ⟨φ, t⟩ ↦ (o.jacobianMat_def φ t).trans (coe_symm_toEuclideanCLE' _).symm
    rw [heq]
    exact (toEuclideanCLE' n).symm.contDiff.comp
      ((o.hf.fderiv_right (m := 1) h11).comp (o.hγ_smooth.of_le h12))
  have hv : Function.uncurry o.varCoeff = fun z ↦ o.T • Function.uncurry o.jacobianMat z :=
    funext fun ⟨φ, t⟩ ↦ o.varCoeff_def φ t
  rw [hv]
  exact hj.const_smul o.T

theorem continuous_varCoeff (φ : Fin m → ℝ) : Continuous (o.varCoeff φ) := by
  rw [show o.varCoeff φ = fun t ↦ Function.uncurry o.varCoeff (φ, t) from rfl]
  exact o.contDiff_varCoeff_uncurry.continuous.comp (continuous_const.prodMk continuous_id)

theorem isZPeriodic_varCoeff (t : ℝ) : IsZPeriodic (fun φ ↦ o.varCoeff φ t) := fun k φ ↦ by
  simp only [varCoeff_def, jacobianMat_def, o.hγ_per t k φ]

theorem varCoeff_natCast_add (φ : Fin m → ℝ) (k : ℕ) (t : ℝ) :
    o.varCoeff φ ((k : ℝ) + t) = o.varCoeff (φ + (k : ℝ) • o.ρ) t := by
  simp only [varCoeff_def, jacobianMat_def, o.γ_natCast_add φ k t]

/-- Variational fundamental matrix `X(φ, t)` solving `∂_t X = T Df(γ(φ, t)) X`, `X(φ, 0) = I_n`. -/
noncomputable def fundMat (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft (o.varCoeff φ) t

theorem fundMat_def (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMat φ t = TauCeti.dysonSeriesLeft (o.varCoeff φ) t := by rfl

/-- Inverse variational fundamental matrix `X^{-1}(φ, t)`. -/
noncomputable def fundMatInv (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeries (-o.varCoeff φ) t

theorem fundMatInv_def (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMatInv φ t = TauCeti.dysonSeries (-o.varCoeff φ) t := by rfl

@[simp] theorem fundMat_zero (φ : Fin m → ℝ) : o.fundMat φ 0 = 1 := by
  rw [fundMat_def, TauCeti.dysonSeriesLeft_zero]

@[simp] theorem fundMatInv_zero (φ : Fin m → ℝ) : o.fundMatInv φ 0 = 1 := by
  rw [fundMatInv_def, TauCeti.dysonSeries_zero]

@[simp] theorem fundMat_mul_inv (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMat φ t * o.fundMatInv φ t = 1 := by
  rw [fundMat_def, fundMatInv_def]
  exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (o.continuous_varCoeff φ) t

@[simp] theorem inv_mul_fundMat (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMatInv φ t * o.fundMat φ t = 1 := by
  rw [fundMatInv_def, fundMat_def]
  exact TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (o.continuous_varCoeff φ) t

theorem hasDerivAt_fundMat (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.fundMat φ) (o.varCoeff φ t * o.fundMat φ t) t := by
  rw [show o.fundMat φ = TauCeti.dysonSeriesLeft (o.varCoeff φ) from funext (o.fundMat_def φ)]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (o.continuous_varCoeff φ) t

theorem hasDerivAt_fundMatInv (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.fundMatInv φ) (-(o.fundMatInv φ t * o.varCoeff φ t)) t := by
  rw [show o.fundMatInv φ = TauCeti.dysonSeries (-o.varCoeff φ) from funext (o.fundMatInv_def φ)]
  exact (TauCeti.hasDerivAt_dysonSeries (o.continuous_varCoeff φ).neg t).congr_deriv
    (by simp [Pi.neg_apply, mul_neg])

/-- Joint `C¹` regularity of `o.fundMat` on `(Fin m → ℝ) × ℝ`. -/
theorem contDiff_fundMat_uncurry : ContDiff ℝ 1 (Function.uncurry o.fundMat) := by
  rw [show Function.uncurry o.fundMat =
      fun z : (Fin m → ℝ) × ℝ ↦ TauCeti.dysonSeriesLeft (o.varCoeff z.1) z.2 from
    funext fun ⟨φ, t⟩ ↦ o.fundMat_def φ t]
  exact contDiff_dysonSeriesLeft_uncurry o.contDiff_varCoeff_uncurry

/-- Joint `C¹` regularity of `o.fundMatInv` on `(Fin m → ℝ) × ℝ`. -/
theorem contDiff_fundMatInv_uncurry : ContDiff ℝ 1 (Function.uncurry o.fundMatInv) := by
  rw [show Function.uncurry o.fundMatInv =
      fun z : (Fin m → ℝ) × ℝ ↦ TauCeti.dysonSeries ((-o.varCoeff) z.1) z.2 from
    funext fun ⟨φ, t⟩ ↦ o.fundMatInv_def φ t]
  exact contDiff_dysonSeries_uncurry o.contDiff_varCoeff_uncurry.neg

theorem isZPeriodic_fundMat (t : ℝ) : IsZPeriodic (fun φ ↦ o.fundMat φ t) := fun k φ ↦ by
  have heq : o.varCoeff (φ + fun i ↦ (k i : ℝ)) = o.varCoeff φ :=
    funext fun s ↦ o.isZPeriodic_varCoeff s k φ
  simp only [fundMat_def, heq]

theorem isZPeriodic_fundMatInv (t : ℝ) : IsZPeriodic (fun φ ↦ o.fundMatInv φ t) := fun k φ ↦ by
  have heq : o.varCoeff (φ + fun i ↦ (k i : ℝ)) = o.varCoeff φ :=
    funext fun s ↦ o.isZPeriodic_varCoeff s k φ
  simp only [fundMatInv_def, heq]

/-- General multi-period cocycle identity `X(φ, k + t) = X(φ + k • ρ, t) * X(φ, k)` (`k : ℕ`). -/
theorem fundMat_natCast_add (φ : Fin m → ℝ) (k : ℕ) (t : ℝ) :
    o.fundMat φ ((k : ℝ) + t) = o.fundMat (φ + (k : ℝ) • o.ρ) t * o.fundMat φ k := by
  have hd : ∀ s, HasDerivAt (fun u ↦ o.fundMat φ ((k : ℝ) + u))
      (o.varCoeff (φ + (k : ℝ) • o.ρ) s * o.fundMat φ ((k : ℝ) + s)) s := fun s ↦
    ((o.hasDerivAt_fundMat φ ((k : ℝ) + s)).comp_const_add (k : ℝ) s).congr_deriv
      (by simp [o.varCoeff_natCast_add])
  have heq := TauCeti.eq_dysonSeriesLeft_mul (o.continuous_varCoeff (φ + (k : ℝ) • o.ρ)) hd t
  simpa [add_zero, fundMat_def] using heq

/-- Quasiperiodic cocycle identity `X(φ, t + 1) = X(φ + ρ, t) * X(φ, 1)`. -/
theorem fundMat_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMat φ (t + 1) = o.fundMat (φ + o.ρ) t * o.fundMat φ 1 := by
  simpa [add_comm (1 : ℝ) t, one_smul] using o.fundMat_natCast_add φ 1 t

/-- Inverse multi-period cocycle identity
`X^{-1}(φ, k + t) = X^{-1}(φ, k) * X^{-1}(φ + k • ρ, t)` (`k : ℕ`). -/
theorem fundMatInv_natCast_add (φ : Fin m → ℝ) (k : ℕ) (t : ℝ) :
    o.fundMatInv φ ((k : ℝ) + t) = o.fundMatInv φ k * o.fundMatInv (φ + (k : ℝ) • o.ρ) t := by
  have h1 : (o.fundMatInv φ k * o.fundMatInv (φ + (k : ℝ) • o.ρ) t) *
      o.fundMat φ ((k : ℝ) + t) = 1 := by
    rw [o.fundMat_natCast_add, mul_assoc, ← mul_assoc (o.fundMatInv (φ + (k : ℝ) • o.ρ) t),
      o.inv_mul_fundMat, one_mul, o.inv_mul_fundMat]
  rw [← one_mul (o.fundMatInv φ ((k : ℝ) + t)), ← h1, mul_assoc, o.fundMat_mul_inv, mul_one]

/-- Inverse quasiperiodic cocycle identity
`X^{-1}(φ, t + 1) = X^{-1}(φ, 1) * X^{-1}(φ + ρ, t)`. -/
theorem fundMatInv_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMatInv φ (t + 1) = o.fundMatInv φ 1 * o.fundMatInv (φ + o.ρ) t := by
  simpa [add_comm (1 : ℝ) t, one_smul] using o.fundMatInv_natCast_add φ 1 t

/-- Conservation law `X^{-1}(φ, t) ∂_t γ(φ, t) = ∂_t γ(φ, 0)`. -/
theorem toEuclideanCLM_fundMatInv_derivTime (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t) (o.derivTime φ t) = o.derivTime φ 0 := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hdf : ∀ s, HasDerivAt (o.derivTime φ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ s) (o.derivTime φ s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ o.T • o.f (o.γ φ u))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ s) (o.derivTime φ s)) s :=
      (((o.hf.differentiable h20 (o.γ φ s)).hasFDerivAt.comp_hasDerivAt s
        (o.hγ_ode φ s)).const_smul o.T).congr_deriv
        (by rw [toEuclideanCLM_varCoeff, smul_apply, ← o.derivTime_eq_smul_f φ s])
    rwa [← funext (o.derivTime_eq_smul_f φ)] at h1
  have hd : ∀ s, HasDerivAt
      (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ u) (o.derivTime φ u)) 0 s :=
    fun s ↦ (hasDerivAt_toEuclideanCLM_apply (o.hasDerivAt_fundMatInv φ s) (hdf s)).congr_deriv
      (by simp [map_neg, map_mul])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa using hconst

/-- Symmetry of mixed partials `∂_t (∂_{φ_i} γ(φ, t)) = T Df(γ(φ, t)) ∂_{φ_i} γ(φ, t)`. -/
theorem hasDerivAt_derivPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.derivPhase i φ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t) (o.derivPhase i φ t)) t := by
  let G : (Fin m → ℝ) × ℝ → EuclideanSpace ℝ (Fin n) := Function.uncurry o.γ
  have hG2 : ContDiff ℝ 2 G := o.hγ_smooth
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by decide
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G) := hG2.fderiv_right (m := 1) h11
  let e : Fin m → ℝ := Pi.single i (1 : ℝ)
  let v₁ : (Fin m → ℝ) × ℝ := (e, 0)
  let v₂ : (Fin m → ℝ) × ℝ := (0, 1)
  have hp0 : φ + (0 : ℝ) • e = φ := by simp
  have hslice_eq : ∀ s, o.derivPhase i φ s = fderiv ℝ G (φ, s) v₁ := fun s ↦ by
    have hmap : HasFDerivAt (fun ψ : Fin m → ℝ ↦ (ψ, s))
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) φ :=
      (hasFDerivAt_id φ).prodMk (hasFDerivAt_const s φ)
    have h0 := (hG2.differentiable h20 (φ, s)).hasFDerivAt.comp φ hmap
    have hinl : HasFDerivAt (fun ψ ↦ o.γ ψ s)
        ((fderiv ℝ G (φ, s)).comp (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ)) φ := h0
    rw [o.derivPhase_def, hinl.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have htime_eq : ∀ ψ, o.T • o.f (o.γ ψ t) = fderiv ℝ G (ψ, t) v₂ := fun ψ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (ψ, u)) v₂ t :=
      HasDerivAt.prodMk (hasDerivAt_const t ψ) (hasDerivAt_id t)
    have hcomp := (hG2.differentiable h20 (ψ, t)).hasFDerivAt.comp_hasDerivAt t hlin
    exact (o.hγ_ode ψ t).unique hcomp
  have hd1 : HasDerivAt (fun s ↦ fderiv ℝ G (φ, s) v₁)
      (fderiv ℝ (fderiv ℝ G) (φ, t) v₂ v₁) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (φ, s)) v₂ t :=
      HasDerivAt.prodMk (hasDerivAt_const t φ) (hasDerivAt_id t)
    exact (((hG1.differentiable one_ne_zero (φ, t)).hasFDerivAt.comp_hasDerivAt t hlin).clm_apply
      (hasDerivAt_const t v₁)).congr_deriv (by simp)
  have hlin1 : HasDerivAt (fun r : ℝ ↦ φ + r • e) e 0 := by
    have hsm : HasDerivAt (fun r : ℝ ↦ r • e) ((1 : ℝ) • e) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const e
    exact ((hasDerivAt_const (0 : ℝ) φ).add hsm).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ G (φ + r • e, t) v₂)
      (fderiv ℝ (fderiv ℝ G) (φ, t) v₁ v₂) 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (φ + r • e, t)) v₁ 0 :=
      HasDerivAt.prodMk hlin1 (hasDerivAt_const (0 : ℝ) t)
    have hf0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (φ, t)) (φ + (0 : ℝ) • e, t) := by
      rw [hp0]
      exact (hG1.differentiable one_ne_zero (φ, t)).hasFDerivAt
    exact ((hf0.comp_hasDerivAt 0 hlin).clm_apply (hasDerivAt_const (0 : ℝ) v₂)).congr_deriv
      (by simp)
  have hd2' : HasDerivAt (fun r : ℝ ↦ o.T • o.f (o.γ (φ + r • e) t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t) (o.derivPhase i φ t)) 0 := by
    have hγr : HasDerivAt (fun r : ℝ ↦ o.γ (φ + r • e) t) (o.derivPhase i φ t) 0 := by
      have hmap : HasFDerivAt (fun ψ : Fin m → ℝ ↦ (ψ, t))
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) φ :=
        (hasFDerivAt_id φ).prodMk (hasFDerivAt_const t φ)
      have h0 := (hG2.differentiable h20 (φ, t)).hasFDerivAt.comp φ hmap
      have hslice : HasFDerivAt (fun ψ ↦ o.γ ψ t)
          ((fderiv ℝ G (φ, t)).comp (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ))
          (φ + (0 : ℝ) • e) := by
        rw [hp0]
        exact h0
      refine (hslice.comp_hasDerivAt 0 hlin1).congr_deriv ?_
      rw [hslice_eq t, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hf_γ : HasFDerivAt o.f (fderiv ℝ o.f (o.γ φ t)) (o.γ (φ + (0 : ℝ) • e) t) := by
      rw [hp0]
      exact (o.hf.differentiable h20 (o.γ φ t)).hasFDerivAt
    exact ((hf_γ.comp_hasDerivAt 0 hγr).const_smul o.T).congr_deriv
      (by rw [toEuclideanCLM_varCoeff, smul_apply])
  have hsymm : fderiv ℝ (fderiv ℝ G) (φ, t) v₂ v₁ = fderiv ℝ (fderiv ℝ G) (φ, t) v₁ v₂ :=
    (hG2.contDiffAt.isSymmSndFDerivAt (by simp)).eq v₂ v₁
  have heq_deriv : fderiv ℝ (fderiv ℝ G) (φ, t) v₁ v₂ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t) (o.derivPhase i φ t) := by
    refine hd2.unique ?_
    simpa only [← htime_eq] using hd2'
  have hres := hd1.congr_deriv (hsymm.trans heq_deriv)
  rwa [← funext hslice_eq] at hres

/-- Conservation law `X^{-1}(φ, t) ∂_{φ_i} γ(φ, t) = ∂_{φ_i} γ(φ, 0)`. -/
theorem toEuclideanCLM_fundMatInv_derivPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t) (o.derivPhase i φ t) =
      o.derivPhase i φ 0 := by
  have hd : ∀ s, HasDerivAt
      (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ u) (o.derivPhase i φ u)) 0 s :=
    fun s ↦ (hasDerivAt_toEuclideanCLM_apply (o.hasDerivAt_fundMatInv φ s)
      (o.hasDerivAt_derivPhase i φ s)).congr_deriv (by simp [map_neg, map_mul])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa using hconst

/-- Forward tangent propagation `X(φ, t) ∂_t γ(φ, 0) = ∂_t γ(φ, t)`. -/
theorem toEuclideanCLM_fundMat_derivTime (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ t) (o.derivTime φ 0) = o.derivTime φ t := by
  rw [← o.toEuclideanCLM_fundMatInv_derivTime φ t, ← mul_apply_eq_comp, ← map_mul,
    o.fundMat_mul_inv, map_one, one_apply_eq_self]

/-- Forward phase-tangent propagation `X(φ, t) ∂_{φ_i} γ(φ, 0) = ∂_{φ_i} γ(φ, t)`. -/
theorem toEuclideanCLM_fundMat_derivPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ t) (o.derivPhase i φ 0) = o.derivPhase i φ t := by
  rw [← o.toEuclideanCLM_fundMatInv_derivPhase i φ t, ← mul_apply_eq_comp, ← map_mul,
    o.fundMat_mul_inv, map_one, one_apply_eq_self]

/-- Unified conservation law `X^{-1}(φ, t) ∇(φ, t) = ∇(φ, 0)`. -/
theorem fundMatInv_mul_nablaMat (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMatInv φ t * o.nablaMat φ t = o.nablaMat φ 0 := by
  ext r idx
  have hcol : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t) (o.tangentVec φ t idx) =
      o.tangentVec φ 0 idx := by
    refine Fin.cases ?_ ?_ idx
    · exact o.toEuclideanCLM_fundMatInv_derivTime φ t
    · intro i; exact o.toEuclideanCLM_fundMatInv_derivPhase i φ t
  have hlp := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp r) hcol
  simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hlp

/-- Unified forward propagation `X(φ, t) ∇(φ, 0) = ∇(φ, t)`. -/
theorem fundMat_mul_nablaMat_zero (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMat φ t * o.nablaMat φ 0 = o.nablaMat φ t := by
  rw [← o.fundMatInv_mul_nablaMat φ t, ← Matrix.mul_assoc, o.fundMat_mul_inv, Matrix.one_mul]

/-- Linear independence of `o.tangentVec φ t` at every `(φ, t)`. -/
theorem linearIndependent_tangentVec (φ : Fin m → ℝ) (t : ℝ) :
    LinearIndependent ℝ (o.tangentVec φ t) := by
  have h0 : LinearIndependent ℝ (o.tangentVec φ 0) := o.hγ_indep φ
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hinv := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)) hc
  rw [map_sum, map_zero] at hinv
  have hsum : (∑ idx : Fin (m + 1), c idx • o.tangentVec φ 0 idx) = 0 := by
    refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans hinv
    rw [map_smul]
    refine congrArg (c idx • ·) ?_
    refine Fin.cases ?_ ?_ idx
    · exact (o.toEuclideanCLM_fundMatInv_derivTime φ t).symm
    · intro i; exact (o.toEuclideanCLM_fundMatInv_derivPhase i φ t).symm
  exact Fintype.linearIndependent_iff.mp h0 c hsum

/-- Left-injectivity of `o.nablaMat φ t`: `∇(φ, t) *ᵥ c = 0 ↔ c = 0`. -/
@[simp] theorem nablaMat_mulVec_eq_zero_iff (φ : Fin m → ℝ) (t : ℝ) (c : Fin (m + 1) → ℝ) :
    o.nablaMat φ t *ᵥ c = 0 ↔ c = 0 := by
  constructor
  · intro hc
    have hsum : ∑ idx : Fin (m + 1), c idx • o.tangentVec φ t idx = 0 := by
      ext r
      have hr := congrFun hc r
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hr
    exact funext (Fintype.linearIndependent_iff.mp (o.linearIndependent_tangentVec φ t) c hsum)
  · rintro rfl; simp

/-- Left-cancellation of `o.nablaMat φ t` on matrices `M₁, M₂ : Matrix (Fin (m + 1)) α ℝ`. -/
theorem eq_of_nablaMat_mul {α : Type*} (φ : Fin m → ℝ) (t : ℝ)
    {M₁ M₂ : Matrix (Fin (m + 1)) α ℝ} (h : o.nablaMat φ t * M₁ = o.nablaMat φ t * M₂) :
    M₁ = M₂ := by
  ext idx a
  have hcol : o.nablaMat φ t *ᵥ (fun j ↦ (M₁ - M₂) j a) = 0 := by
    ext r
    have hr := congrArg (fun M ↦ M r a) (sub_eq_zero.mpr h)
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, mul_sub,
      Finset.sum_sub_distrib] using hr
  have hzero := (o.nablaMat_mulVec_eq_zero_iff φ t _).mp hcol
  exact sub_eq_zero.mp (congrFun hzero idx)

/-- Initial shift-defect operator `Γ_0[δ](φ) = X(φ - ρ, 1) δ(φ - ρ) - δ(φ)`. -/
noncomputable def gammaZeroOp (δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat (φ - o.ρ) 1) (δ (φ - o.ρ)) - δ φ

theorem gammaZeroOp_def (δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    o.gammaZeroOp δ φ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat (φ - o.ρ) 1) (δ (φ - o.ρ)) - δ φ := by rfl

/-- Time-`t` shift-defect operator `Γ_t[δ](φ) = X(φ, t) Γ_0[X^{-1}(·, t) δ(·)](φ)`. -/
noncomputable def gammaTimeOp (t : ℝ) (δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n))
    (φ : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ t)
    (o.gammaZeroOp (fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv ψ t) (δ ψ)) φ)

theorem gammaTimeOp_def (t : ℝ) (δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    o.gammaTimeOp t δ φ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ t)
        (o.gammaZeroOp (fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv ψ t) (δ ψ)) φ) := by
  rfl

/-- Right-nullvector identity `Γ_0[∂_t γ(·, 0)] = 0`. -/
@[simp] theorem gammaZeroOp_derivTime (φ : Fin m → ℝ) :
    o.gammaZeroOp (fun ψ ↦ o.derivTime ψ 0) φ = 0 := by
  rw [gammaZeroOp_def, o.toEuclideanCLM_fundMat_derivTime, show (1 : ℝ) = 0 + 1 by ring,
    o.derivTime_add_one, sub_add_cancel, sub_self]

/-- Right-nullvector identity `Γ_0[∂_{φ_i} γ(·, 0)] = 0`. -/
@[simp] theorem gammaZeroOp_derivPhase (i : Fin m) (φ : Fin m → ℝ) :
    o.gammaZeroOp (fun ψ ↦ o.derivPhase i ψ 0) φ = 0 := by
  rw [gammaZeroOp_def, o.toEuclideanCLM_fundMat_derivPhase, show (1 : ℝ) = 0 + 1 by ring,
    o.derivPhase_add_one, sub_add_cancel, sub_self]

/-- Right-nullvector identity `Γ_t[∂_t γ(·, t)] = 0`. -/
@[simp] theorem gammaTimeOp_derivTime (t : ℝ) (φ : Fin m → ℝ) :
    o.gammaTimeOp t (fun ψ ↦ o.derivTime ψ t) φ = 0 := by
  rw [gammaTimeOp_def]
  simp only [o.toEuclideanCLM_fundMatInv_derivTime, o.gammaZeroOp_derivTime, map_zero]

/-- Right-nullvector identity `Γ_t[∂_{φ_i} γ(·, t)] = 0`. -/
@[simp] theorem gammaTimeOp_derivPhase (i : Fin m) (t : ℝ) (φ : Fin m → ℝ) :
    o.gammaTimeOp t (fun ψ ↦ o.derivPhase i ψ t) φ = 0 := by
  rw [gammaTimeOp_def]
  simp only [o.toEuclideanCLM_fundMatInv_derivPhase, o.gammaZeroOp_derivPhase, map_zero]

end QuasiperiodicTorus

/-! ### Part 2: Normally Hyperbolic Tori, Projections, and Adjoint Matrices -/

/-- Initial projection matrix `I_n - ∂_t γ(φ, 0) w_t(φ)ᵀ - ∑ i, ∂_{φ_i} γ(φ, 0) w_{φ_i}(φ)ᵀ`
associated to a `QuasiperiodicTorus` and covector fields `wTime`, `wPhase`. -/
noncomputable def torusProjZeroMat {n m : ℕ} (o : QuasiperiodicTorus n m)
    (wTime : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n))
    (wPhase : Fin m → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - o.nablaMat φ 0 *
    (Matrix.of fun r (idx : Fin (m + 1)) ↦
      (Fin.cases (motive := fun _ ↦ EuclideanSpace ℝ (Fin n))
        (wTime φ) (fun i ↦ wPhase i φ) idx).ofLp r)ᵀ

/-- Explicit matrix formula for `torusProjZeroMat`. -/
theorem torusProjZeroMat_def {n m : ℕ} (o : QuasiperiodicTorus n m)
    (wTime : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n))
    (wPhase : Fin m → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    torusProjZeroMat o wTime wPhase φ =
      1 - o.nablaMat φ 0 *
        (Matrix.of fun r (idx : Fin (m + 1)) ↦
          (Fin.cases (motive := fun _ ↦ EuclideanSpace ℝ (Fin n))
            (wTime φ) (fun i ↦ wPhase i φ) idx).ofLp r)ᵀ := by rfl

/-- A normally hyperbolic quasiperiodic invariant torus equipped with `C¹` `ℤ^m`-periodic covector
fields `wTime` and `wPhase` defining an idempotent quasiperiodic projection family `proj` such that
`gammaZeroOp` restricts to a bijection on continuous `ℤ^m`-periodic transversal sections. -/
@[ext] structure NormallyHyperbolicTorus (n m : ℕ) extends QuasiperiodicTorus n m where
  /-- Time covector field `w_t(φ)`. -/
  wTime : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)
  /-- Phase covector fields `w_{φ_i}(φ)` (`i : Fin m`). -/
  wPhase : Fin m → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)
  /-- `C¹` regularity of `wTime`. -/
  hwTime_smooth : ContDiff ℝ 1 wTime
  /-- `C¹` regularity of each `wPhase i`. -/
  hwPhase_smooth : ∀ i, ContDiff ℝ 1 (wPhase i)
  /-- `ℤ^m`-periodicity of `wTime`. -/
  hwTime_per : IsZPeriodic wTime
  /-- `ℤ^m`-periodicity of each `wPhase i`. -/
  hwPhase_per : ∀ i, IsZPeriodic (wPhase i)
  /-- Pointwise idempotence `Q(φ, 0)^2 = Q(φ, 0)`. -/
  projZero_idemp : ∀ φ,
    torusProjZeroMat toQuasiperiodicTorus wTime wPhase φ *
      torusProjZeroMat toQuasiperiodicTorus wTime wPhase φ =
      torusProjZeroMat toQuasiperiodicTorus wTime wPhase φ
  /-- Quasiperiodicity `Q(φ, 1) = Q(φ + ρ, 0)`. -/
  proj_qper : ∀ φ,
    toQuasiperiodicTorus.fundMat φ 1 *
      torusProjZeroMat toQuasiperiodicTorus wTime wPhase φ *
      toQuasiperiodicTorus.fundMatInv φ 1 =
      torusProjZeroMat toQuasiperiodicTorus wTime wPhase (φ + ρ)
  /-- Bijectivity of `Γ_0` on continuous `ℤ^m`-periodic transversal sections. -/
  gammaZeroOp_bijOn : Set.BijOn toQuasiperiodicTorus.gammaZeroOp
    {v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) | Continuous v ∧ IsZPeriodic v ∧
      ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (torusProjZeroMat toQuasiperiodicTorus wTime wPhase φ) (v φ) = v φ}
    {v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) | Continuous v ∧ IsZPeriodic v ∧
      ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (torusProjZeroMat toQuasiperiodicTorus wTime wPhase φ) (v φ) = v φ}

namespace NormallyHyperbolicTorus

variable {n m : ℕ} (o : NormallyHyperbolicTorus n m)

/-- Indexed `(m + 1)`-tuple of initial covector fields `(w_t(φ), w_{φ_1}(φ), …, w_{φ_m}(φ))`. -/
noncomputable def covecZero (φ : Fin m → ℝ) (idx : Fin (m + 1)) : EuclideanSpace ℝ (Fin n) :=
  Fin.cases (o.wTime φ) (fun i ↦ o.wPhase i φ) idx

@[simp] theorem covecZero_zero (φ : Fin m → ℝ) : o.covecZero φ 0 = o.wTime φ := by rfl

@[simp] theorem covecZero_succ (φ : Fin m → ℝ) (i : Fin m) :
    o.covecZero φ i.succ = o.wPhase i φ := by rfl

/-- Initial covector matrix `Ω(φ) = (w_t(φ)  w_{φ_1}(φ) … w_{φ_m}(φ)) ∈ ℝ^{n × (m+1)}`. -/
noncomputable def omegaMat (φ : Fin m → ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun r idx ↦ (o.covecZero φ idx).ofLp r

@[simp] theorem omegaMat_apply (φ : Fin m → ℝ) (r : Fin n) (idx : Fin (m + 1)) :
    o.omegaMat φ r idx = (o.covecZero φ idx).ofLp r := by rfl

/-- Initial projection matrix `Q(φ, 0) = I_n - ∇(φ, 0) Ω(φ)ᵀ`. -/
noncomputable def projZero (φ : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  torusProjZeroMat o.toQuasiperiodicTorus o.wTime o.wPhase φ

theorem projZero_def (φ : Fin m → ℝ) :
    o.projZero φ = 1 - o.nablaMat φ 0 * (o.omegaMat φ)ᵀ := by
  unfold projZero torusProjZeroMat omegaMat covecZero
  rfl

/-- Outer-product sum decomposition
`Q(φ, 0) = I_n - ∂_t γ(φ, 0) w_t(φ)ᵀ - ∑ i, ∂_{φ_i} γ(φ, 0) w_{φ_i}(φ)ᵀ`. -/
theorem projZero_eq_sub_sum (φ : Fin m → ℝ) :
    o.projZero φ =
      1 - Matrix.vecMulVec (o.derivTime φ 0).ofLp (o.wTime φ).ofLp -
        ∑ i : Fin m, Matrix.vecMulVec (o.derivPhase i φ 0).ofLp (o.wPhase i φ).ofLp := by
  ext r s
  rw [projZero_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, sub_sub]

/-- State-space projection family `Q(φ, t) = X(φ, t) Q(φ, 0) X^{-1}(φ, t)`. -/
noncomputable def proj (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.fundMat φ t * o.projZero φ * o.fundMatInv φ t

theorem proj_def (φ : Fin m → ℝ) (t : ℝ) :
    o.proj φ t = o.fundMat φ t * o.projZero φ * o.fundMatInv φ t := by rfl

@[simp] theorem proj_at_zero (φ : Fin m → ℝ) : o.proj φ 0 = o.projZero φ := by
  simp [proj_def]

@[simp] theorem projZero_mul_self (φ : Fin m → ℝ) :
    o.projZero φ * o.projZero φ = o.projZero φ :=
  o.projZero_idemp φ

@[simp] theorem proj_mul_self (φ : Fin m → ℝ) (t : ℝ) :
    o.proj φ t * o.proj φ t = o.proj φ t := by
  calc
    o.proj φ t * o.proj φ t
        = o.fundMat φ t * o.projZero φ * (o.fundMatInv φ t * o.fundMat φ t) *
            o.projZero φ * o.fundMatInv φ t := by simp only [proj_def, mul_assoc]
    _ = o.proj φ t := by
          rw [o.inv_mul_fundMat, mul_one, mul_assoc (o.fundMat φ t), o.projZero_mul_self,
            ← proj_def]

theorem fundMat_mul_projZero (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMat φ t * o.projZero φ = o.proj φ t * o.fundMat φ t := by
  rw [proj_def, mul_assoc, o.inv_mul_fundMat, mul_one]

theorem fundMatInv_mul_proj (φ : Fin m → ℝ) (t : ℝ) :
    o.fundMatInv φ t * o.proj φ t = o.projZero φ * o.fundMatInv φ t := by
  rw [proj_def, ← mul_assoc, ← mul_assoc, o.inv_mul_fundMat, one_mul]

/-- Quasiperiodicity `Q(φ, t + 1) = Q(φ + ρ, t)` for all `(φ, t)`. -/
theorem proj_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.proj φ (t + 1) = o.proj (φ + o.ρ) t := by
  have h1 : o.fundMat φ 1 * o.projZero φ * o.fundMatInv φ 1 = o.projZero (φ + o.ρ) :=
    o.proj_qper φ
  calc
    o.proj φ (t + 1)
        = (o.fundMat (φ + o.ρ) t * o.fundMat φ 1) * o.projZero φ *
            (o.fundMatInv φ 1 * o.fundMatInv (φ + o.ρ) t) := by
          rw [proj_def, o.fundMat_add_one, o.fundMatInv_add_one]
    _ = o.fundMat (φ + o.ρ) t *
          (o.fundMat φ 1 * o.projZero φ * o.fundMatInv φ 1) *
          o.fundMatInv (φ + o.ρ) t := by simp only [mul_assoc]
    _ = o.proj (φ + o.ρ) t := by rw [h1, ← proj_def]

/-- Multi-period quasiperiodicity `Q(φ, k + t) = Q(φ + k • ρ, t)` (`k : ℕ`). -/
theorem proj_natCast_add (φ : Fin m → ℝ) (k : ℕ) (t : ℝ) :
    o.proj φ ((k : ℝ) + t) = o.proj (φ + (k : ℝ) • o.ρ) t := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) + t = ((k : ℝ) + t) + 1 := by push_cast; ring
    have h2 : φ + ((k + 1 : ℕ) : ℝ) • o.ρ = (φ + o.ρ) + (k : ℝ) • o.ρ := by
      ext j; simp [add_smul]; ring
    rw [h1, o.proj_add_one, ih (φ + o.ρ), h2]

/-- `C¹` regularity of `o.omegaMat`. -/
theorem contDiff_omegaMat : ContDiff ℝ 1 o.omegaMat := by
  refine contDiff_matrix_iff.mpr fun r idx ↦ ?_
  refine Fin.cases ?_ ?_ idx
  · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).contDiff).comp o.hwTime_smooth
  · intro i
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).contDiff).comp (o.hwPhase_smooth i)

/-- `C¹` regularity of `o.projZero`. -/
theorem contDiff_projZero : ContDiff ℝ 1 o.projZero := by
  have hnabla : ContDiff ℝ 1 (fun φ ↦ o.nablaMat φ 0) := by
    refine contDiff_matrix_iff.mpr fun r idx ↦ ?_
    refine Fin.cases ?_ ?_ idx
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).contDiff).comp
        (o.contDiff_derivTime_uncurry.comp (contDiff_id.prodMk contDiff_const))
    · intro i
      exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).contDiff).comp
        ((o.contDiff_derivPhase_uncurry i).comp (contDiff_id.prodMk contDiff_const))
  have homegaT : ContDiff ℝ 1 (fun φ ↦ (o.omegaMat φ)ᵀ) :=
    contDiff_matrix_iff.mpr fun idx r ↦ contDiff_matrix_iff.mp o.contDiff_omegaMat r idx
  rw [funext o.projZero_def]
  exact contDiff_const.sub (contDiff_matrix_mul hnabla homegaT)

/-- Joint `C¹` regularity of `o.proj` on `(Fin m → ℝ) × ℝ`. -/
theorem contDiff_proj_uncurry : ContDiff ℝ 1 (Function.uncurry o.proj) := by
  have heq : Function.uncurry o.proj =
      fun z : (Fin m → ℝ) × ℝ ↦ o.fundMat z.1 z.2 * o.projZero z.1 * o.fundMatInv z.1 z.2 :=
    funext fun ⟨φ, t⟩ ↦ o.proj_def φ t
  rw [heq]
  exact contDiff_matrix_mul
    (contDiff_matrix_mul o.contDiff_fundMat_uncurry (o.contDiff_projZero.comp contDiff_fst))
    o.contDiff_fundMatInv_uncurry

/-- `ℤ^m`-periodicity of `o.omegaMat`. -/
theorem isZPeriodic_omegaMat : IsZPeriodic o.omegaMat := fun k φ ↦ by
  ext r idx
  refine Fin.cases ?_ ?_ idx
  · simp [o.hwTime_per k φ]
  · intro i; simp [o.hwPhase_per i k φ]

/-- `ℤ^m`-periodicity of `o.projZero`. -/
theorem isZPeriodic_projZero : IsZPeriodic o.projZero := fun k φ ↦ by
  simp only [projZero_def, o.isZPeriodic_nablaMat 0 k φ, o.isZPeriodic_omegaMat k φ]

/-- `ℤ^m`-periodicity of `o.proj · t` for every `t`. -/
theorem isZPeriodic_proj (t : ℝ) : IsZPeriodic (fun φ ↦ o.proj φ t) := fun k φ ↦ by
  simp only [proj_def, o.isZPeriodic_fundMat t k φ, o.isZPeriodic_projZero k φ,
    o.isZPeriodic_fundMatInv t k φ]

/-- Space of continuous `ℤ^m`-periodic sections fixed by `Q(φ, 0)`. -/
def transversalSections : Set ((Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  {v | Continuous v ∧ IsZPeriodic v ∧
    ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) (v φ) = v φ}

/-- Equivalence between `o.transversalSections` and projections `φ ↦ Q(φ, 0) δ(φ)` of continuous
`ℤ^m`-periodic sections `δ`. -/
theorem mem_transversalSections_iff (v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) :
    v ∈ o.transversalSections ↔
      ∃ δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n),
        Continuous δ ∧ IsZPeriodic δ ∧
          v = fun φ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) (δ φ) := by
  constructor
  · rintro ⟨hv_cont, hv_per, hv_fix⟩
    exact ⟨v, hv_cont, hv_per, funext fun φ ↦ (hv_fix φ).symm⟩
  · rintro ⟨δ, hδ_cont, hδ_per, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (((toEuclideanCLE' n).continuous.comp o.contDiff_projZero.continuous).clm_apply
        hδ_cont)
    · intro k φ
      dsimp
      rw [o.isZPeriodic_projZero k φ, hδ_per k φ]
    · intro φ
      dsimp
      rw [← mul_apply_eq_comp, ← map_mul, o.projZero_mul_self]

/-- Bijectivity of `o.gammaZeroOp` on `o.transversalSections`. -/
theorem gammaZeroOp_bijOn_transversalSections :
    Set.BijOn o.gammaZeroOp o.transversalSections o.transversalSections :=
  o.gammaZeroOp_bijOn

/-- Time adjoint trajectory `λ_t(φ, t) = (X^{-1}(φ, t))ᵀ w_t(φ)`. -/
noncomputable def adjointTime (φ : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)ᵀ (o.wTime φ)

theorem adjointTime_def (φ : Fin m → ℝ) (t : ℝ) :
    o.adjointTime φ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)ᵀ (o.wTime φ) := by rfl

/-- Phase adjoint trajectory `λ_{φ_i}(φ, t) = (X^{-1}(φ, t))ᵀ w_{φ_i}(φ)`. -/
noncomputable def adjointPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)ᵀ (o.wPhase i φ)

theorem adjointPhase_def (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    o.adjointPhase i φ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)ᵀ (o.wPhase i φ) := by
  rfl

/-- Adjoint matrix `Λ(φ, t) = (λ_t(φ, t)  λ_{φ_1}(φ, t) … λ_{φ_m}(φ, t)) = (X^{-1}(φ, t))ᵀ Ω(φ)`. -/
noncomputable def lambdaMat (φ : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  (o.fundMatInv φ t)ᵀ * o.omegaMat φ

theorem lambdaMat_def (φ : Fin m → ℝ) (t : ℝ) :
    o.lambdaMat φ t = (o.fundMatInv φ t)ᵀ * o.omegaMat φ := by rfl

@[simp] theorem lambdaMat_at_zero (φ : Fin m → ℝ) : o.lambdaMat φ 0 = o.omegaMat φ := by
  simp [lambdaMat_def]

/-- Column `0` of `o.lambdaMat φ t` equals `(o.adjointTime φ t).ofLp`. -/
theorem lambdaMat_col_zero (φ : Fin m → ℝ) (t : ℝ) (r : Fin n) :
    o.lambdaMat φ t r 0 = (o.adjointTime φ t).ofLp r := by
  simp [lambdaMat_def, adjointTime_def, Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]

/-- Column `i.succ` of `o.lambdaMat φ t` equals `(o.adjointPhase i φ t).ofLp`. -/
theorem lambdaMat_col_succ (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) (r : Fin n) :
    o.lambdaMat φ t r i.succ = (o.adjointPhase i φ t).ofLp r := by
  simp [lambdaMat_def, adjointPhase_def, Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]

/-- Joint `C¹` regularity of `o.adjointTime`. -/
theorem contDiff_adjointTime_uncurry : ContDiff ℝ 1 (Function.uncurry o.adjointTime) := by
  have heq : Function.uncurry o.adjointTime =
      fun z : (Fin m → ℝ) × ℝ ↦
        toEuclideanCLE' n (transposeCLE' n (o.fundMatInv z.1 z.2)) (o.wTime z.1) :=
    funext fun ⟨φ, t⟩ ↦ o.adjointTime_def φ t
  rw [heq]
  exact ((toEuclideanCLE' n).contDiff.comp
    ((transposeCLE' n).contDiff.comp o.contDiff_fundMatInv_uncurry)).clm_apply
    (o.hwTime_smooth.comp contDiff_fst)

/-- Joint `C¹` regularity of `o.adjointPhase i`. -/
theorem contDiff_adjointPhase_uncurry (i : Fin m) :
    ContDiff ℝ 1 (Function.uncurry (o.adjointPhase i)) := by
  have heq : Function.uncurry (o.adjointPhase i) =
      fun z : (Fin m → ℝ) × ℝ ↦
        toEuclideanCLE' n (transposeCLE' n (o.fundMatInv z.1 z.2)) (o.wPhase i z.1) :=
    funext fun ⟨φ, t⟩ ↦ o.adjointPhase_def i φ t
  rw [heq]
  exact ((toEuclideanCLE' n).contDiff.comp
    ((transposeCLE' n).contDiff.comp o.contDiff_fundMatInv_uncurry)).clm_apply
    ((o.hwPhase_smooth i).comp contDiff_fst)

/-- Joint `C¹` regularity of `o.lambdaMat`. -/
theorem contDiff_lambdaMat_uncurry : ContDiff ℝ 1 (Function.uncurry o.lambdaMat) := by
  have heq : Function.uncurry o.lambdaMat =
      fun z : (Fin m → ℝ) × ℝ ↦ transposeCLE' n (o.fundMatInv z.1 z.2) * o.omegaMat z.1 :=
    funext fun ⟨φ, t⟩ ↦ o.lambdaMat_def φ t
  rw [heq]
  exact contDiff_matrix_mul ((transposeCLE' n).contDiff.comp o.contDiff_fundMatInv_uncurry)
    (o.contDiff_omegaMat.comp contDiff_fst)

end NormallyHyperbolicTorus

end Papers.arxiv_2404_13429
