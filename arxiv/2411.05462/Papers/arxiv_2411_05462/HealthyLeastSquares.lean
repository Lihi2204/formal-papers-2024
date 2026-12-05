module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2411_05462.HealthyState
public import Papers.arxiv_2411_05462.ModalODE
public import Papers.arxiv_2411_05462.Model
public import Papers.arxiv_2411_05462.Strategic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Healthy-State Initial-Condition Least-Squares Functional and Gradient System

This module formalizes Section 6.1 (least-squares initial-condition identification problem and
normal-equation gradient system `∇J(Y) = M Y + b`) and Appendix D (explicit partial derivatives
and block-matrix structure of `M` and `b`) of Jean-Guy Caputo and Adel Hamdi, *"Tracking
disturbances in transmission networks"* (`arXiv:2411.05462v1`), under standard Lean axioms.

## Main declarations

* `twoBlockEquiv`, `twoBlockEquiv_inl`, `twoBlockEquiv_inr`, `sum_twoBlockEquiv`,
  `basisModeTime`, `basisModeVec`.
* `initialCondLeastSquares`, `initialCondLeastSquares_eq_flat`, `initialCondLeastSquares_eq_state`.
* `initialCondGradMatrix`, `initialCondGradMatrix_inl_inl`, `initialCondGradMatrix_inl_inr`,
  `initialCondGradMatrix_inr_inl`, `initialCondGradMatrix_inr_inr`,
  `initialCondGradMatrix_eq_sum_integral`, `initialCondGradRhs`, `initialCondGradRhs_inl`,
  `initialCondGradRhs_inr`, `initialCondGradRhs_eq_sum_integral`.
* `isSymm_initialCondGradMatrix`, `isHermitian_initialCondGradMatrix`,
  `dotProduct_initialCondGradMatrix_mulVec`, `posSemidef_initialCondGradMatrix`,
  `posDef_initialCondGradMatrix_of_isStrategic`, `isUnit_initialCondGradMatrix_of_isStrategic`.
* `initialCondLeastSquares_eq_quadratic`, `dotProductCLM`, `hasFDerivAt_initialCondLeastSquares`,
  `fderiv_initialCondLeastSquares_apply`, `fderiv_initialCondLeastSquares_single`,
  `partialDeriv_initialCondLeastSquares_inl`, `partialDeriv_initialCondLeastSquares_inr`,
  `initialCondLeastSquares_minimizer_iff`, `existsUnique_minimizer_initialCondLeastSquares`.

## Source correspondence

* `ch.tex`: Section 6.1 and Appendix D.

## Formalization Notes

* In `\label{nablaJ}`, and `\label{Lin_Syst_0}`, the 1-based flat index
  formula `k + ℓ - 1` collides across distinct blocks when multiplicities exceed `1`
  (`naivePaperModeIndex_collision`); `twoBlockEquiv` uses the bijective `modeBlockEquiv`.
* In `\label{Form2_GradientJ_y0pq}`, `v^n_{p_q}` denotes the coordinate `v_n^{p_q}`, and in
  `\label{Lin_Syst_0}` the left-hand differentiation indices are `(p, q)` rather than `(k, ℓ)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2411_05462

/-! ### 1. Two-Block Mode Indexing and Spatio-Temporal Modal Basis Helpers -/

section BlockIndexing

/-- Bijective two-block flat indexing of `(y⁰_{k_ℓ}, ȳ⁰_{k_ℓ})` into `Fin (2 * ∑ k, m k)`,
replacing the colliding `k + ℓ - 1` indexing. -/
def twoBlockEquiv {K : ℕ} (m : Fin K → ℕ) :
    (Σ k : Fin K, Fin (m k)) ⊕ (Σ k : Fin K, Fin (m k)) ≃ Fin (2 * ∑ k : Fin K, m k) :=
  ((Equiv.sumCongr (modeBlockEquiv m) (modeBlockEquiv m)).trans finSumFinEquiv).trans
    (finCongr (two_mul (∑ k : Fin K, m k)).symm)

theorem twoBlockEquiv_def {K : ℕ} (m : Fin K → ℕ) :
    twoBlockEquiv m =
      ((Equiv.sumCongr (modeBlockEquiv m) (modeBlockEquiv m)).trans finSumFinEquiv).trans
        (finCongr (two_mul (∑ k : Fin K, m k)).symm) := by rfl

theorem twoBlockEquiv_inl {K : ℕ} (m : Fin K → ℕ) (p : Σ k : Fin K, Fin (m k)) :
    (twoBlockEquiv m (Sum.inl p) : ℕ) = (modeBlockEquiv m p : ℕ) := by simp [twoBlockEquiv]

theorem twoBlockEquiv_inr {K : ℕ} (m : Fin K → ℕ) (p : Σ k : Fin K, Fin (m k)) :
    (twoBlockEquiv m (Sum.inr p) : ℕ) = (∑ k : Fin K, m k) + (modeBlockEquiv m p : ℕ) := by
  simp [twoBlockEquiv, add_comm]

/-- Decomposition of a sum over `Fin (2 * ∑ k, m k)` into the two nested `(k, ℓ)` modal blocks. -/
theorem sum_twoBlockEquiv {K : ℕ} {M : Type*} [AddCommMonoid M] (m : Fin K → ℕ)
    (f : Fin (2 * ∑ k : Fin K, m k) → M) :
    ∑ idx : Fin (2 * ∑ k : Fin K, m k), f idx =
      (∑ k : Fin K, ∑ ℓ : Fin (m k), f (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩))) +
        (∑ k : Fin K, ∑ ℓ : Fin (m k), f (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) := by
  rw [← Equiv.sum_comp (twoBlockEquiv m) f, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_sigma]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Temporal modal factor (`𝒜_k(t)` on the first `N` indices, `ℬ_k(t)` on the second `N`). -/
def basisModeTime (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (m : Fin (laplacianEigSpectrum G).card → ℕ) (idx : Fin (2 * ∑ k, m k)) (t : ℝ) : ℝ :=
  match (twoBlockEquiv m).symm idx with
  | Sum.inl p => modalBasisA η (omegaSq G p.1) t
  | Sum.inr p => modalBasisB η (omegaSq G p.1) t

theorem basisModeTime_def (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (m : Fin (laplacianEigSpectrum G).card → ℕ) (idx : Fin (2 * ∑ k, m k)) (t : ℝ) :
    basisModeTime G η m idx t = match (twoBlockEquiv m).symm idx with
      | Sum.inl p => modalBasisA η (omegaSq G p.1) t
      | Sum.inr p => modalBasisB η (omegaSq G p.1) t := by rfl

@[simp, grind =]
theorem basisModeTime_inl (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) (t : ℝ) :
    basisModeTime G η m (twoBlockEquiv m (Sum.inl p)) t = modalBasisA η (omegaSq G p.1) t := by
  rw [basisModeTime_def, Equiv.symm_apply_apply]

@[simp, grind =]
theorem basisModeTime_inr (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) (t : ℝ) :
    basisModeTime G η m (twoBlockEquiv m (Sum.inr p)) t = modalBasisB η (omegaSq G p.1) t := by
  rw [basisModeTime_def, Equiv.symm_apply_apply]

theorem continuous_basisModeTime (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    (m : Fin (laplacianEigSpectrum G).card → ℕ) (idx : Fin (2 * ∑ k, m k)) :
    Continuous (basisModeTime G η m idx) := by
  rw [show basisModeTime G η m idx = fun t ↦ match (twoBlockEquiv m).symm idx with
    | Sum.inl p => modalBasisA η (omegaSq G p.1) t
    | Sum.inr p => modalBasisB η (omegaSq G p.1) t from funext fun t ↦
      basisModeTime_def G η m idx t]
  cases (twoBlockEquiv m).symm idx with
  | inl p => exact (contDiff_modalBasisA η (omegaSq G p.1)).continuous
  | inr p => exact (contDiff_modalBasisB η (omegaSq G p.1)).continuous

/-- Spatial eigenvector associated to flat index `idx : Fin (2 * ∑ k, m k)`. -/
def basisModeVec {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Fin (laplacianEigSpectrum G).card → ℕ}
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (idx : Fin (2 * ∑ k, m k)) : EuclideanSpace ℝ V :=
  match (twoBlockEquiv m).symm idx with
  | Sum.inl p => (v p.1 p.2 : EuclideanSpace ℝ V)
  | Sum.inr p => (v p.1 p.2 : EuclideanSpace ℝ V)

theorem basisModeVec_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Fin (laplacianEigSpectrum G).card → ℕ}
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (idx : Fin (2 * ∑ k, m k)) :
    basisModeVec v idx = match (twoBlockEquiv m).symm idx with
      | Sum.inl p => (v p.1 p.2 : EuclideanSpace ℝ V)
      | Sum.inr p => (v p.1 p.2 : EuclideanSpace ℝ V) := by rfl

@[simp, grind =]
theorem basisModeVec_inl {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Fin (laplacianEigSpectrum G).card → ℕ}
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    basisModeVec v (twoBlockEquiv m (Sum.inl p)) = (v p.1 p.2 : EuclideanSpace ℝ V) := by
  rw [basisModeVec_def, Equiv.symm_apply_apply]

@[simp, grind =]
theorem basisModeVec_inr {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Fin (laplacianEigSpectrum G).card → ℕ}
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    basisModeVec v (twoBlockEquiv m (Sum.inr p)) = (v p.1 p.2 : EuclideanSpace ℝ V) := by
  rw [basisModeVec_def, Equiv.symm_apply_apply]

end BlockIndexing

/-! ### 2. Dot-Product Continuous Linear Functional -/

section DotProductCLM

/-- Linear functional `h ↦ g ⬝ᵥ h` on `Fin n → ℝ` packaged as a `ContinuousLinearMap`. -/
def dotProductCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

theorem dotProductCLM_def {n : ℕ} (g : Fin n → ℝ) :
    dotProductCLM g =
      ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by rfl

@[simp, grind =]
theorem dotProductCLM_apply {n : ℕ} (g h : Fin n → ℝ) :
    dotProductCLM g h = g ⬝ᵥ h := by simp [dotProductCLM, dotProduct]

private lemma hasFDerivAt_quadratic_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → ℝ) :
    HasFDerivAt (fun Z : Fin n → ℝ ↦ ∑ i, ∑ j, M i j * (Z i * Z j))
      (∑ i, ∑ j, M i j • (Y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j +
        Y j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)) Y :=
  HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt).const_mul (M i j))

end DotProductCLM

/-! ### 3. Least-Squares Functional `J`, Normal Matrix `M`, Gradient `∇J`, and Minimizer -/

section GradSystem

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (m : Fin (laplacianEigSpectrum G).card → ℕ)
variable (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))

/-- Initial-condition least-squares objective functional `J(Y)` on `(0, T0)`. -/
def initialCondLeastSquares (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (Y : Fin (2 * ∑ k, m k) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
    (∑ k, ∑ ℓ, (modalBasisA η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
      modalBasisB η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) *
      (v k ℓ : EuclideanSpace ℝ V) n + xF n t - d n t) ^ 2

theorem initialCondLeastSquares_def (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ) :
    initialCondLeastSquares G m v S η T0 xF d = fun Y ↦
      (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
        (∑ k, ∑ ℓ, (modalBasisA η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
          modalBasisB η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) *
          (v k ℓ : EuclideanSpace ℝ V) n + xF n t - d n t) ^ 2 := by rfl

@[simp, grind =]
theorem initialCondLeastSquares_apply (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (Y : Fin (2 * ∑ k, m k) → ℝ) :
    initialCondLeastSquares G m v S η T0 xF d Y =
      (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
        (∑ k, ∑ ℓ, (modalBasisA η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
          modalBasisB η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) *
          (v k ℓ : EuclideanSpace ℝ V) n + xF n t - d n t) ^ 2 := by rfl

private lemma modal_sum_eq_flat (η : ℝ) (Y : Fin (2 * ∑ k, m k) → ℝ) (n : V) (t : ℝ) :
    (∑ k, ∑ ℓ, (modalBasisA η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
      modalBasisB η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) *
      (v k ℓ : EuclideanSpace ℝ V) n) =
      ∑ idx : Fin (2 * ∑ k, m k),
        Y idx * (basisModeTime G η m idx t * basisModeVec v idx n) := by
  rw [sum_twoBlockEquiv m]
  simp only [basisModeTime_inl, basisModeTime_inr, basisModeVec_inl, basisModeVec_inr]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

private lemma homogNetworkSol_coord_eq_modal (η : ℝ) (Y : Fin (2 * ∑ k, m k) → ℝ) (n : V)
    (t : ℝ) :
    homogNetworkSol G η
        (∑ k, ∑ ℓ : Fin (m k),
          Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) • (v k ℓ : EuclideanSpace ℝ V))
        (∑ k, ∑ ℓ : Fin (m k),
          Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩)) • (v k ℓ : EuclideanSpace ℝ V)) t n =
      ∑ k, ∑ ℓ, (modalBasisA η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
        modalBasisB η (omegaSq G k) t * Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) *
        (v k ℓ : EuclideanSpace ℝ V) n := by
  have hsol := solution_X0_eq G η m v (fun k ℓ ↦ Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)))
    (fun k ℓ ↦ Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) rfl rfl t
  let pr : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) n
  change pr _ = _; rw [hsol, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [map_smul, smul_eq_mul]; rfl

private lemma continuous_basisTerm (η : ℝ) (Y : Fin (2 * ∑ k, m k) → ℝ)
    (idx : Fin (2 * ∑ k, m k)) (n : V) :
    Continuous (fun t ↦ Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) :=
  continuous_const.mul ((continuous_basisModeTime G η m idx).mul continuous_const)

/-- Flat-index representation of the least-squares functional `J(Y)`. -/
theorem initialCondLeastSquares_eq_flat (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (Y : Fin (2 * ∑ k, m k) → ℝ) :
    initialCondLeastSquares G m v S η T0 xF d Y =
      (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
        (∑ idx : Fin (2 * ∑ k, m k),
            Y idx * (basisModeTime G η m idx t * basisModeVec v idx n) +
          (xF n t - d n t)) ^ 2 := by
  rw [initialCondLeastSquares_apply]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [modal_sum_eq_flat, add_sub_assoc]

/-- State-space representation of `J(Y)` in terms of the homogeneous network trajectory
`homogNetworkSol G η X₀ Xbar₀` reconstructed from `Y`. -/
theorem initialCondLeastSquares_eq_state (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (Y : Fin (2 * ∑ k, m k) → ℝ) :
    let X₀ : EuclideanSpace ℝ V := ∑ k, ∑ ℓ : Fin (m k),
      Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) • (v k ℓ : EuclideanSpace ℝ V)
    let Xbar₀ : EuclideanSpace ℝ V := ∑ k, ∑ ℓ : Fin (m k),
      Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩)) • (v k ℓ : EuclideanSpace ℝ V)
    initialCondLeastSquares G m v S η T0 xF d Y =
      (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
        (homogNetworkSol G η X₀ Xbar₀ t n + xF n t - d n t) ^ 2 := by
  intro X₀ Xbar₀; rw [initialCondLeastSquares_apply]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [homogNetworkSol_coord_eq_modal G m v η Y n t]

/-- The `2N × 2N` normal-gradient matrix `M` in `∇J(Y) = M Y + b`. -/
def initialCondGradMatrix (S : Finset V) (η T0 : ℝ) :
    Matrix (Fin (2 * ∑ k, m k)) (Fin (2 * ∑ k, m k)) ℝ :=
  Matrix.of fun i j ↦ (∑ n ∈ S, basisModeVec v i n * basisModeVec v j n) *
    ∫ t in (0 : ℝ)..T0, basisModeTime G η m i t * basisModeTime G η m j t

theorem initialCondGradMatrix_def (S : Finset V) (η T0 : ℝ) :
    initialCondGradMatrix G m v S η T0 = Matrix.of fun i j ↦
      (∑ n ∈ S, basisModeVec v i n * basisModeVec v j n) *
        ∫ t in (0 : ℝ)..T0, basisModeTime G η m i t * basisModeTime G η m j t := by rfl

@[simp, grind =]
theorem initialCondGradMatrix_apply (S : Finset V) (η T0 : ℝ) (i j : Fin (2 * ∑ k, m k)) :
    initialCondGradMatrix G m v S η T0 i j =
      (∑ n ∈ S, basisModeVec v i n * basisModeVec v j n) *
        ∫ t in (0 : ℝ)..T0, basisModeTime G η m i t * basisModeTime G η m j t := by rfl

theorem initialCondGradMatrix_inl_inl (S : Finset V) (η T0 : ℝ)
    (p q : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    initialCondGradMatrix G m v S η T0
        (twoBlockEquiv m (Sum.inl p)) (twoBlockEquiv m (Sum.inl q)) =
      (∑ n ∈ S, (v p.1 p.2 : EuclideanSpace ℝ V) n * (v q.1 q.2 : EuclideanSpace ℝ V) n) *
        ∫ t in (0 : ℝ)..T0,
          modalBasisA η (omegaSq G p.1) t * modalBasisA η (omegaSq G q.1) t := by simp

theorem initialCondGradMatrix_inl_inr (S : Finset V) (η T0 : ℝ)
    (p q : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    initialCondGradMatrix G m v S η T0
        (twoBlockEquiv m (Sum.inl p)) (twoBlockEquiv m (Sum.inr q)) =
      (∑ n ∈ S, (v p.1 p.2 : EuclideanSpace ℝ V) n * (v q.1 q.2 : EuclideanSpace ℝ V) n) *
        ∫ t in (0 : ℝ)..T0,
          modalBasisA η (omegaSq G p.1) t * modalBasisB η (omegaSq G q.1) t := by simp

theorem initialCondGradMatrix_inr_inl (S : Finset V) (η T0 : ℝ)
    (p q : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    initialCondGradMatrix G m v S η T0
        (twoBlockEquiv m (Sum.inr p)) (twoBlockEquiv m (Sum.inl q)) =
      (∑ n ∈ S, (v p.1 p.2 : EuclideanSpace ℝ V) n * (v q.1 q.2 : EuclideanSpace ℝ V) n) *
        ∫ t in (0 : ℝ)..T0,
          modalBasisB η (omegaSq G p.1) t * modalBasisA η (omegaSq G q.1) t := by simp

theorem initialCondGradMatrix_inr_inr (S : Finset V) (η T0 : ℝ)
    (p q : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    initialCondGradMatrix G m v S η T0
        (twoBlockEquiv m (Sum.inr p)) (twoBlockEquiv m (Sum.inr q)) =
      (∑ n ∈ S, (v p.1 p.2 : EuclideanSpace ℝ V) n * (v q.1 q.2 : EuclideanSpace ℝ V) n) *
        ∫ t in (0 : ℝ)..T0,
          modalBasisB η (omegaSq G p.1) t * modalBasisB η (omegaSq G q.1) t := by simp

theorem initialCondGradMatrix_eq_sum_integral (S : Finset V) (η T0 : ℝ)
    (i j : Fin (2 * ∑ k, m k)) :
    initialCondGradMatrix G m v S η T0 i j = ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
      (basisModeTime G η m i t * basisModeVec v i n) *
        (basisModeTime G η m j t * basisModeVec v j n) := by
  rw [initialCondGradMatrix_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun _ _ ↦ by ring

/-- The `2N`-dimensional right-hand side vector `b` in `∇J(Y) = M Y + b`. -/
def initialCondGradRhs (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ) :
    Fin (2 * ∑ k, m k) → ℝ :=
  fun i ↦ ∑ n ∈ S, basisModeVec v i n *
    ∫ t in (0 : ℝ)..T0, basisModeTime G η m i t * (xF n t - d n t)

theorem initialCondGradRhs_def (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ) :
    initialCondGradRhs G m v S η T0 xF d = fun i ↦ ∑ n ∈ S, basisModeVec v i n *
      ∫ t in (0 : ℝ)..T0, basisModeTime G η m i t * (xF n t - d n t) := by rfl

@[simp, grind =]
theorem initialCondGradRhs_apply (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (i : Fin (2 * ∑ k, m k)) :
    initialCondGradRhs G m v S η T0 xF d i = ∑ n ∈ S, basisModeVec v i n *
      ∫ t in (0 : ℝ)..T0, basisModeTime G η m i t * (xF n t - d n t) := by rfl

theorem initialCondGradRhs_inl (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    initialCondGradRhs G m v S η T0 xF d (twoBlockEquiv m (Sum.inl p)) =
      ∑ n ∈ S, (v p.1 p.2 : EuclideanSpace ℝ V) n *
        ∫ t in (0 : ℝ)..T0, modalBasisA η (omegaSq G p.1) t * (xF n t - d n t) := by simp

theorem initialCondGradRhs_inr (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    initialCondGradRhs G m v S η T0 xF d (twoBlockEquiv m (Sum.inr p)) =
      ∑ n ∈ S, (v p.1 p.2 : EuclideanSpace ℝ V) n *
        ∫ t in (0 : ℝ)..T0, modalBasisB η (omegaSq G p.1) t * (xF n t - d n t) := by simp

theorem initialCondGradRhs_eq_sum_integral (S : Finset V) (η T0 : ℝ) (xF d : V → ℝ → ℝ)
    (i : Fin (2 * ∑ k, m k)) :
    initialCondGradRhs G m v S η T0 xF d i = ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
      (basisModeTime G η m i t * basisModeVec v i n) * (xF n t - d n t) := by
  rw [initialCondGradRhs_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun _ _ ↦ by ring

/-- Symmetry of the gradient matrix `M`. -/
theorem isSymm_initialCondGradMatrix (S : Finset V) (η T0 : ℝ) :
    (initialCondGradMatrix G m v S η T0).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, initialCondGradMatrix_apply]
  rw [Finset.sum_congr rfl (fun n _ ↦ mul_comm (basisModeVec v j n) (basisModeVec v i n)),
    integral_congr fun t _ ↦ mul_comm (basisModeTime G η m j t) (basisModeTime G η m i t)]

theorem isHermitian_initialCondGradMatrix (S : Finset V) (η T0 : ℝ) :
    (initialCondGradMatrix G m v S η T0).IsHermitian :=
  isSymm_initialCondGradMatrix G m v S η T0

/-- Quadratic form representation `Y ⬝ᵥ (M *ᵥ Y)` as the squared `L²((0, T0) × S)` norm of
the reconstructed observation trace. -/
theorem dotProduct_initialCondGradMatrix_mulVec (S : Finset V) (η T0 : ℝ)
    (Y : Fin (2 * ∑ k, m k) → ℝ) :
    Y ⬝ᵥ (initialCondGradMatrix G m v S η T0 *ᵥ Y) =
      ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
        (∑ idx : Fin (2 * ∑ k, m k),
          Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) ^ 2 := by
  have hint : ∀ n, ∀ i j : Fin (2 * ∑ k, m k),
      IntervalIntegrable (fun t ↦ (Y i * (basisModeTime G η m i t * basisModeVec v i n)) *
        (Y j * (basisModeTime G η m j t * basisModeVec v j n))) volume 0 T0 := fun n i j ↦
    ((continuous_basisTerm G m v η Y i n).mul (continuous_basisTerm G m v η Y j n))
      |>.intervalIntegrable 0 T0
  have hsq : ∀ n ∈ S, ∫ t in (0 : ℝ)..T0,
      (∑ idx, Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) ^ 2 =
      ∑ i, ∑ j, (Y i * Y j) * ∫ t in (0 : ℝ)..T0,
        (basisModeTime G η m i t * basisModeVec v i n) *
          (basisModeTime G η m j t * basisModeVec v j n) := fun n _ ↦ by
    have hfun :
        (fun t ↦ (∑ idx, Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) ^ 2) =
        fun t ↦ ∑ i, ∑ j, (Y i * (basisModeTime G η m i t * basisModeVec v i n)) *
          (Y j * (basisModeTime G η m j t * basisModeVec v j n)) := by
      ext t; rw [sq, Finset.sum_mul_sum]
    have hc_i : ∀ i ∈ (Finset.univ : Finset (Fin (2 * ∑ k, m k))), IntervalIntegrable
        (fun t ↦ ∑ j, (Y i * (basisModeTime G η m i t * basisModeVec v i n)) *
          (Y j * (basisModeTime G η m j t * basisModeVec v j n))) volume 0 T0 := fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦
        (continuous_basisTerm G m v η Y i n).mul (continuous_basisTerm G m v η Y j n))
        |>.intervalIntegrable 0 T0
    rw [hfun, integral_finsetSum hc_i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum (fun j _ ↦ hint n i j)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun _ _ ↦ by ring
  calc Y ⬝ᵥ (initialCondGradMatrix G m v S η T0 *ᵥ Y)
      = ∑ i, ∑ j, (Y i * Y j) * initialCondGradMatrix G m v S η T0 i j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, ∑ n ∈ S, (Y i * Y j) * ∫ t in (0 : ℝ)..T0,
          (basisModeTime G η m i t * basisModeVec v i n) *
            (basisModeTime G η m j t * basisModeVec v j n) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [initialCondGradMatrix_eq_sum_integral, Finset.mul_sum]
    _ = ∑ n ∈ S, ∑ i, ∑ j, (Y i * Y j) * ∫ t in (0 : ℝ)..T0,
          (basisModeTime G η m i t * basisModeVec v i n) *
            (basisModeTime G η m j t * basisModeVec v j n) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
          (∑ idx, Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) ^ 2 :=
          Finset.sum_congr rfl fun n hn ↦ (hsq n hn).symm

/-- Positive semidefiniteness of the gradient matrix `M` for `0 ≤ T0`. -/
theorem posSemidef_initialCondGradMatrix (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0) :
    (initialCondGradMatrix G m v S η T0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_initialCondGradMatrix G m v S η T0) fun Y ↦ ?_
  rw [star_trivial, dotProduct_initialCondGradMatrix_mulVec]
  exact Finset.sum_nonneg fun n _ ↦ intervalIntegral.integral_nonneg hT0 fun t _ ↦ sq_nonneg _

/-- **Strict positive definiteness of `M` for strategic observation sets**: if `0 < T0` and `S`
is strategic, then `initialCondGradMatrix G m v S η T0` is strictly positive definite. -/
theorem posDef_initialCondGradMatrix_of_isStrategic {S : Finset V} (hS : IsStrategic G (S : Set V))
    (η : ℝ) {T0 : ℝ} (hT0 : 0 < T0) :
    (initialCondGradMatrix G m v S η T0).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_initialCondGradMatrix G m v S η T0) fun Y hY ↦ ?_
  rw [star_trivial, dotProduct_initialCondGradMatrix_mulVec]
  by_contra! hle
  have hnonneg : ∀ n ∈ S, 0 ≤ ∫ t in (0 : ℝ)..T0,
      (∑ idx, Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) ^ 2 := fun n _ ↦
    intervalIntegral.integral_nonneg hT0.le fun t _ ↦ sq_nonneg _
  have heach_zero : ∀ n ∈ S, ∫ t in (0 : ℝ)..T0,
      (∑ idx, Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm hle (Finset.sum_nonneg hnonneg))
  set X₀ : EuclideanSpace ℝ V := ∑ k, ∑ ℓ : Fin (m k),
    Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) • (v k ℓ : EuclideanSpace ℝ V)
  set Xbar₀ : EuclideanSpace ℝ V := ∑ k, ∑ ℓ : Fin (m k),
    Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩)) • (v k ℓ : EuclideanSpace ℝ V)
  let X := homogNetworkSol G η X₀ Xbar₀
  have hX_coord : ∀ n t, X t n =
      ∑ idx, Y idx * (basisModeTime G η m idx t * basisModeVec v idx n) := fun n t ↦ by
    rw [show X t n = homogNetworkSol G η X₀ Xbar₀ t n from rfl,
      homogNetworkSol_coord_eq_modal G m v η Y n t, modal_sum_eq_flat]
  have hX_van : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X t n = 0 := fun t ht n hn ↦ by
    have hc := continuous_finsetSum Finset.univ fun idx _ ↦ continuous_basisTerm G m v η Y idx n
    have hX_cont : Continuous (fun τ ↦ X τ n) := by simpa only [← hX_coord n] using hc
    have hcont : ContinuousOn (fun τ ↦ (X τ n) ^ 2) (Icc 0 T0) :=
      (Continuous.pow hX_cont 2).continuousOn
    by_contra hne
    have hpos := intervalIntegral.integral_pos hT0 hcont
      (fun _ _ ↦ sq_nonneg _) ⟨t, Ioo_subset_Icc_self ht, sq_pos_of_ne_zero hne⟩
    have hz := heach_zero n hn; simp_rw [← hX_coord n] at hz; linarith
  have hhomog := isHomogNetworkSol_homogNetworkSol G η X₀ Xbar₀
  have hd0 : HasDerivWithinAt X Xbar₀ (Ici 0) 0 := by
    have hd := hasDerivAt_homogNetworkSol G η X₀ Xbar₀ 0
    rw [← deriv_homogNetworkSol, deriv_homogNetworkSol_zero] at hd; exact hd.hasDerivWithinAt
  obtain ⟨hX0, hXbar0, _⟩ := initialConditions_eq_zero_of_isStrategic G hT0 hS
    hhomog.1.continuous.continuousOn hd0
    ⟨fun t _ ↦ hhomog.1.contDiffAt, fun t _ ↦ hhomog.2 t⟩ hX_van
  rw [homogNetworkSol_zero] at hX0
  apply hY; ext idx
  obtain ⟨p, hp⟩ := (twoBlockEquiv m).surjective idx; rw [← hp]
  rcases p with ⟨k, ℓ⟩ | ⟨k, ℓ⟩
  · have hi := inner_eigenvector_sum_eq G m v
      (fun k ℓ ↦ Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩))) k ℓ
    change ⟪(v k ℓ : EuclideanSpace ℝ V), X₀⟫_ℝ = _ at hi
    rw [hX0, inner_zero_right] at hi; exact hi.symm
  · have hi := inner_eigenvector_sum_eq G m v
      (fun k ℓ ↦ Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩))) k ℓ
    change ⟪(v k ℓ : EuclideanSpace ℝ V), Xbar₀⟫_ℝ = _ at hi
    rw [hXbar0, inner_zero_right] at hi; exact hi.symm

/-- Invertibility of `initialCondGradMatrix` when `S` is strategic and `0 < T0`. -/
theorem isUnit_initialCondGradMatrix_of_isStrategic {S : Finset V} (hS : IsStrategic G (S : Set V))
    (η : ℝ) {T0 : ℝ} (hT0 : 0 < T0) :
    IsUnit (initialCondGradMatrix G m v S η T0) :=
  (posDef_initialCondGradMatrix_of_isStrategic G m v hS η hT0).isUnit

/-- Quadratic-form expansion of `J(Y)` on `(0, T0)`. -/
theorem initialCondLeastSquares_eq_quadratic (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y : Fin (2 * ∑ k, m k) → ℝ) :
    initialCondLeastSquares G m v S η T0 xF d Y =
      (1 / 2 : ℝ) * (Y ⬝ᵥ (initialCondGradMatrix G m v S η T0 *ᵥ Y)) +
        initialCondGradRhs G m v S η T0 xF d ⬝ᵥ Y +
        (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, (xF n t - d n t) ^ 2 := by
  rw [initialCondLeastSquares_eq_flat, dotProduct_initialCondGradMatrix_mulVec]
  let u : V → ℝ → ℝ := fun n t ↦
    ∑ idx : Fin (2 * ∑ k, m k), Y idx * (basisModeTime G η m idx t * basisModeVec v idx n)
  let r : V → ℝ → ℝ := fun n t ↦ xF n t - d n t
  have hu_cont : ∀ n : V, Continuous (u n) := fun n ↦
    continuous_finsetSum _ fun idx _ ↦ continuous_basisTerm G m v η Y idx n
  have hu_mem : ∀ n : V, MemLp (u n) 2 (volume.restrict (Ioo 0 T0)) := fun n ↦
    (hu_cont n).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hr_sq_int : ∀ n ∈ S, IntervalIntegrable (fun t ↦ r n t ^ 2) volume 0 T0 := fun n hn ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT0).2 <| by
      have hmul : IntegrableOn (r n * r n) (Ioo 0 T0) volume :=
        ((hdiff n hn).mul (hdiff n hn)).integrable (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      simpa only [Pi.mul_def, sq] using hmul
  have hur_int : ∀ n ∈ S, IntervalIntegrable (fun t ↦ 2 * (u n t * r n t)) volume 0 T0 :=
    fun n hn ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hT0).2 <|
      (((hu_mem n).mul (hdiff n hn)).integrable (le_rfl : (1 : ℝ≥0∞) ≤ 1)
        : IntegrableOn (u n * r n) (Ioo 0 T0) volume).const_mul 2
  have hsum_int : ∀ n ∈ S, ∫ t in (0 : ℝ)..T0, (u n t + r n t) ^ 2 =
      (∫ t in (0 : ℝ)..T0, u n t ^ 2) + 2 * (∫ t in (0 : ℝ)..T0, u n t * r n t) +
        (∫ t in (0 : ℝ)..T0, r n t ^ 2) := fun n hn ↦ by
    have heq : (fun t ↦ (u n t + r n t) ^ 2) =
        fun t ↦ (u n t ^ 2 + 2 * (u n t * r n t)) + r n t ^ 2 := by ext t; ring
    have hu2 : IntervalIntegrable (fun t ↦ u n t ^ 2) volume 0 T0 :=
      (Continuous.pow (hu_cont n) 2).intervalIntegrable 0 T0
    have hu2_add : IntervalIntegrable (fun t ↦ u n t ^ 2 + 2 * (u n t * r n t)) volume 0 T0 :=
      hu2.add (hur_int n hn)
    rw [heq, intervalIntegral.integral_add hu2_add (hr_sq_int n hn),
      intervalIntegral.integral_add hu2 (hur_int n hn), intervalIntegral.integral_const_mul]
  have hidx_int : ∀ n ∈ S, ∀ idx, IntervalIntegrable
      (fun t ↦ Y idx * ((basisModeTime G η m idx t * basisModeVec v idx n) * r n t))
      volume 0 T0 := fun n hn idx ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hT0).2 <| by
    have hb_mem : MemLp (fun t ↦ basisModeTime G η m idx t * basisModeVec v idx n) 2
        (volume.restrict (Ioo 0 T0)) :=
      ((continuous_basisModeTime G η m idx).mul continuous_const).continuousOn
        |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    exact ((hb_mem.mul (hdiff n hn)).integrable (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      : IntegrableOn _ (Ioo 0 T0) volume).const_mul (Y idx)
  have hcross : ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, u n t * r n t =
      initialCondGradRhs G m v S η T0 xF d ⬝ᵥ Y := by
    calc ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, u n t * r n t
        = ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, ∑ idx,
            Y idx * ((basisModeTime G η m idx t * basisModeVec v idx n) * r n t) :=
          Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
            simp only [u, Finset.sum_mul, mul_assoc]
      _ = ∑ n ∈ S, ∑ idx, Y idx * ∫ t in (0 : ℝ)..T0,
            (basisModeTime G η m idx t * basisModeVec v idx n) * r n t :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [intervalIntegral.integral_finsetSum (fun idx _ ↦ hidx_int n hn idx)]
            exact Finset.sum_congr rfl fun idx _ ↦ intervalIntegral.integral_const_mul _ _
      _ = ∑ idx, (∑ n ∈ S, ∫ t in (0 : ℝ)..T0,
            (basisModeTime G η m idx t * basisModeVec v idx n) * r n t) * Y idx := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun idx _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      _ = initialCondGradRhs G m v S η T0 xF d ⬝ᵥ Y := by
          simp only [dotProduct, initialCondGradRhs_eq_sum_integral, r]
  change (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, (u n t + r n t) ^ 2 =
    (1 / 2 : ℝ) * (∑ n ∈ S, ∫ t in (0 : ℝ)..T0, u n t ^ 2) +
      initialCondGradRhs G m v S η T0 xF d ⬝ᵥ Y +
      (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, r n t ^ 2
  rw [Finset.sum_congr rfl hsum_int]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross]; ring

/-- **Exact Fréchet derivative of `J`** (`∇J(Y) = M Y + b`). -/
theorem hasFDerivAt_initialCondLeastSquares (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y : Fin (2 * ∑ k, m k) → ℝ) :
    HasFDerivAt (initialCondLeastSquares G m v S η T0 xF d)
      (dotProductCLM (initialCondGradMatrix G m v S η T0 *ᵥ Y +
        initialCondGradRhs G m v S η T0 xF d)) Y := by
  let M := initialCondGradMatrix G m v S η T0
  let b := initialCondGradRhs G m v S η T0 xF d
  let c₀ : ℝ := (1 / 2 : ℝ) * ∑ n ∈ S, ∫ t in (0 : ℝ)..T0, (xF n t - d n t) ^ 2
  have heq : initialCondLeastSquares G m v S η T0 xF d =
      fun Z ↦ ((1 / 2 : ℝ) * ∑ i, ∑ j, M i j * (Z i * Z j)) + (∑ i, b i * Z i) + c₀ := by
    ext Z; rw [initialCondLeastSquares_eq_quadratic G m v S η hT0 xF d hdiff Z]
    have hq : Z ⬝ᵥ (M *ᵥ Z) = ∑ i, ∑ j, M i j * (Z i * Z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq]; rfl
  rw [heq]
  let pr : Fin (2 * ∑ k, m k) → ((Fin (2 * ∑ k, m k) → ℝ) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hlin : HasFDerivAt (fun Z : Fin (2 * ∑ k, m k) → ℝ ↦ ∑ i, b i * Z i)
      (∑ i, b i • pr i) Y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (pr i).hasFDerivAt.const_mul (b i)
  have htot := (((hasFDerivAt_quadratic_sum M Y).const_mul (1 / 2 : ℝ)).add hlin).add
    (hasFDerivAt_const c₀ Y)
  have hclm : ((1 / 2 : ℝ) • ∑ i, ∑ j, M i j • (Y i • pr j + Y j • pr i)) +
      (∑ i, b i • pr i) + 0 = dotProductCLM (M *ᵥ Y + b) := by
    ext h
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, add_zero, dotProductCLM_apply,
      dotProduct, Pi.add_apply, pr, ContinuousLinearMap.proj_apply, Matrix.mulVec, add_mul,
      Finset.sum_add_distrib, mul_add]
    have hsymm : ∀ i j, M j i = M i j := fun i j ↦
      congrFun (congrFun (isSymm_initialCondGradMatrix G m v S η T0).eq i) j
    have hswap : (∑ i, ∑ j, M i j * (Y i * h j)) = ∑ i, ∑ j, M i j * Y j * h i := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hsymm j i]; ring
    have hsame : (∑ i, ∑ j, M i j * (Y j * h i)) = ∑ i, ∑ j, M i j * Y j * h i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul : ∑ i, (∑ j, M i j * Y j) * h i = ∑ i, ∑ j, M i j * Y j * h i :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    linarith [hswap, hsame, hmul]
  rwa [hclm] at htot

/-- Evaluation of the Fréchet derivative of `J` along any direction `h`. -/
theorem fderiv_initialCondLeastSquares_apply (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y h : Fin (2 * ∑ k, m k) → ℝ) :
    fderiv ℝ (initialCondLeastSquares G m v S η T0 xF d) Y h =
      (initialCondGradMatrix G m v S η T0 *ᵥ Y +
        initialCondGradRhs G m v S η T0 xF d) ⬝ᵥ h := by
  rw [(hasFDerivAt_initialCondLeastSquares G m v S η hT0 xF d hdiff Y).fderiv, dotProductCLM_apply]

/-- Partial derivative of `J` along coordinate direction `Pi.single idx 1` equals
`(M *ᵥ Y + b) idx`. -/
theorem fderiv_initialCondLeastSquares_single (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y : Fin (2 * ∑ k, m k) → ℝ) (idx : Fin (2 * ∑ k, m k)) :
    fderiv ℝ (initialCondLeastSquares G m v S η T0 xF d) Y (Pi.single idx 1) =
      (initialCondGradMatrix G m v S η T0 *ᵥ Y + initialCondGradRhs G m v S η T0 xF d) idx := by
  rw [fderiv_initialCondLeastSquares_apply G m v S η hT0 xF d hdiff, dotProduct_single, mul_one]

/-- Explicit partial derivative of `J` with respect to `y⁰_{p_q}`. -/
theorem partialDeriv_initialCondLeastSquares_inl (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y : Fin (2 * ∑ k, m k) → ℝ) (p : Fin (laplacianEigSpectrum G).card) (q : Fin (m p)) :
    fderiv ℝ (initialCondLeastSquares G m v S η T0 xF d) Y
        (Pi.single (twoBlockEquiv m (Sum.inl ⟨p, q⟩)) 1) =
      (∑ k, ∑ ℓ : Fin (m k),
        ((∑ n ∈ S, (v p q : EuclideanSpace ℝ V) n * (v k ℓ : EuclideanSpace ℝ V) n) *
          (∫ t in (0 : ℝ)..T0, modalBasisA η (omegaSq G p) t * modalBasisA η (omegaSq G k) t) *
            Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
          (∑ n ∈ S, (v p q : EuclideanSpace ℝ V) n * (v k ℓ : EuclideanSpace ℝ V) n) *
            (∫ t in (0 : ℝ)..T0, modalBasisA η (omegaSq G p) t * modalBasisB η (omegaSq G k) t) *
              Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩)))) +
        ∑ n ∈ S, (v p q : EuclideanSpace ℝ V) n *
          ∫ t in (0 : ℝ)..T0, modalBasisA η (omegaSq G p) t * (xF n t - d n t) := by
  rw [fderiv_initialCondLeastSquares_single G m v S η hT0 xF d hdiff, Pi.add_apply,
    Matrix.mulVec, dotProduct, sum_twoBlockEquiv m, initialCondGradRhs_inl]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [initialCondGradMatrix_inl_inl, initialCondGradMatrix_inl_inr]

/-- Explicit partial derivative of `J` with respect to `ȳ⁰_{p_q}`. -/
theorem partialDeriv_initialCondLeastSquares_inr (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y : Fin (2 * ∑ k, m k) → ℝ) (p : Fin (laplacianEigSpectrum G).card) (q : Fin (m p)) :
    fderiv ℝ (initialCondLeastSquares G m v S η T0 xF d) Y
        (Pi.single (twoBlockEquiv m (Sum.inr ⟨p, q⟩)) 1) =
      (∑ k, ∑ ℓ : Fin (m k),
        ((∑ n ∈ S, (v p q : EuclideanSpace ℝ V) n * (v k ℓ : EuclideanSpace ℝ V) n) *
          (∫ t in (0 : ℝ)..T0, modalBasisB η (omegaSq G p) t * modalBasisA η (omegaSq G k) t) *
            Y (twoBlockEquiv m (Sum.inl ⟨k, ℓ⟩)) +
          (∑ n ∈ S, (v p q : EuclideanSpace ℝ V) n * (v k ℓ : EuclideanSpace ℝ V) n) *
            (∫ t in (0 : ℝ)..T0, modalBasisB η (omegaSq G p) t * modalBasisB η (omegaSq G k) t) *
              Y (twoBlockEquiv m (Sum.inr ⟨k, ℓ⟩)))) +
        ∑ n ∈ S, (v p q : EuclideanSpace ℝ V) n *
          ∫ t in (0 : ℝ)..T0, modalBasisB η (omegaSq G p) t * (xF n t - d n t) := by
  rw [fderiv_initialCondLeastSquares_single G m v S η hT0 xF d hdiff, Pi.add_apply,
    Matrix.mulVec, dotProduct, sum_twoBlockEquiv m, initialCondGradRhs_inr]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [initialCondGradMatrix_inr_inl, initialCondGradMatrix_inr_inr]

private lemma initialCondLeastSquares_sub_eq (S : Finset V) (η : ℝ) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y Y₀ : Fin (2 * ∑ k, m k) → ℝ) :
    initialCondLeastSquares G m v S η T0 xF d Y -
        initialCondLeastSquares G m v S η T0 xF d Y₀ =
      (Y - Y₀) ⬝ᵥ (initialCondGradMatrix G m v S η T0 *ᵥ Y₀ +
          initialCondGradRhs G m v S η T0 xF d) +
        (1 / 2 : ℝ) * ((Y - Y₀) ⬝ᵥ (initialCondGradMatrix G m v S η T0 *ᵥ (Y - Y₀))) := by
  let M := initialCondGradMatrix G m v S η T0
  let b := initialCondGradRhs G m v S η T0 xF d
  let δ := Y - Y₀
  have hY : Y = Y₀ + δ := (add_sub_cancel Y₀ Y).symm
  have hcomm : Y₀ ⬝ᵥ (M *ᵥ δ) = δ ⬝ᵥ (M *ᵥ Y₀) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_initialCondGradMatrix G m v S η T0).eq, dotProduct_comm]
  rw [initialCondLeastSquares_eq_quadratic G m v S η hT0 xF d hdiff Y,
    initialCondLeastSquares_eq_quadratic G m v S η hT0 xF d hdiff Y₀]
  have hM : Y ⬝ᵥ (M *ᵥ Y) - Y₀ ⬝ᵥ (M *ᵥ Y₀) =
      2 * (δ ⬝ᵥ (M *ᵥ Y₀)) + δ ⬝ᵥ (M *ᵥ δ) := by
    rw [hY, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm]; ring
  have hb : b ⬝ᵥ Y - b ⬝ᵥ Y₀ = δ ⬝ᵥ b := by rw [hY, dotProduct_add, dotProduct_comm b δ]; ring
  rw [dotProduct_add]; linarith [hM, hb]

/-- Global optimality of `Y₀` for `J` is equivalent to `M Y₀ = -b` when `S` is strategic and
`0 < T0`. -/
theorem initialCondLeastSquares_minimizer_iff {S : Finset V} (hS : IsStrategic G (S : Set V))
    (η : ℝ) {T0 : ℝ} (hT0 : 0 < T0) (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0)))
    (Y₀ : Fin (2 * ∑ k, m k) → ℝ) :
    (∀ Y, initialCondLeastSquares G m v S η T0 xF d Y₀ ≤
        initialCondLeastSquares G m v S η T0 xF d Y) ↔
      initialCondGradMatrix G m v S η T0 *ᵥ Y₀ = -initialCondGradRhs G m v S η T0 xF d := by
  let M := initialCondGradMatrix G m v S η T0
  let b := initialCondGradRhs G m v S η T0 xF d
  have hM : M.PosDef := posDef_initialCondGradMatrix_of_isStrategic G m v hS η hT0
  constructor
  · intro hmin; by_contra hne
    let r := M *ᵥ Y₀ + b
    have hr : r ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
    have hrM : 0 < r ⬝ᵥ (M *ᵥ r) := by simpa [star_trivial] using hM.dotProduct_mulVec_pos hr
    have hrr : 0 < r ⬝ᵥ r := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀,
        mul_self_pos.mpr hi₀⟩
    let ε := (r ⬝ᵥ r) / (r ⬝ᵥ (M *ᵥ r))
    have hle := hmin (Y₀ - ε • r)
    have hdiff_eq := initialCondLeastSquares_sub_eq G m v S η hT0.le xF d hdiff (Y₀ - ε • r) Y₀
    have hsub : (Y₀ - ε • r) - Y₀ = (-ε) • r := by ext i; simp [neg_mul]
    rw [show initialCondGradMatrix G m v S η T0 *ᵥ Y₀ +
        initialCondGradRhs G m v S η T0 xF d = r from rfl,
      show initialCondGradMatrix G m v S η T0 = M from rfl, hsub,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (-ε) * (r ⬝ᵥ r) + (1 / 2 : ℝ) * ((-ε) * ((-ε) * (r ⬝ᵥ (M *ᵥ r)))) =
        -(1 / 2 : ℝ) * ((r ⬝ᵥ r) ^ 2 / (r ⬝ᵥ (M *ᵥ r))) by
        dsimp only [ε]; field_simp [hrM.ne']; ring] at hdiff_eq
    have hpos : 0 < (r ⬝ᵥ r) ^ 2 / (r ⬝ᵥ (M *ᵥ r)) := div_pos (sq_pos_of_pos hrr) hrM
    linarith
  · intro hnorm Y
    have hdiff_eq := initialCondLeastSquares_sub_eq G m v S η hT0.le xF d hdiff Y Y₀
    rw [hnorm, neg_add_cancel, dotProduct_zero, zero_add] at hdiff_eq
    have hnn : 0 ≤ (Y - Y₀) ⬝ᵥ (M *ᵥ (Y - Y₀)) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (Y - Y₀)
    linarith

/-- Existence and uniqueness of the global minimizer of `J` when `S` is strategic and `0 < T0`. -/
theorem existsUnique_minimizer_initialCondLeastSquares {S : Finset V}
    (hS : IsStrategic G (S : Set V)) (η : ℝ) {T0 : ℝ} (hT0 : 0 < T0) (xF d : V → ℝ → ℝ)
    (hdiff : ∀ n ∈ S, MemLp (fun t ↦ xF n t - d n t) 2 (volume.restrict (Ioo 0 T0))) :
    ∃! Y₀ : Fin (2 * ∑ k, m k) → ℝ,
      ∀ Y, initialCondLeastSquares G m v S η T0 xF d Y₀ ≤
        initialCondLeastSquares G m v S η T0 xF d Y := by
  let M := initialCondGradMatrix G m v S η T0
  let b := initialCondGradRhs G m v S η T0 xF d
  have hM : M.PosDef := posDef_initialCondGradMatrix_of_isStrategic G m v hS η hT0
  let Y₀ := M⁻¹ *ᵥ (-b)
  have hnorm : M *ᵥ Y₀ = -b := by
    dsimp only [Y₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit),
      Matrix.one_mulVec]
  refine ⟨Y₀, (initialCondLeastSquares_minimizer_iff G m v hS η hT0 xF d hdiff Y₀).mpr hnorm, ?_⟩
  exact fun Y₁ hY₁ ↦ hM.mulVec_injective
    (((initialCondLeastSquares_minimizer_iff G m v hS η hT0 xF d hdiff Y₁).mp hY₁).trans hnorm.symm)

end GradSystem

end Papers.arxiv_2411_05462

end
