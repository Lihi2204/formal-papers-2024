module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Spectral Estimator Perturbation and Inexact Projected Gradient Descent

Reusable spectral-perturbation and first-order optimization infrastructure for direct data-driven
inverse optimal control in Lean with standard axioms:

1. **Unit-sphere Rayleigh-quotient spectral estimator and Davis–Kahan / Yu–Wang–Samworth bounds**:
   `IsSpectralEstimator`, existence on the unit sphere, smallest and second-smallest Gram
   eigenvalues `gramMinEig` and `gramSecondEig`, chord-vs-sine alignment, Gram perturbation
   expansion, perturbed-gap Davis–Kahan, Weyl–Davis–Kahan, and unconditional Yu–Wang–Samworth
   bounds.
2. **Strongly convex quadratic gradient descent and inexact projected gradient descent**: unique
   stationary point, strong-convexity error bound, linear contraction and finite inner-loop
   termination for strongly convex quadratics, and outer-loop convergence of inexact projected
   gradient descent with summable gradient errors on compact convex sets (including interior
   gradient convergence).

## Main declarations

* `Papers.arxiv_2409_10884.IsSpectralEstimator`,
  `Papers.arxiv_2409_10884.exists_isSpectralEstimator`,
  `Papers.arxiv_2409_10884.gramMinEig`, `Papers.arxiv_2409_10884.gramSecondEig`,
  `Papers.arxiv_2409_10884.davis_kahan_perturbed_gap_spectralEstimator`,
  `Papers.arxiv_2409_10884.weyl_davis_kahan_spectralEstimator`,
  `Papers.arxiv_2409_10884.yu_wang_samworth_spectralEstimator`.
* `Papers.arxiv_2409_10884.quadraticGrad`, `Papers.arxiv_2409_10884.quadraticGDIter`,
  `Papers.arxiv_2409_10884.existsUnique_quadraticGrad_eq_zero`,
  `Papers.arxiv_2409_10884.exists_norm_quadraticGrad_iter_lt`,
  `Papers.arxiv_2409_10884.inexact_projectedGD_summable_sq_and_tendsto_step`,
  `Papers.arxiv_2409_10884.inexact_projectedGD_tendsto_projectedGradient`,
  `Papers.arxiv_2409_10884.inexact_projectedGD_clusterPt_stationary`,
  `Papers.arxiv_2409_10884.inexact_projectedGD_tendsto_grad_of_eventually_ball_subset`.

## Source correspondence

* Corollary `\label{per-ana}` and Appendix `\label{thm3-prf}`: `IsSpectralEstimator`,
  `gramMinEig`, `gramSecondEig`, `davis_kahan_perturbed_gap_spectralEstimator`,
  `weyl_davis_kahan_spectralEstimator`, `yu_wang_samworth_spectralEstimator`.
* Algorithm `\label{blo-alg}`, Theorem `\label{blo-conv}`, and Appendix `\label{th-3-pf}`:
  strongly convex quadratic inner-loop contraction/termination and Pedregosa-type outer inexact
  projected gradient descent convergence.

## Formalization Notes

In `arXiv:2409.10884` (Corollary `\label{per-ana}` and Appendix `\label{thm3-prf}`), the informal
sensitivity bound drops the `±1` sign ambiguity of unit eigenvectors, approximates chord length by
angle sine (`‖v - s • v'‖ ≤ √2 sin θ`), drops the quadratic perturbation term `Δᵀ Δ` in
`E = (Φ + Δ)ᵀ (Φ + Δ) - Φᵀ Φ`, and writes singular values `|σ₁ - σ₂|` in the denominator where the
Gram matrix `Φᵀ Φ` has eigenvalues `σ₁²` and `σ₂²`. Here we formalize the exact signed Euclidean
distance bounds with the `√2` chord factor (`2√2` in the unconditional Yu–Wang–Samworth bound),
full Gram perturbation `E`, and exact squared singular-value Gram eigengap `gramSecondEig Φ -
gramMinEig Φ`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2409_10884

/-! ### 1. Unit-Sphere Rayleigh-Quotient Spectral Estimator & Davis–Kahan Bounds -/

section SpectralEstimator

variable {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

/-- `IsSpectralEstimator Φ θ` states that `θ` is a unit-norm vector minimizing the Rayleigh
objective `η ↦ ‖Φ.toEuclideanLin η‖²` over the unit sphere in `EuclideanSpace ℝ ν`. -/
def IsSpectralEstimator (Φ : Matrix μ ν ℝ) (θ : EuclideanSpace ℝ ν) : Prop :=
  ‖θ‖ = 1 ∧ ∀ η : EuclideanSpace ℝ ν, ‖η‖ = 1 →
    ‖Φ.toEuclideanLin θ‖ ^ 2 ≤ ‖Φ.toEuclideanLin η‖ ^ 2

omit [DecidableEq μ] in
/-- Definitional unfolding of `IsSpectralEstimator`. -/
theorem isSpectralEstimator_def (Φ : Matrix μ ν ℝ) (θ : EuclideanSpace ℝ ν) :
    IsSpectralEstimator Φ θ ↔ ‖θ‖ = 1 ∧ ∀ η : EuclideanSpace ℝ ν, ‖η‖ = 1 →
      ‖Φ.toEuclideanLin θ‖ ^ 2 ≤ ‖Φ.toEuclideanLin η‖ ^ 2 := Iff.rfl

omit [DecidableEq μ] in
private lemma norm_toEuclideanLin_sq_eq_inner_gram (Φ : Matrix μ ν ℝ)
    (η : EuclideanSpace ℝ ν) :
    ‖Φ.toEuclideanLin η‖ ^ 2 = ⟪η, (Φᵀ * Φ).toEuclideanLin η⟫_ℝ := by
  classical
  have hconj : Φᵀ = Φᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hmul : (Φᴴ * Φ).toEuclideanLin η = Φᴴ.toEuclideanLin (Φ.toEuclideanLin η) := by
    ext i
    exact (congrFun (Matrix.mulVec_mulVec η.ofLp Φᴴ Φ) i).symm
  rw [← real_inner_self_eq_norm_sq, hconj, hmul,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

omit [DecidableEq μ] [Fintype ν] [DecidableEq ν] in
/-- Hermitian property of the real Gram matrix `Φᵀ * Φ`. -/
theorem gram_isHermitian (Φ : Matrix μ ν ℝ) :
    (Φᵀ * Φ).IsHermitian := by
  have hconj : Φᵀ = Φᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj]
  exact Matrix.isHermitian_conjTranspose_mul_self Φ

omit [DecidableEq μ] in
/-- Smallest eigenvalue of the Gram matrix `Φᵀ * Φ` when `ν` is nonempty. -/
noncomputable def gramMinEig [Nonempty ν] (Φ : Matrix μ ν ℝ) : ℝ :=
  (gram_isHermitian Φ).eigenvalues₀
    ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩

omit [DecidableEq μ] in
/-- Definitional unfolding of `gramMinEig`. -/
theorem gramMinEig_def [Nonempty ν] (Φ : Matrix μ ν ℝ) :
    gramMinEig Φ = (gram_isHermitian Φ).eigenvalues₀
      ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := rfl

omit [DecidableEq μ] in
/-- Second-smallest eigenvalue of the Gram matrix `Φᵀ * Φ` (defined using `Fintype.card ν - 2`,
which represents the second-smallest eigenvalue whenever `2 ≤ Fintype.card ν`). -/
noncomputable def gramSecondEig [Nonempty ν] (Φ : Matrix μ ν ℝ) : ℝ :=
  (gram_isHermitian Φ).eigenvalues₀
    ⟨Fintype.card ν - 2, Nat.sub_lt Fintype.card_pos (by omega)⟩

omit [DecidableEq μ] in
/-- Definitional unfolding of `gramSecondEig`. -/
theorem gramSecondEig_def [Nonempty ν] (Φ : Matrix μ ν ℝ) :
    gramSecondEig Φ = (gram_isHermitian Φ).eigenvalues₀
      ⟨Fintype.card ν - 2, Nat.sub_lt Fintype.card_pos (by omega)⟩ := rfl

omit [DecidableEq μ] in
/-- Because `IsHermitian.eigenvalues₀` is antitone, `gramMinEig Φ ≤ gramSecondEig Φ`. -/
theorem gramMinEig_le_gramSecondEig [Nonempty ν] (Φ : Matrix μ ν ℝ) :
    gramMinEig Φ ≤ gramSecondEig Φ := by
  rw [gramMinEig_def, gramSecondEig_def]
  refine (gram_isHermitian Φ).eigenvalues₀_antitone ?_
  rw [Fin.le_def]
  change Fintype.card ν - 2 ≤ Fintype.card ν - 1
  omega

omit [DecidableEq μ] in
/-- Identification of `gramMinEig Φ` with the square of the smallest singular value
`Φ.singularValue (Fintype.card ν - 1) ^ 2`. -/
theorem gramMinEig_eq_singularValue_sq [Nonempty ν] (Φ : Matrix μ ν ℝ) :
    gramMinEig Φ = Φ.singularValue (Fintype.card ν - 1) ^ 2 := by
  classical
  rw [gramMinEig_def, Matrix.singularValue_def]
  let A := Φ.toEuclideanLin
  have hlt : Fintype.card ν - 1 < Fintype.card ν := Nat.sub_lt Fintype.card_pos zero_lt_one
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ν) = Fintype.card ν := finrank_euclideanSpace
  have hsq := A.sq_singularValues_of_lt hfin hlt
  have hadj : LinearMap.adjoint A ∘ₗ A = (Φᵀ * Φ).toEuclideanLin := by
    have hconj : Φᵀ = Φᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext x i
    exact congrFun (Matrix.mulVec_mulVec x.ofLp Φᴴ Φ) i
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hadj A.isSymmetric_adjoint_comp_self
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian Φ)) hfin
  rw [hsq, hcongr]
  rfl

omit [DecidableEq μ] in
/-- Identification of `gramSecondEig Φ` with `Φ.singularValue (Fintype.card ν - 2) ^ 2` when
`2 ≤ Fintype.card ν`. -/
theorem gramSecondEig_eq_singularValue_sq [Nonempty ν] (Φ : Matrix μ ν ℝ)
    (hcard : 2 ≤ Fintype.card ν) :
    gramSecondEig Φ = Φ.singularValue (Fintype.card ν - 2) ^ 2 := by
  classical
  rw [gramSecondEig_def, Matrix.singularValue_def]
  let A := Φ.toEuclideanLin
  have hlt : Fintype.card ν - 2 < Fintype.card ν := by omega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ν) = Fintype.card ν := finrank_euclideanSpace
  have hsq := A.sq_singularValues_of_lt hfin hlt
  have hadj : LinearMap.adjoint A ∘ₗ A = (Φᵀ * Φ).toEuclideanLin := by
    have hconj : Φᵀ = Φᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext x i
    exact congrFun (Matrix.mulVec_mulVec x.ofLp Φᴴ Φ) i
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hadj A.isSymmetric_adjoint_comp_self
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian Φ)) hfin
  rw [hsq, hcongr]
  rfl

omit [DecidableEq μ] in
private lemma gramMinEig_le_rayleigh [Nonempty ν] (Φ : Matrix μ ν ℝ)
    {η : EuclideanSpace ℝ ν} (hη : ‖η‖ = 1) :
    gramMinEig Φ ≤ ‖Φ.toEuclideanLin η‖ ^ 2 := by
  classical
  let hG := gram_isHermitian Φ
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ν) = Fintype.card ν := finrank_euclideanSpace
  let m : Fin (Fintype.card ν) := ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  rw [norm_toEuclideanLin_sq_eq_inner_gram, real_inner_comm, gramMinEig_def]
  have hquad := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin η
  simp only [RCLike.re_to_real] at hquad
  rw [hquad]
  have hnorm : ∑ i : Fin (Fintype.card ν), ‖(hS.eigenvectorBasis hfin).repr η i‖ ^ 2 = 1 := by
    simp_rw [(hS.eigenvectorBasis hfin).repr_apply_apply]
    rw [(hS.eigenvectorBasis hfin).sum_sq_norm_inner_right η, hη, one_pow]
  calc hG.eigenvalues₀ m
      = ∑ i : Fin (Fintype.card ν),
          hG.eigenvalues₀ m * ‖(hS.eigenvectorBasis hfin).repr η i‖ ^ 2 := by
        rw [← Finset.mul_sum, hnorm, mul_one]
    _ ≤ ∑ i : Fin (Fintype.card ν),
          hS.eigenvalues hfin i * ‖(hS.eigenvectorBasis hfin).repr η i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine hG.eigenvalues₀_antitone ?_
        rw [Fin.le_def]
        change (i : ℕ) ≤ Fintype.card ν - 1
        omega

omit [DecidableEq μ] in
/-- Existence of a unit-sphere spectral estimator `θ` for any real matrix `Φ` on a nonempty
column index type `ν`. -/
theorem exists_isSpectralEstimator [Nonempty ν] (Φ : Matrix μ ν ℝ) :
    ∃ θ : EuclideanSpace ℝ ν, IsSpectralEstimator Φ θ := by
  classical
  let hG := gram_isHermitian Φ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))
  let m : Fin (Fintype.card ν) := ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  let i₀ : ν := e m
  let θ : EuclideanSpace ℝ ν := hG.eigenvectorBasis i₀
  have hθ_norm : ‖θ‖ = 1 := hG.eigenvectorBasis.norm_eq_one i₀
  have hθ_eig : (Φᵀ * Φ).toEuclideanLin θ = gramMinEig Φ • θ := by
    have hmul : (Φᵀ * Φ).toEuclideanLin θ = hG.eigenvalues i₀ • θ := by
      ext k
      exact congrFun (hG.mulVec_eigenvectorBasis i₀) k
    have hval : hG.eigenvalues i₀ = gramMinEig Φ := by
      change hG.eigenvalues₀ (e.symm (e m)) = gramMinEig Φ
      rw [Equiv.symm_apply_apply, gramMinEig_def]
    rwa [hval] at hmul
  have hθ_val : ‖Φ.toEuclideanLin θ‖ ^ 2 = gramMinEig Φ := by
    rw [norm_toEuclideanLin_sq_eq_inner_gram, hθ_eig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hθ_norm, one_pow, mul_one]
  refine ⟨θ, hθ_norm, fun η hη ↦ ?_⟩
  rw [hθ_val]
  exact gramMinEig_le_rayleigh Φ hη

omit [DecidableEq μ] in
/-- Every spectral estimator `v` of `Φ` attains the minimum Gram eigenvalue `gramMinEig Φ` and
is a unit eigenvector of `(Φᵀ * Φ)` for `gramMinEig Φ`. -/
theorem isSpectralEstimator_rayleigh_and_eigenvector [Nonempty ν] {Φ : Matrix μ ν ℝ}
    {v : EuclideanSpace ℝ ν} (hv : IsSpectralEstimator Φ v) :
    ‖Φ.toEuclideanLin v‖ ^ 2 = gramMinEig Φ ∧
      (Φᵀ * Φ).toEuclideanLin v = gramMinEig Φ • v := by
  classical
  let hG := gram_isHermitian Φ
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ν) = Fintype.card ν := finrank_euclideanSpace
  let m : Fin (Fintype.card ν) := ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))
  let θ : EuclideanSpace ℝ ν := hG.eigenvectorBasis (e m)
  have hθ_norm : ‖θ‖ = 1 := hG.eigenvectorBasis.norm_eq_one (e m)
  have hθ_val : ‖Φ.toEuclideanLin θ‖ ^ 2 = gramMinEig Φ := by
    have hmul : (Φᵀ * Φ).toEuclideanLin θ = gramMinEig Φ • θ := by
      have hm : (Φᵀ * Φ).toEuclideanLin θ = hG.eigenvalues (e m) • θ := by
        ext k
        exact congrFun (hG.mulVec_eigenvectorBasis (e m)) k
      have hval : hG.eigenvalues (e m) = gramMinEig Φ := by
        change hG.eigenvalues₀ (e.symm (e m)) = gramMinEig Φ
        rw [Equiv.symm_apply_apply, gramMinEig_def]
      rwa [hval] at hm
    rw [norm_toEuclideanLin_sq_eq_inner_gram, hmul, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hθ_norm, one_pow, mul_one]
  have hval : ‖Φ.toEuclideanLin v‖ ^ 2 = gramMinEig Φ :=
    le_antisymm ((hv.2 θ hθ_norm).trans_eq hθ_val) (gramMinEig_le_rayleigh Φ hv.1)
  refine ⟨hval, ?_⟩
  let b := hS.eigenvectorBasis hfin
  have hquad := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin v
  simp only [RCLike.re_to_real] at hquad
  have hinner : ⟪(Φᵀ * Φ).toEuclideanLin v, v⟫_ℝ = gramMinEig Φ := by
    rw [real_inner_comm, ← norm_toEuclideanLin_sq_eq_inner_gram, hval]
  have hnorm : ∑ i : Fin (Fintype.card ν), ‖b.repr v i‖ ^ 2 = 1 := by
    simp_rw [b.repr_apply_apply]
    rw [b.sum_sq_norm_inner_right v, hv.1, one_pow]
  have hsum_zero : ∑ i : Fin (Fintype.card ν),
      (hS.eigenvalues hfin i - gramMinEig Φ) * ‖b.repr v i‖ ^ 2 = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← hquad, hinner, ← Finset.mul_sum, hnorm, mul_one, sub_self]
  have hterm_nonneg : ∀ i : Fin (Fintype.card ν),
      0 ≤ (hS.eigenvalues hfin i - gramMinEig Φ) * ‖b.repr v i‖ ^ 2 := fun i ↦ by
    refine mul_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
    rw [gramMinEig_def]
    refine hG.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    change (i : ℕ) ≤ Fintype.card ν - 1
    omega
  have hterm_eq_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp hsum_zero
  conv_lhs => rw [← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hterm_eq_zero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with heig | hcoord
  · have heig' : hS.eigenvalues hfin i = gramMinEig Φ := sub_eq_zero.mp heig
    rw [map_smul, hS.apply_eigenvectorBasis hfin i, RCLike.real_smul_eq_coe_smul (K := ℝ),
      heig', smul_comm]
    rfl
  · have hc0 : b.repr v i = 0 := by
      have hn0 : ‖b.repr v i‖ = 0 := sq_eq_zero_iff.mp hcoord
      exact norm_eq_zero.mp hn0
    simp [hc0]

omit [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] in
/-- Chord-vs-sine alignment inequality in a real inner product space: for unit vectors `u, w`,
there is a sign `s ∈ {1, -1}` such that
`‖u - s • w‖ ≤ Real.sqrt 2 * Real.sin (Submodule.vecAngle ℝ u w)`. -/
theorem exists_sign_norm_sub_le_sqrt_two_mul_sin_vecAngle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖u - s • w‖ ≤ Real.sqrt 2 * Real.sin (Submodule.vecAngle ℝ u w) := by
  let s : ℝ := if 0 ≤ ⟪u, w⟫_ℝ then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by
    dsimp [s]
    split_ifs <;> simp
  have hsw_norm : ‖s • w‖ = 1 := by
    rcases hs_cases with hs1 | hsn1
    · rw [hs1, one_smul, hw]
    · rw [hsn1, neg_one_smul, norm_neg, hw]
  have hinner_nonneg : 0 ≤ ⟪u, s • w⟫_ℝ := by
    dsimp [s]
    split_ifs with h
    · simpa using h
    · rw [neg_one_smul, inner_neg_right]
      linarith
  have hinner_le_one : ⟪u, s • w⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm u (s • w)
    rwa [hu, hsw_norm, mul_one] at this
  have hsin_nonneg : 0 ≤ Real.sin (Submodule.vecAngle ℝ u w) := by
    rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
    exact Submodule.projectionGap_nonneg _ _
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; exact zero_ne_one hw
  have hsin_sq : Real.sin (Submodule.vecAngle ℝ u w) ^ 2 = 1 - ⟪u, s • w⟫_ℝ ^ 2 := by
    have hsq_s : ⟪u, s • w⟫_ℝ ^ 2 = ⟪u, w⟫_ℝ ^ 2 := by
      rcases hs_cases with hs1 | hsn1
      · rw [hs1, one_smul]
      · rw [hsn1, neg_one_smul, inner_neg_right, neg_sq]
    rw [hsq_s, Submodule.sin_vecAngle_eq ℝ hu_ne hw_ne, hu, div_one,
      Submodule.starProjection_unit_singleton ℝ hw u, norm_sub_sq_real, hu,
      inner_smul_right, real_inner_comm w u, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
    ring
  have hchord_sq : ‖u - s • w‖ ^ 2 ≤ (Real.sqrt 2 * Real.sin (Submodule.vecAngle ℝ u w)) ^ 2 := by
    rw [norm_sub_sq_real, hu, hsw_norm, mul_pow, Real.sq_sqrt (by positivity), hsin_sq]
    nlinarith [mul_nonneg hinner_nonneg (sub_nonneg.mpr hinner_le_one)]
  refine ⟨s, hs_cases, ?_⟩
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hsin_nonneg)).mp hchord_sq

omit [DecidableEq μ] in
/-- Exact Gram perturbation expansion and spectral-norm triangle inequality for
`E = (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ`. -/
theorem gram_perturbation_eq_and_spectralNorm_le (Φ Δ : Matrix μ ν ℝ) :
    (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ = Δᵀ * Φ + Φᵀ * Δ + Δᵀ * Δ ∧
      Matrix.spectralNorm ((Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ) ≤
        Matrix.spectralNorm (Δᵀ * Φ + Φᵀ * Δ) + Matrix.spectralNorm Δ ^ 2 := by
  have hexp : (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ = Δᵀ * Φ + Φᵀ * Δ + Δᵀ * Δ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  refine ⟨hexp, ?_⟩
  rw [hexp]
  exact (Matrix.spectralNorm_add_le _ _).trans
    (by rw [Matrix.spectralNorm_transpose_mul_self])

omit [DecidableEq μ] in
private lemma spectralEstimator_unique_sign_of_gap [Nonempty ν] {Φ : Matrix μ ν ℝ}
    (hcard : 2 ≤ Fintype.card ν) (hgap : gramMinEig Φ < gramSecondEig Φ)
    {v : EuclideanSpace ℝ ν} (hv : IsSpectralEstimator Φ v) :
    ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧
      v = s₀ • (gram_isHermitian Φ).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))
          ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) ∧
      ∀ j : ν, j ≠ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))
          ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ →
        gramSecondEig Φ ≤ (gram_isHermitian Φ).eigenvalues j := by
  classical
  let hG := gram_isHermitian Φ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))
  let m : Fin (Fintype.card ν) := ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  let i₀ : ν := e m
  have hj_bound : ∀ j : ν, j ≠ i₀ → gramSecondEig Φ ≤ hG.eigenvalues j := by
    intro j hj
    have hjm : e.symm j ≠ m := fun heq ↦ hj (by simpa [i₀] using congrArg e heq)
    have hle : (e.symm j : ℕ) ≤ Fintype.card ν - 2 := by
      have hlt : (e.symm j : ℕ) < Fintype.card ν := (e.symm j).2
      have hne : (e.symm j : ℕ) ≠ Fintype.card ν - 1 := fun hval ↦ hjm (Fin.ext hval)
      omega
    rw [gramSecondEig_def]
    refine hG.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    exact hle
  obtain ⟨_, hv_eig⟩ := isSpectralEstimator_rayleigh_and_eigenvector hv
  let b := hG.eigenvectorBasis
  have horth_other : ∀ j : ν, j ≠ i₀ → ⟪b j, v⟫_ℝ = 0 := by
    intro j hj
    have h1 : ⟪b j, (Φᵀ * Φ).toEuclideanLin v⟫_ℝ = gramMinEig Φ * ⟪b j, v⟫_ℝ := by
      rw [hv_eig, real_inner_smul_right]
    have h2 : ⟪b j, (Φᵀ * Φ).toEuclideanLin v⟫_ℝ = hG.eigenvalues j * ⟪b j, v⟫_ℝ := by
      have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
      rw [← hsymm (b j) v]
      have hbj : (Φᵀ * Φ).toEuclideanLin (b j) = hG.eigenvalues j • b j := by
        ext k
        exact congrFun (hG.mulVec_eigenvectorBasis j) k
      rw [hbj, real_inner_smul_left]
    have hgeq : gramSecondEig Φ ≤ hG.eigenvalues j := hj_bound j hj
    have hdiff_ne : hG.eigenvalues j - gramMinEig Φ ≠ 0 := by linarith
    have hmul0 : (hG.eigenvalues j - gramMinEig Φ) * ⟪b j, v⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hdiff_ne
  have hv_span : v = ⟪b i₀, v⟫_ℝ • b i₀ := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [Finset.sum_eq_single i₀]
    · intro j _ hj
      rw [horth_other j hj, zero_smul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))
  have habs : |⟪b i₀, v⟫_ℝ| = 1 := by
    have hn := hv.1
    rw [hv_span, norm_smul, Real.norm_eq_abs, b.norm_eq_one i₀, mul_one] at hn
    exact hn
  exact ⟨⟪b i₀, v⟫_ℝ, abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs, hv_span, hj_bound⟩

omit [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] in
private lemma vecAngle_smul_unit_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u : E) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Submodule.vecAngle ℝ x (s • u) = Submodule.vecAngle ℝ x u := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, Submodule.vecAngle_def, Submodule.vecAngle_def]
    have hspan : Submodule.span ℝ ({-u} : Set E) = Submodule.span ℝ ({u} : Set E) := by
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self u)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hu' : -(-u) ∈ Submodule.span ℝ ({-u} : Set E) :=
          Submodule.neg_mem _ (Submodule.mem_span_singleton_self (-u))
        simpa only [neg_neg] using hu'
    simp_rw [hspan]

omit [DecidableEq μ] in
private lemma norm_gram_residual_le_spectralNorm_perturbation [Nonempty ν]
    {Φ Δ : Matrix μ ν ℝ} {v' : EuclideanSpace ℝ ν} (hv' : IsSpectralEstimator (Φ + Δ) v') :
    ‖(Φᵀ * Φ).toEuclideanLin v' - (‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 : ℝ) • v'‖ ≤
      Matrix.spectralNorm ((Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ) := by
  obtain ⟨hval', heig'⟩ := isSpectralEstimator_rayleigh_and_eigenvector hv'
  let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
  have hrew : (Φᵀ * Φ).toEuclideanLin v' - (‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 : ℝ) • v' =
      -(E.toEuclideanLin v') := by
    rw [hval', ← heig']
    dsimp [E]
    rw [map_sub, LinearMap.sub_apply, neg_sub]
  rw [hrew, norm_neg]
  have hb := Matrix.norm_toEuclideanLin_le_spectralNorm E v'
  rwa [hv'.1, mul_one] at hb

omit [DecidableEq μ] in
/-- **Perturbed-gap Davis–Kahan bound for unit-sphere spectral estimators**: if
`2 ≤ Fintype.card ν`, `gramMinEig Φ < gramSecondEig Φ`, `IsSpectralEstimator Φ v`,
`IsSpectralEstimator (Φ + Δ) v'`, and `‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 < gramSecondEig Φ`, then up
to a global sign `s ∈ {1, -1}`,
`‖v - s • v'‖ ≤ √2 * spectralNorm E / (gramSecondEig Φ - ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2)`. -/
theorem davis_kahan_perturbed_gap_spectralEstimator [Nonempty ν]
    {Φ Δ : Matrix μ ν ℝ} (hcard : 2 ≤ Fintype.card ν) (hgap : gramMinEig Φ < gramSecondEig Φ)
    {v v' : EuclideanSpace ℝ ν} (hv : IsSpectralEstimator Φ v)
    (hv' : IsSpectralEstimator (Φ + Δ) v')
    (hpert : ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 < gramSecondEig Φ) :
    let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • v'‖ ≤
        Real.sqrt 2 * Matrix.spectralNorm E /
          (gramSecondEig Φ - ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2) := by
  intro E
  classical
  let hG := gram_isHermitian Φ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))
  let m : Fin (Fintype.card ν) := ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  let i₀ : ν := e m
  obtain ⟨s₀, hs₀, hv_eq, hj_bound⟩ := spectralEstimator_unique_sign_of_gap hcard hgap hv
  have : Nontrivial ν := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let μ' : ℝ := ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2
  have hδ_pos : 0 < gramSecondEig Φ - μ' := sub_pos.mpr hpert
  have hδ_le_gap : gramSecondEig Φ - μ' ≤ hG.eigengap μ' i₀ := by
    rw [hG.le_eigengap_iff]
    intro j hj
    have hj_ge : gramSecondEig Φ ≤ hG.eigenvalues j := hj_bound j hj
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (Submodule.vecAngle ℝ v' (hG.eigenvectorBasis i₀)) := by
    rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
    exact Submodule.projectionGap_nonneg _ _
  have hparlett := hG.eigengap_mul_sin_vecAngle_le hv'.1 μ' i₀
  have hres := norm_gram_residual_le_spectralNorm_perturbation hv'
  have hmul_sin : (gramSecondEig Φ - μ') * Real.sin (Submodule.vecAngle ℝ v v') ≤
      Matrix.spectralNorm E := by
    have hang : Submodule.vecAngle ℝ v' (hG.eigenvectorBasis i₀) = Submodule.vecAngle ℝ v v' := by
      rw [Submodule.vecAngle_comm ℝ v v', hv_eq, vecAngle_smul_unit_right v' _ hs₀]
    rw [← hang]
    exact (mul_le_mul_of_nonneg_right hδ_le_gap hsin_nonneg).trans (hparlett.trans hres)
  have hsin_le : Real.sin (Submodule.vecAngle ℝ v v') ≤
      Matrix.spectralNorm E / (gramSecondEig Φ - μ') :=
    (le_div_iff₀' hδ_pos).mpr hmul_sin
  obtain ⟨s, hs, hchord⟩ := exists_sign_norm_sub_le_sqrt_two_mul_sin_vecAngle hv.1 hv'.1
  refine ⟨s, hs, hchord.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg 2)

omit [DecidableEq μ] in
/-- **Weyl–Davis–Kahan bound for unit-sphere spectral estimators**: if `2 ≤ Fintype.card ν` and
`spectralNorm E < gramSecondEig Φ - gramMinEig Φ`, then up to a global sign `s ∈ {1, -1}`,
`‖v - s • v'‖ ≤ √2 * spectralNorm E / (gramSecondEig Φ - gramMinEig Φ - spectralNorm E)`. -/
theorem weyl_davis_kahan_spectralEstimator [Nonempty ν]
    {Φ Δ : Matrix μ ν ℝ} (hcard : 2 ≤ Fintype.card ν)
    {v v' : EuclideanSpace ℝ ν} (hv : IsSpectralEstimator Φ v)
    (hv' : IsSpectralEstimator (Φ + Δ) v')
    (hE_lt : Matrix.spectralNorm ((Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ) <
      gramSecondEig Φ - gramMinEig Φ) :
    let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • v'‖ ≤
        Real.sqrt 2 * Matrix.spectralNorm E /
          (gramSecondEig Φ - gramMinEig Φ - Matrix.spectralNorm E) := by
  intro E
  classical
  have hgap : gramMinEig Φ < gramSecondEig Φ := by
    linarith [Matrix.spectralNorm_nonneg E]
  have hweyl : |gramMinEig (Φ + Δ) - gramMinEig Φ| ≤ Matrix.spectralNorm E := by
    let hG := Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian Φ)
    let hG' := Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian (Φ + Δ))
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ ν) = Fintype.card ν := finrank_euclideanSpace
    let m : Fin (Fintype.card ν) := ⟨Fintype.card ν - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    have hw := LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm hG' hG hfin m
    have he1 : hG'.eigenvalues hfin m = gramMinEig (Φ + Δ) := rfl
    have he2 : hG.eigenvalues hfin m = gramMinEig Φ := rfl
    have hEop : LinearMap.toContinuousLinearMap E.toEuclideanLin =
        LinearMap.toContinuousLinearMap
          (((Φ + Δ)ᵀ * (Φ + Δ)).toEuclideanLin - (Φᵀ * Φ).toEuclideanLin) :=
      congrArg LinearMap.toContinuousLinearMap (map_sub Matrix.toEuclideanLin _ _)
    rwa [he1, he2, ← hEop, ← Matrix.spectralNorm_def] at hw
  obtain ⟨hval', _⟩ := isSpectralEstimator_rayleigh_and_eigenvector hv'
  have hμ'_le : ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 ≤ gramMinEig Φ + Matrix.spectralNorm E := by
    rw [hval']
    linarith [(abs_le.mp hweyl).2]
  have hpert : ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 < gramSecondEig Φ := by linarith
  obtain ⟨s, hs, hdk⟩ := davis_kahan_perturbed_gap_spectralEstimator hcard hgap hv hv' hpert
  refine ⟨s, hs, hdk.trans ?_⟩
  have hden_pos : 0 < gramSecondEig Φ - gramMinEig Φ - Matrix.spectralNorm E := sub_pos.mpr hE_lt
  have hden_le : gramSecondEig Φ - gramMinEig Φ - Matrix.spectralNorm E ≤
      gramSecondEig Φ - ‖(Φ + Δ).toEuclideanLin v'‖ ^ 2 := by linarith
  exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg 2) (Matrix.spectralNorm_nonneg E))
    hden_pos hden_le

omit [DecidableEq μ] in
/-- **Unconditional Yu–Wang–Samworth bound for unit-sphere spectral estimators**: whenever
`2 ≤ Fintype.card ν` and `gramMinEig Φ < gramSecondEig Φ`, without any smallness assumption on the
perturbation `Δ`, there exists `s ∈ {1, -1}` such that
`‖v - s • v'‖ ≤ 2 * √2 * spectralNorm E / (gramSecondEig Φ - gramMinEig Φ)`. -/
theorem yu_wang_samworth_spectralEstimator [Nonempty ν]
    {Φ Δ : Matrix μ ν ℝ} (hcard : 2 ≤ Fintype.card ν) (hgap : gramMinEig Φ < gramSecondEig Φ)
    {v v' : EuclideanSpace ℝ ν} (hv : IsSpectralEstimator Φ v)
    (hv' : IsSpectralEstimator (Φ + Δ) v') :
    let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • v'‖ ≤
        2 * Real.sqrt 2 * Matrix.spectralNorm E / (gramSecondEig Φ - gramMinEig Φ) := by
  intro E
  have hgap_pos : 0 < gramSecondEig Φ - gramMinEig Φ := sub_pos.mpr hgap
  by_cases hsmall : 2 * Matrix.spectralNorm E < gramSecondEig Φ - gramMinEig Φ
  · have hE_lt : Matrix.spectralNorm E < gramSecondEig Φ - gramMinEig Φ := by
      linarith [Matrix.spectralNorm_nonneg E]
    obtain ⟨s, hs, hweyl⟩ := weyl_davis_kahan_spectralEstimator hcard hv hv' hE_lt
    refine ⟨s, hs, hweyl.trans ?_⟩
    have hden_half : (gramSecondEig Φ - gramMinEig Φ) / 2 ≤
        gramSecondEig Φ - gramMinEig Φ - Matrix.spectralNorm E := by linarith
    have hhalf_pos : 0 < (gramSecondEig Φ - gramMinEig Φ) / 2 := half_pos hgap_pos
    have hdiv : Real.sqrt 2 * Matrix.spectralNorm E /
          (gramSecondEig Φ - gramMinEig Φ - Matrix.spectralNorm E) ≤
        Real.sqrt 2 * Matrix.spectralNorm E / ((gramSecondEig Φ - gramMinEig Φ) / 2) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (Real.sqrt_nonneg 2) (Matrix.spectralNorm_nonneg E)) hhalf_pos hden_half
    have hdiv_eq : Real.sqrt 2 * Matrix.spectralNorm E / ((gramSecondEig Φ - gramMinEig Φ) / 2) =
        2 * Real.sqrt 2 * Matrix.spectralNorm E / (gramSecondEig Φ - gramMinEig Φ) := by
      field_simp
    exact hdiv.trans_eq hdiv_eq
  · have hlarge : gramSecondEig Φ - gramMinEig Φ ≤ 2 * Matrix.spectralNorm E :=
      le_of_not_gt hsmall
    obtain ⟨s, hs, hchord⟩ := exists_sign_norm_sub_le_sqrt_two_mul_sin_vecAngle hv.1 hv'.1
    have hsin_le_one : Real.sin (Submodule.vecAngle ℝ v v') ≤ 1 := Real.sin_le_one _
    have hchord_le_sqrt2 : ‖v - s • v'‖ ≤ Real.sqrt 2 := by
      calc ‖v - s • v'‖ ≤ Real.sqrt 2 * Real.sin (Submodule.vecAngle ℝ v v') := hchord
        _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hsin_le_one (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 := mul_one _
    have hratio : 1 ≤ 2 * Matrix.spectralNorm E / (gramSecondEig Φ - gramMinEig Φ) :=
      (one_le_div hgap_pos).mpr hlarge
    refine ⟨s, hs, hchord_le_sqrt2.trans ?_⟩
    have hrhs : Real.sqrt 2 * (2 * Matrix.spectralNorm E / (gramSecondEig Φ - gramMinEig Φ)) =
        2 * Real.sqrt 2 * Matrix.spectralNorm E / (gramSecondEig Φ - gramMinEig Φ) := by
      ring
    have hm := mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg 2)
    rw [mul_one] at hm
    exact hm.trans_eq hrhs

end SpectralEstimator

/-! ### 2. Strongly Convex Quadratic GD & Inexact Projected Gradient Descent -/

section QuadraticAndInexactPGD

variable {ι : Type*} [Fintype ι]

/-- Gradient `H u + b` of a quadratic inner-level objective `(1/2) ⟪u, H u⟫ + ⟪b, u⟫ + c` on
`EuclideanSpace ℝ ι`. -/
def quadraticGrad (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  H u + b

omit [Fintype ι] in
/-- Definitional unfolding of `quadraticGrad`. -/
theorem quadraticGrad_def (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b u : EuclideanSpace ℝ ι) : quadraticGrad H b u = H u + b := rfl

omit [Fintype ι] in
@[simp, grind =]
theorem quadraticGrad_apply (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b u : EuclideanSpace ℝ ι) : quadraticGrad H b u = H u + b := rfl

/-- Constant-stepsize gradient descent iterates `u_{i+1} = u_i - β • (H u_i + b)` for the quadratic
inner-level problem. -/
def quadraticGDIter (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (β : ℝ) (u₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => u₀
  | i + 1 => quadraticGDIter H b β u₀ i - β • quadraticGrad H b (quadraticGDIter H b β u₀ i)

omit [Fintype ι] in
/-- Definitional base case of `quadraticGDIter`. -/
@[simp, grind =]
theorem quadraticGDIter_zero (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (β : ℝ) (u₀ : EuclideanSpace ℝ ι) :
    quadraticGDIter H b β u₀ 0 = u₀ := rfl

omit [Fintype ι] in
/-- Definitional step recurrence of `quadraticGDIter`. -/
@[simp, grind =]
theorem quadraticGDIter_succ (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (β : ℝ) (u₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    quadraticGDIter H b β u₀ (i + 1) =
      quadraticGDIter H b β u₀ i - β • quadraticGrad H b (quadraticGDIter H b β u₀ i) := rfl

/-- **Existence, uniqueness, and strong-convexity error bound** for a strongly monotone linear
operator `H` on `EuclideanSpace ℝ ι`: there exists a unique `uStar` with `quadraticGrad H b uStar =
0`, and every `u` satisfies `‖u - uStar‖ ≤ ‖quadraticGrad H b u‖ / μ`. -/
theorem existsUnique_quadraticGrad_eq_zero
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ ⟪x, H x⟫_ℝ)
    (b : EuclideanSpace ℝ ι) :
    ∃! uStar : EuclideanSpace ℝ ι, quadraticGrad H b uStar = 0 := by
  have hinj : Function.Injective (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 := hstrong x
    have hx' : H x = 0 := hx
    rw [hx', inner_zero_right] at h0
    have hsq : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h0 hμ
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖x‖)))
  have hsurj : Function.Surjective (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨uStar, huStar⟩ := hsurj (-b)
  have huStar' : H uStar = -b := huStar
  refine ⟨uStar, ?_, fun u hu ↦ ?_⟩
  · change H uStar + b = 0
    rw [huStar', neg_add_cancel]
  · apply hinj
    change H u = H uStar
    change H u + b = 0 at hu
    rw [huStar']
    exact add_eq_zero_iff_eq_neg.mp hu

/-- Strong-convexity residual error bound `‖u - uStar‖ ≤ ‖quadraticGrad H b u‖ / μ` relative to a
stationary point `H uStar + b = 0`. -/
theorem norm_sub_le_norm_quadraticGrad_div
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ ⟪x, H x⟫_ℝ)
    {b uStar : EuclideanSpace ℝ ι} (huStar : quadraticGrad H b uStar = 0)
    (u : EuclideanSpace ℝ ι) :
    ‖u - uStar‖ ≤ ‖quadraticGrad H b u‖ / μ := by
  have hdiff : quadraticGrad H b u = H (u - uStar) := by
    rw [quadraticGrad_apply, map_sub]
    rw [quadraticGrad_apply] at huStar
    have hHuStar : H uStar = -b := add_eq_zero_iff_eq_neg.mp huStar
    rw [hHuStar, sub_neg_eq_add]
  have h1 : μ * ‖u - uStar‖ ^ 2 ≤ ‖quadraticGrad H b u‖ * ‖u - uStar‖ := by
    calc μ * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, H (u - uStar)⟫_ℝ := hstrong (u - uStar)
      _ = ⟪u - uStar, quadraticGrad H b u⟫_ℝ := by rw [← hdiff]
      _ ≤ ‖u - uStar‖ * ‖quadraticGrad H b u‖ := real_inner_le_norm _ _
      _ = ‖quadraticGrad H b u‖ * ‖u - uStar‖ := mul_comm _ _
  rw [le_div_iff₀' hμ]
  rcases eq_or_lt_of_le (norm_nonneg (u - uStar)) with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · nlinarith

private lemma opNorm_id_sub_smul_selfAdjoint_lt_one
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hH : IsSelfAdjoint H)
    {μ L β : ℝ} (hμ : 0 < μ) (hstrong : ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ ⟪x, H x⟫_ℝ)
    (hsmooth : ∀ x : EuclideanSpace ℝ ι, ⟪x, H x⟫_ℝ ≤ L * ‖x‖ ^ 2)
    (hβ_pos : 0 < β) (hβ_lt : β < 2 / L) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : EuclideanSpace ℝ ι,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - β • H) x‖ ≤ ρ * ‖x‖ := by
  classical
  let M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := ContinuousLinearMap.id ℝ _ - β • H
  by_cases hempty : IsEmpty ι
  · refine ⟨0, le_rfl, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨i₀⟩ := hempty
    let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hL_ge_μ : μ ≤ L := by
      have h1 := hstrong e₀
      have h2 := hsmooth e₀
      rw [he₀, one_pow, mul_one] at h1 h2
      exact h1.trans h2
    have hL_pos : 0 < L := lt_of_lt_of_le hμ hL_ge_μ
    let ρ := max |1 - β * μ| |1 - β * L|
    have hρ_nonneg : 0 ≤ ρ := le_max_of_le_left (abs_nonneg _)
    have hβL_lt_two : β * L < 2 := (lt_div_iff₀ hL_pos).mp hβ_lt
    have hβμ_pos : 0 < β * μ := mul_pos hβ_pos hμ
    have hβμ_le_βL : β * μ ≤ β * L := mul_le_mul_of_nonneg_left hL_ge_μ hβ_pos.le
    have habs1 : |1 - β * μ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs2 : |1 - β * L| < 1 := abs_lt.mpr ⟨by linarith, by linarith [mul_pos hβ_pos hL_pos]⟩
    have hρ_lt_one : ρ < 1 := max_lt habs1 habs2
    have hMsymm : (M : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
      intro x y
      have hHsymm : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := fun u v ↦ by
        have hadj : ContinuousLinearMap.adjoint H = H := hH
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
      change ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ
      dsimp [M]
      rw [sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        smul_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hHsymm x y]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
    let b := hMsymm.eigenvectorBasis hfin
    refine ⟨ρ, hρ_nonneg, hρ_lt_one, fun x ↦ ?_⟩
    have hsq : ‖(M : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) x‖ ^ 2 ≤ (ρ * ‖x‖) ^ 2 := by
      rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ b
        (fun i ↦ hMsymm.apply_eigenvectorBasis hfin i) x, mul_pow]
      have hnorm : ∑ i : Fin (Fintype.card ι), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
        simp_rw [b.repr_apply_apply]
        exact b.sum_sq_norm_inner_right x
      rw [← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hbi_norm : ‖b i‖ = 1 := b.norm_eq_one i
      have hMbi : ⟪b i, M (b i)⟫_ℝ = hMsymm.eigenvalues hfin i := by
        change ⟪b i, (M : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (b i)⟫_ℝ = _
        rw [hMsymm.apply_eigenvectorBasis hfin i, RCLike.real_smul_eq_coe_smul (K := ℝ),
          real_inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one]
        rfl
      have hMbi_expand : ⟪b i, M (b i)⟫_ℝ = 1 - β * ⟪b i, H (b i)⟫_ℝ := by
        dsimp [M]
        rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm, one_pow]
      have hlow : μ ≤ ⟪b i, H (b i)⟫_ℝ := by simpa [hbi_norm] using hstrong (b i)
      have hhigh : ⟪b i, H (b i)⟫_ℝ ≤ L := by simpa [hbi_norm] using hsmooth (b i)
      have heig_le : |hMsymm.eigenvalues hfin i| ≤ ρ := by
        rw [← hMbi, hMbi_expand]
        have h1 : 1 - β * L ≤ 1 - β * ⟪b i, H (b i)⟫_ℝ := by nlinarith
        have h2 : 1 - β * ⟪b i, H (b i)⟫_ℝ ≤ 1 - β * μ := by nlinarith
        have hl1 : -ρ ≤ 1 - β * L := by
          have : |1 - β * L| ≤ ρ := le_max_right _ _
          linarith [(abs_le.mp this).1]
        have hu1 : 1 - β * μ ≤ ρ := by
          have : |1 - β * μ| ≤ ρ := le_max_left _ _
          linarith [(abs_le.mp this).2]
        exact abs_le.mpr ⟨hl1.trans h1, h2.trans hu1⟩
      have hpow : |(hMsymm.eigenvalues hfin i : ℝ)| ^ 2 ≤ ρ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) heig_le 2
      change ‖(hMsymm.eigenvalues hfin i : ℝ)‖ ^ 2 ≤ ρ ^ 2
      rw [Real.norm_eq_abs]
      exact hpow
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ_nonneg (norm_nonneg x))).mp hsq

/-- **Finite termination of the quadratic gradient descent inner `WHILE` loop**: for self-adjoint
`H` satisfying `μ ‖x‖² ≤ ⟪x, H x⟫ ≤ L ‖x‖²` (`0 < μ`), step size `0 < β < 2 / L`, and tolerance
`0 < ε`, there exists `i : ℕ` such that `‖quadraticGrad H b (quadraticGDIter H b β u₀ i)‖ < ε`. -/
theorem exists_norm_quadraticGrad_iter_lt
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hH : IsSelfAdjoint H)
    {μ L β ε : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ ⟪x, H x⟫_ℝ)
    (hsmooth : ∀ x : EuclideanSpace ℝ ι, ⟪x, H x⟫_ℝ ≤ L * ‖x‖ ^ 2)
    (hβ_pos : 0 < β) (hβ_lt : β < 2 / L) (hε : 0 < ε)
    (b u₀ : EuclideanSpace ℝ ι) :
    ∃ i : ℕ, ‖quadraticGrad H b (quadraticGDIter H b β u₀ i)‖ < ε := by
  obtain ⟨ρ, hρ_nn, hρ_lt, hcontr⟩ :=
    opNorm_id_sub_smul_selfAdjoint_lt_one hH hμ hstrong hsmooth hβ_pos hβ_lt
  let M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := ContinuousLinearMap.id ℝ _ - β • H
  have hgrad_step : ∀ i : ℕ,
      quadraticGrad H b (quadraticGDIter H b β u₀ (i + 1)) =
        M (quadraticGrad H b (quadraticGDIter H b β u₀ i)) := by
    intro i
    set g := quadraticGrad H b (quadraticGDIter H b β u₀ i)
    rw [quadraticGDIter_succ, quadraticGrad_apply, map_sub, map_smul]
    change H (quadraticGDIter H b β u₀ i) - β • H g + b =
      (H (quadraticGDIter H b β u₀ i) + b) - β • H g
    abel
  have hbound : ∀ i : ℕ,
      ‖quadraticGrad H b (quadraticGDIter H b β u₀ i)‖ ≤
        ρ ^ i * ‖quadraticGrad H b u₀‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hgrad_step i, pow_succ']
      calc ‖M (quadraticGrad H b (quadraticGDIter H b β u₀ i))‖
          ≤ ρ * ‖quadraticGrad H b (quadraticGDIter H b β u₀ i)‖ := hcontr _
        _ ≤ ρ * (ρ ^ i * ‖quadraticGrad H b u₀‖) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ * ρ ^ i * ‖quadraticGrad H b u₀‖ := (mul_assoc _ _ _).symm
  have htend : Filter.Tendsto (fun i : ℕ ↦ ρ ^ i * ‖quadraticGrad H b u₀‖)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const ‖quadraticGrad H b u₀‖
  have hev : ∀ᶠ i in Filter.atTop, ρ ^ i * ‖quadraticGrad H b u₀‖ < ε :=
    htend.eventually (gt_mem_nhds hε)
  obtain ⟨i, hi⟩ := hev.exists
  exact ⟨i, (hbound i).trans_lt hi⟩

private lemma smooth_descent_on_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hconv : Convex ℝ D) {S : E → ℝ} {gradS : E → E} {Ls : ℝ}
    (hgrad : ∀ x ∈ D, HasGradientAt S (gradS x) x)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖gradS x - gradS y‖ ≤ Ls * ‖x - y‖)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    S y ≤ S x + ⟪gradS x, y - x⟫_ℝ + (Ls / 2) * ‖y - x‖ ^ 2 := by
  let d := y - x
  let g : ℝ → E := fun t ↦ x + t • d
  let φ : ℝ → ℝ := fun t ↦ S (g t) - S x - t * ⟪gradS x, d⟫_ℝ
  let B : ℝ → ℝ := fun t ↦ (Ls / 2) * t ^ 2 * ‖d‖ ^ 2
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ D := fun t ht ↦ by
    have hrw : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [show g t = (1 - t) • x + t • y from hrw]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g d t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).smul_const d).const_add x
    simpa only [id_eq, one_smul] using h1
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradS (g t) - gradS x, d⟫_ℝ) t := fun t ht ↦ by
    have hS_deriv : HasDerivAt (S ∘ g) ⟪gradS (g t), d⟫_ℝ t := by
      have hf := (hgrad (g t) (hseg t ht)).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt t (hg_deriv t)
      simpa only [InnerProductSpace.toDual_apply_apply] using hcomp
    have hlin_deriv : HasDerivAt (fun s : ℝ ↦ s * ⟪gradS x, d⟫_ℝ) ⟪gradS x, d⟫_ℝ t := by
      have h1 := (hasDerivAt_id t).mul_const ⟪gradS x, d⟫_ℝ
      simpa only [id_eq, one_mul] using h1
    have hsub := (hS_deriv.sub_const (S x)).sub hlin_deriv
    have hsub' : HasDerivAt φ (⟪gradS (g t), d⟫_ℝ - ⟪gradS x, d⟫_ℝ) t := hsub
    rwa [← inner_sub_left] at hsub'
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (Ls * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hm := (hpow.const_mul (Ls / 2)).mul_const (‖d‖ ^ 2)
    convert hm using 1
    ring
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Set.Icc 0 1) :=
    fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ⟪gradS (g t) - gradS x, d⟫_ℝ ≤ Ls * t * ‖d‖ ^ 2 := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hgt_sub : g t - x = t • d := by simp [g]
    calc ⟪gradS (g t) - gradS x, d⟫_ℝ
        ≤ ‖gradS (g t) - gradS x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ (Ls * ‖g t - x‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hlip (g t) (hseg t ht_icc) x hx) (norm_nonneg d)
      _ = (Ls * (t * ‖d‖)) * ‖d‖ := by
          rw [hgt_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ = Ls * t * ‖d‖ ^ 2 := by ring
  have h0 : φ 0 ≤ B 0 := by simp [φ, g, B]
  have h1 := image_le_of_deriv_right_le_deriv_boundary hφ_cont
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hB_cont (fun t _ ↦ (hB_deriv t).hasDerivWithinAt) hbound
    (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = y := by simp [g, d]
  dsimp only [φ, B] at h1
  rw [hg1, one_mul, one_pow, mul_one] at h1
  linarith

private lemma inexact_projectedGD_mem_all
    {D : Set (EuclideanSpace ℝ ι)} (hD_ne : D.Nonempty) (hD_cpt : IsCompact D)
    (hD_conv : Convex ℝ D) {gradS : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ : ℝ} {θ e : ℕ → EuclideanSpace ℝ ι} (hθ0 : θ 0 ∈ D)
    (hstep : ∀ k, θ (k + 1) = Optimization.metricProj D (θ k - γ • (gradS (θ k) + e k))) :
    ∀ k, θ k ∈ D := by
  intro k
  induction k with
  | zero => exact hθ0
  | succ k _ =>
    rw [hstep k]
    exact Optimization.metricProj_mem hD_ne hD_cpt.isClosed hD_conv _

/-- **Outer inexact projected gradient descent — summable squared steps and vanishing step length**
(Pedregosa 2016): on a nonempty compact convex set `D ⊆ EuclideanSpace ℝ ι`, for an `Ls`-smooth
objective `S` with step size `0 < γ < 2 / Ls` and summable gradient errors `∑ ‖e k‖ < ∞`, the
iterates `θ (k + 1) = metricProj D (θ k - γ • (gradS (θ k) + e k))` satisfy
`Summable (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2)` and `‖θ (k + 1) - θ k‖ → 0`. -/
theorem inexact_projectedGD_summable_sq_and_tendsto_step
    {D : Set (EuclideanSpace ℝ ι)} (hD_ne : D.Nonempty) (hD_cpt : IsCompact D)
    (hD_conv : Convex ℝ D) {S : EuclideanSpace ℝ ι → ℝ}
    {gradS : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ls γ : ℝ} (hLs : 0 < Ls)
    (hgrad : ∀ x ∈ D, HasGradientAt S (gradS x) x)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖gradS x - gradS y‖ ≤ Ls * ‖x - y‖)
    (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / Ls)
    {θ e : ℕ → EuclideanSpace ℝ ι} (hθ0 : θ 0 ∈ D)
    (hstep : ∀ k, θ (k + 1) = Optimization.metricProj D (θ k - γ • (gradS (θ k) + e k)))
    (he : Summable (fun k ↦ ‖e k‖)) :
    Summable (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖) Filter.atTop (𝓝 0) := by
  have hmem : ∀ k, θ k ∈ D := inexact_projectedGD_mem_all hD_ne hD_cpt hD_conv hθ0 hstep
  obtain ⟨R, hR⟩ := hD_cpt.isBounded.subset_closedBall (θ 0)
  have hstep_bdd : ∀ k, ‖θ (k + 1) - θ k‖ ≤ 2 * R := fun k ↦ by
    have h1 : dist (θ (k + 1)) (θ 0) ≤ R := Metric.mem_closedBall.mp (hR (hmem (k + 1)))
    have h2 : dist (θ k) (θ 0) ≤ R := Metric.mem_closedBall.mp (hR (hmem k))
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (θ (k + 1)) (θ k) (θ 0)]
  have hS_cont : ContinuousOn S D :=
    fun x hx ↦ (hgrad x hx).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := hD_cpt.exists_isMinOn hD_ne hS_cont
  let c : ℝ := 1 / γ - Ls / 2
  have hc_pos : 0 < c := by
    dsimp [c]
    have hγLs : γ * Ls < 2 := (lt_div_iff₀ hLs).mp hγ_lt
    have : Ls / 2 < 1 / γ := by
      rw [div_lt_div_iff₀ zero_lt_two hγ_pos]
      linarith
    linarith
  have hone_step : ∀ k, c * ‖θ (k + 1) - θ k‖ ^ 2 ≤
      (S (θ k) - S (θ (k + 1))) + (2 * R) * ‖e k‖ := fun k ↦ by
    have hdesc := smooth_descent_on_convex hD_conv hgrad hlip (hmem k) (hmem (k + 1))
    have hproj := Optimization.inner_neg_smul_metricProj_le hD_cpt.isClosed hD_conv
      (hmem k) (gradS (θ k) + e k) hγ_pos
    rw [← hstep k, inner_add_left] at hproj
    have herr : -⟪e k, θ (k + 1) - θ k⟫_ℝ ≤ (2 * R) * ‖e k‖ := by
      have hcs : |⟪e k, θ (k + 1) - θ k⟫_ℝ| ≤ ‖e k‖ * ‖θ (k + 1) - θ k‖ :=
        abs_real_inner_le_norm _ _
      have hl : -⟪e k, θ (k + 1) - θ k⟫_ℝ ≤ ‖e k‖ * ‖θ (k + 1) - θ k‖ := by
        linarith [(abs_le.mp hcs).1]
      exact hl.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hstep_bdd k) (norm_nonneg (e k)))
    have hinner_grad : ⟪gradS (θ k), θ (k + 1) - θ k⟫_ℝ ≤
        -(1 / γ) * ‖θ (k + 1) - θ k‖ ^ 2 + (2 * R) * ‖e k‖ := by linarith
    dsimp [c]
    nlinarith
  have hsum_sq : Summable (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2) := by
    have hsum_c : Summable (fun k ↦ c * ‖θ (k + 1) - θ k‖ ^ 2) := by
      refine summable_of_sum_range_le (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _))
        (c := (S (θ 0) - S xMin) + (2 * R) * ∑' k, ‖e k‖) fun N ↦ ?_
      have htel : ∑ k ∈ Finset.range N, (S (θ k) - S (θ (k + 1))) = S (θ 0) - S (θ N) := by
        simpa only [sub_neg_eq_add] using
          (Finset.sum_range_sub' (fun k ↦ S (θ k)) N)
      calc ∑ k ∈ Finset.range N, c * ‖θ (k + 1) - θ k‖ ^ 2
          ≤ ∑ k ∈ Finset.range N, ((S (θ k) - S (θ (k + 1))) + (2 * R) * ‖e k‖) :=
            Finset.sum_le_sum fun k _ ↦ hone_step k
        _ = (S (θ 0) - S (θ N)) + (2 * R) * ∑ k ∈ Finset.range N, ‖e k‖ := by
            rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum]
        _ ≤ (S (θ 0) - S xMin) + (2 * R) * ∑' k, ‖e k‖ := by
            have hmin : S xMin ≤ S (θ N) := hxMin_le (hmem N)
            have hR_nn : 0 ≤ 2 * R := by
              have := norm_nonneg (θ 1 - θ 0)
              linarith [hstep_bdd 0]
            have hpart : ∑ k ∈ Finset.range N, ‖e k‖ ≤ ∑' k, ‖e k‖ :=
              he.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
            linarith [mul_le_mul_of_nonneg_left hpart hR_nn]
    simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹
  have htend_sq : Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2) Filter.atTop (𝓝 0) :=
    hsum_sq.tendsto_atTop_zero
  have htend_norm : Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖) Filter.atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsum_sq, htend_norm⟩

/-- **Outer inexact projected gradient descent — vanishing exact proximal residual and projected
gradient**: under the hypotheses of `inexact_projectedGD_summable_sq_and_tendsto_step`, both the
exact proximal residual `‖θ k - metricProj D (θ k - γ • gradS (θ k))‖` and the projected gradient
norm `‖Optimization.projectedGradient D (gradS (θ k)) (θ k)‖` converge to `0`. -/
theorem inexact_projectedGD_tendsto_projectedGradient
    {D : Set (EuclideanSpace ℝ ι)} (hD_ne : D.Nonempty) (hD_cpt : IsCompact D)
    (hD_conv : Convex ℝ D) {S : EuclideanSpace ℝ ι → ℝ}
    {gradS : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ls γ : ℝ} (hLs : 0 < Ls)
    (hgrad : ∀ x ∈ D, HasGradientAt S (gradS x) x)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖gradS x - gradS y‖ ≤ Ls * ‖x - y‖)
    (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / Ls)
    {θ e : ℕ → EuclideanSpace ℝ ι} (hθ0 : θ 0 ∈ D)
    (hstep : ∀ k, θ (k + 1) = Optimization.metricProj D (θ k - γ • (gradS (θ k) + e k)))
    (he : Summable (fun k ↦ ‖e k‖)) :
    Filter.Tendsto
        (fun k ↦ ‖θ k - Optimization.metricProj D (θ k - γ • gradS (θ k))‖)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun k ↦ ‖Optimization.projectedGradient D (gradS (θ k)) (θ k)‖)
        Filter.atTop (𝓝 0) := by
  have hmem : ∀ k, θ k ∈ D := inexact_projectedGD_mem_all hD_ne hD_cpt hD_conv hθ0 hstep
  obtain ⟨_, htend_step⟩ := inexact_projectedGD_summable_sq_and_tendsto_step hD_ne hD_cpt
    hD_conv hLs hgrad hlip hγ_pos hγ_lt hθ0 hstep he
  have htend_e : Filter.Tendsto (fun k ↦ ‖e k‖) Filter.atTop (𝓝 0) := he.tendsto_atTop_zero
  have hprox_bound : ∀ k,
      ‖θ k - Optimization.metricProj D (θ k - γ • gradS (θ k))‖ ≤
        ‖θ (k + 1) - θ k‖ + γ * ‖e k‖ := fun k ↦ by
    let pExact := Optimization.metricProj D (θ k - γ • gradS (θ k))
    have hnonexp : ‖θ (k + 1) - pExact‖ ≤ γ * ‖e k‖ := by
      rw [hstep k]
      have hlip_proj := (Optimization.lipschitzWith_one_metricProj D).dist_le_mul
        (θ k - γ • (gradS (θ k) + e k)) (θ k - γ • gradS (θ k))
      simp only [dist_eq_norm] at hlip_proj
      have hdiff : (θ k - γ • (gradS (θ k) + e k)) - (θ k - γ • gradS (θ k)) = -(γ • e k) := by
        rw [smul_add]
        abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos] at hlip_proj
      change ‖Optimization.metricProj D (θ k - γ • (gradS (θ k) + e k)) - pExact‖ ≤
        (1 : ℝ) * (γ * ‖e k‖) at hlip_proj
      rwa [one_mul] at hlip_proj
    calc ‖θ k - pExact‖
        = ‖(θ k - θ (k + 1)) + (θ (k + 1) - pExact)‖ := by congr 1; abel
      _ ≤ ‖θ k - θ (k + 1)‖ + ‖θ (k + 1) - pExact‖ := norm_add_le _ _
      _ = ‖θ (k + 1) - θ k‖ + ‖θ (k + 1) - pExact‖ := by rw [norm_sub_rev]
      _ ≤ ‖θ (k + 1) - θ k‖ + γ * ‖e k‖ := add_le_add le_rfl hnonexp
  have htend_rhs : Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖ + γ * ‖e k‖)
      Filter.atTop (𝓝 0) := by
    simpa using htend_step.add (htend_e.const_mul γ)
  have htend_prox : Filter.Tendsto
      (fun k ↦ ‖θ k - Optimization.metricProj D (θ k - γ • gradS (θ k))‖)
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hprox_bound htend_rhs
  have hnorm_pg_le : ∀ {x : EuclideanSpace ℝ ι}, x ∈ D →
      ∀ g w : EuclideanSpace ℝ ι, w ∈ Optimization.normalCone D x →
        ‖Optimization.projectedGradient D g x‖ ≤ ‖-g - w‖ := by
    intro x hx g w hw
    let T := Optimization.bouligandTangentCone D x
    let N := Optimization.normalCone D x
    have hT_ne : T.Nonempty := ⟨0, Optimization.zero_mem_bouligandTangentCone hx⟩
    have hT_cl : IsClosed T := Optimization.isClosed_bouligandTangentCone D x
    have hT_conv : Convex ℝ T := Optimization.convex_bouligandTangentCone hD_conv hx
    have hT_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ T, c • u ∈ T :=
      fun _ hc _ hu ↦ Optimization.smul_mem_bouligandTangentCone hD_conv hx hc hu
    have hpol : Optimization.polarCone T = N :=
      Optimization.polarCone_bouligandTangentCone_eq_normalCone hD_conv hx
    have hmoreau := Optimization.add_polarCone_metricProj_eq_self hT_ne hT_cl hT_conv hT_cone (-g)
    rw [hpol, ← Optimization.projectedGradient_def] at hmoreau
    let pN := Optimization.metricProj N (-g)
    have hpg_eq : Optimization.projectedGradient D g x = -g - pN :=
      eq_sub_of_add_eq hmoreau
    have hobtuse : ⟪-g - pN, w - pN⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero ⟨w, hw⟩ (Optimization.isClosed_normalCone D x)
        (Optimization.convex_normalCone D x) (-g) hw
    have hpyth : ‖-g - pN‖ ^ 2 ≤ ‖-g - w‖ ^ 2 := by
      have hsplit : -g - w = (-g - pN) + (pN - w) := by abel
      have hneg : ⟪-g - pN, pN - w⟫_ℝ = -⟪-g - pN, w - pN⟫_ℝ := by
        rw [show pN - w = -(w - pN) by abel, inner_neg_right]
      rw [hsplit, norm_add_sq_real, hneg]
      nlinarith [sq_nonneg ‖pN - w‖]
    rw [hpg_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpyth
  have hpg_succ_le : ∀ k,
      ‖Optimization.projectedGradient D (gradS (θ (k + 1))) (θ (k + 1))‖ ≤
        (Ls + γ⁻¹) * ‖θ (k + 1) - θ k‖ + ‖e k‖ := fun k ↦ by
    let z := θ k - γ • (gradS (θ k) + e k)
    have hz_mem : z - θ (k + 1) ∈ Optimization.normalCone D (θ (k + 1)) := by
      refine ⟨hmem (k + 1), fun y hy ↦ ?_⟩
      rw [hstep k]
      exact Optimization.inner_sub_metricProj_le_zero hD_ne hD_cpt.isClosed hD_conv z hy
    have hw_mem : γ⁻¹ • (z - θ (k + 1)) ∈ Optimization.normalCone D (θ (k + 1)) :=
      Optimization.smul_mem_normalCone (inv_nonneg.mpr hγ_pos.le) hz_mem
    have hle := hnorm_pg_le (hmem (k + 1)) (gradS (θ (k + 1))) (γ⁻¹ • (z - θ (k + 1))) hw_mem
    have hrew : -gradS (θ (k + 1)) - γ⁻¹ • (z - θ (k + 1)) =
        (gradS (θ k) - gradS (θ (k + 1))) - γ⁻¹ • (θ k - θ (k + 1)) + e k := by
      have hz_sub : z - θ (k + 1) = (θ k - θ (k + 1)) - γ • (gradS (θ k) + e k) := by
        dsimp [z]
        abel
      rw [hz_sub, smul_sub, inv_smul_smul₀ hγ_pos.ne']
      abel
    rw [hrew] at hle
    refine hle.trans ?_
    have htri1 : ‖(gradS (θ k) - gradS (θ (k + 1))) - γ⁻¹ • (θ k - θ (k + 1)) + e k‖ ≤
        ‖gradS (θ k) - gradS (θ (k + 1))‖ + ‖γ⁻¹ • (θ k - θ (k + 1))‖ + ‖e k‖ := by
      have h1 := norm_add_le ((gradS (θ k) - gradS (θ (k + 1))) - γ⁻¹ • (θ k - θ (k + 1))) (e k)
      have h2 := norm_sub_le (gradS (θ k) - gradS (θ (k + 1))) (γ⁻¹ • (θ k - θ (k + 1)))
      linarith
    have hgrad_step : ‖gradS (θ k) - gradS (θ (k + 1))‖ ≤ Ls * ‖θ (k + 1) - θ k‖ := by
      simpa only [norm_sub_rev] using hlip (θ k) (hmem k) (θ (k + 1)) (hmem (k + 1))
    have hsmul_step : ‖γ⁻¹ • (θ k - θ (k + 1))‖ = γ⁻¹ * ‖θ (k + 1) - θ k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ_pos), norm_sub_rev]
    linarith
  have htend_pg_rhs : Filter.Tendsto (fun k ↦ (Ls + γ⁻¹) * ‖θ (k + 1) - θ k‖ + ‖e k‖)
      Filter.atTop (𝓝 0) := by
    simpa using (htend_step.const_mul (Ls + γ⁻¹)).add htend_e
  have htend_pg_succ : Filter.Tendsto
      (fun k ↦ ‖Optimization.projectedGradient D (gradS (θ (k + 1))) (θ (k + 1))‖)
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hpg_succ_le htend_pg_rhs
  exact ⟨htend_prox, (Filter.tendsto_add_atTop_iff_nat 1).mp htend_pg_succ⟩

/-- **Outer inexact projected gradient descent — existence and stationarity of cluster points**:
under the hypotheses of `inexact_projectedGD_summable_sq_and_tendsto_step`, `θ` admits at least one
cluster point in `D`, and every cluster point `θStar` satisfies `θStar ∈ D` and the first-order
variational stationarity inequality `∀ y ∈ D, 0 ≤ ⟪gradS θStar, y - θStar⟫_ℝ`. -/
theorem inexact_projectedGD_clusterPt_stationary
    {D : Set (EuclideanSpace ℝ ι)} (hD_ne : D.Nonempty) (hD_cpt : IsCompact D)
    (hD_conv : Convex ℝ D) {S : EuclideanSpace ℝ ι → ℝ}
    {gradS : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ls γ : ℝ} (hLs : 0 < Ls)
    (hgrad : ∀ x ∈ D, HasGradientAt S (gradS x) x)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖gradS x - gradS y‖ ≤ Ls * ‖x - y‖)
    (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / Ls)
    {θ e : ℕ → EuclideanSpace ℝ ι} (hθ0 : θ 0 ∈ D)
    (hstep : ∀ k, θ (k + 1) = Optimization.metricProj D (θ k - γ • (gradS (θ k) + e k)))
    (he : Summable (fun k ↦ ‖e k‖)) :
    (∃ θStar ∈ D, MapClusterPt θStar Filter.atTop θ) ∧
      ∀ θStar : EuclideanSpace ℝ ι, MapClusterPt θStar Filter.atTop θ →
        θStar ∈ D ∧ ∀ y ∈ D, 0 ≤ ⟪gradS θStar, y - θStar⟫_ℝ := by
  have hmem : ∀ k, θ k ∈ D := inexact_projectedGD_mem_all hD_ne hD_cpt hD_conv hθ0 hstep
  obtain ⟨htend_prox, _⟩ := inexact_projectedGD_tendsto_projectedGradient hD_ne hD_cpt
    hD_conv hLs hgrad hlip hγ_pos hγ_lt hθ0 hstep he
  obtain ⟨θ₀, hθ₀_mem, φ₀, hφ₀_mono, hφ₀_tend⟩ := hD_cpt.isSeqCompact hmem
  have hexists : ∃ θStar ∈ D, MapClusterPt θStar Filter.atTop θ :=
    ⟨θ₀, hθ₀_mem, hφ₀_tend.mapClusterPt.of_comp hφ₀_mono.tendsto_atTop⟩
  refine ⟨hexists, fun θStar hclust ↦ ?_⟩
  have hθStar_mem : θStar ∈ D :=
    hD_cpt.isClosed.mem_of_mapClusterPt hclust (Filter.Eventually.of_forall hmem)
  obtain ⟨φ, hφ_mono, hθφ_tend⟩ := MapClusterPt.tendsto_subseq hclust
  have hgrad_cont : ContinuousOn gradS D := by
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    refine ⟨δ / Ls, div_pos hδ hLs, fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖gradS y - gradS x‖ ≤ Ls * ‖y - x‖ := hlip y hy x hx
      _ < Ls * (δ / Ls) := mul_lt_mul_of_pos_left hdist hLs
      _ = δ := mul_div_cancel₀ δ hLs.ne'
  have hgrad_tend : Filter.Tendsto (fun n ↦ gradS (θ (φ n))) Filter.atTop (𝓝 (gradS θStar)) :=
    (hgrad_cont θStar hθStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθφ_tend
        (Filter.Eventually.of_forall fun n ↦ hmem (φ n)))
  have harg_tend : Filter.Tendsto (fun n ↦ θ (φ n) - γ • gradS (θ (φ n))) Filter.atTop
      (𝓝 (θStar - γ • gradS θStar)) :=
    hθφ_tend.sub (hgrad_tend.const_smul γ)
  have hproj_tend : Filter.Tendsto
      (fun n ↦ ‖θ (φ n) - Optimization.metricProj D (θ (φ n) - γ • gradS (θ (φ n)))‖)
      Filter.atTop (𝓝 ‖θStar - Optimization.metricProj D (θStar - γ • gradS θStar)‖) :=
    (hθφ_tend.sub ((Optimization.continuous_metricProj D).tendsto _ |>.comp harg_tend)).norm
  have hproj_zero : Filter.Tendsto
      (fun n ↦ ‖θ (φ n) - Optimization.metricProj D (θ (φ n) - γ • gradS (θ (φ n)))‖)
      Filter.atTop (𝓝 0) :=
    htend_prox.comp hφ_mono.tendsto_atTop
  have hfp : Optimization.metricProj D (θStar - γ • gradS θStar) = θStar :=
    (sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hproj_tend hproj_zero))).symm
  have htfae := Optimization.criticality_tfae hD_cpt.isClosed hD_conv hθStar_mem (γ • gradS θStar)
  have hvi_γ : ∀ y ∈ D, 0 ≤ ⟪γ • gradS θStar, y - θStar⟫_ℝ := (htfae.out 1 2).mp hfp
  refine ⟨hθStar_mem, fun y hy ↦ ?_⟩
  have h := hvi_γ y hy
  rw [real_inner_smul_left] at h
  exact nonneg_of_mul_nonneg_right h hγ_pos

/-- **Interior convergence corollary for inexact projected gradient descent**: if the iterates `θ k`
eventually remain uniformly inside `D` (`∃ δ > 0, ∀ᶠ k in Filter.atTop, Metric.ball (θ k) δ ⊆ D`),
then the unprojected gradient norms vanish (`Filter.Tendsto (fun k ↦ ‖gradS (θ k)‖) atTop (𝓝 0)`).
-/
theorem inexact_projectedGD_tendsto_grad_of_eventually_ball_subset
    {D : Set (EuclideanSpace ℝ ι)} (hD_ne : D.Nonempty) (hD_cpt : IsCompact D)
    (hD_conv : Convex ℝ D) {S : EuclideanSpace ℝ ι → ℝ}
    {gradS : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Ls γ : ℝ} (hLs : 0 < Ls)
    (hgrad : ∀ x ∈ D, HasGradientAt S (gradS x) x)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖gradS x - gradS y‖ ≤ Ls * ‖x - y‖)
    (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / Ls)
    {θ e : ℕ → EuclideanSpace ℝ ι} (hθ0 : θ 0 ∈ D)
    (hstep : ∀ k, θ (k + 1) = Optimization.metricProj D (θ k - γ • (gradS (θ k) + e k)))
    (he : Summable (fun k ↦ ‖e k‖))
    (hint : ∃ δ > 0, ∀ᶠ k in Filter.atTop, Metric.ball (θ k) δ ⊆ D) :
    Filter.Tendsto (fun k ↦ ‖gradS (θ k)‖) Filter.atTop (𝓝 0) := by
  obtain ⟨_, htend_pg⟩ := inexact_projectedGD_tendsto_projectedGradient hD_ne hD_cpt
    hD_conv hLs hgrad hlip hγ_pos hγ_lt hθ0 hstep he
  obtain ⟨δ, hδ_pos, hball⟩ := hint
  refine htend_pg.congr' ?_
  filter_upwards [hball] with k hk
  have hx : θ k ∈ D := hk (Metric.mem_ball_self hδ_pos)
  let v := -gradS (θ k)
  have hv_mem : v ∈ Optimization.bouligandTangentCone D (θ k) := by
    by_cases hv0 : v = 0
    · rw [hv0]
      exact Optimization.zero_mem_bouligandTangentCone hx
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let r := δ / (2 * ‖v‖)
      let t := (2 * ‖v‖) / δ
      have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
      have ht_nn : 0 ≤ t := div_nonneg (by positivity) hδ_pos.le
      have hy_ball : θ k + r • v ∈ Metric.ball (θ k) δ := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        have heq : r * ‖v‖ = δ / 2 := by
          dsimp [r]
          field_simp [hv_pos.ne']
        rw [heq]
        linarith
      have hrad : v ∈ Optimization.radialCone D (θ k) := by
        refine ⟨hx, t, ht_nn, θ k + r • v, hk hy_ball, ?_⟩
        rw [add_sub_cancel_left, smul_smul]
        have htr : t * r = 1 := by
          dsimp [t, r]
          field_simp [hδ_pos.ne', hv_pos.ne']
        rw [htr, one_smul]
      exact Optimization.radialCone_subset_bouligandTangentCone hD_conv hx hrad
  rw [Optimization.projectedGradient_def, Optimization.metricProj_eq_self hv_mem, norm_neg]

end QuadraticAndInexactPGD

end Papers.arxiv_2409_10884
