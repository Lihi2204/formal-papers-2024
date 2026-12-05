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

public import Papers.arxiv_2411_05462.ModalODE
public import Papers.arxiv_2411_05462.Model
public import Papers.arxiv_2411_05462.Strategic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Module

/-!
# Spectral Modal Decomposition, Healthy-State Uniqueness, and Residual Detection

This module formalizes Sections 3.1, 3.2, and 6.1 (Proposition on `X⁰`, initial-condition
identifiability, healthy-state uniqueness, and the residual detection implication) of Jean-Guy
Caputo and Adel Hamdi, *"Tracking disturbances in transmission networks"* (`arXiv:2411.05462v1`),
under standard Lean axioms:

1. **Spectral modal decomposition**: `homogNetworkSol_eq_sum_starProjection`,
   `homogNetworkSol_eq_sum_omegaSq_starProjection`, `eigenvectorOrthonormalBasis`,
   `sum_card_eq_fintype_card`, `sum_finrank_laplacianEigenspace_eq_card`, and `solution_X0_eq`
   (`X⁰`).
2. **Uniqueness of initial conditions and healthy network state**:
   `initialConditions_eq_zero_of_isStrategic` (classical `C²` form),
   `initialConditions_eq_zero_of_isStrategic_caratheodory` (Carathéodory form), and
   `healthy_state_unique_of_isStrategic`. The algebraic Wronskian–Vandermonde proof establishes
   uniqueness for all `η : ℝ` (including `η > 0`).
3. **Healthy state, residual problem, and detection implication**:
   `residual_eq_zero_on_Icc_zero_T0`, `residual_at_T0_eq_zero`,
   `residual_isNetworkSolOn_Icc_T0_T`, `residual_eq_zero_on_obs_of_Fdis_eq_zero`, and
   `residual_eq_zero_on_obs_of_isStrategic`.

## Main declarations

* `homogNetworkSol_zero_zero`, `homogNetworkSol_eq_sum_starProjection`,
  `homogNetworkSol_eq_sum_omegaSq_starProjection`.
* `eigenvectorOrthonormalBasis`, `eigenvectorOrthonormalBasis_apply`,
  `sum_card_eq_fintype_card`, `finrank_laplacianEigenspace_omegaSq_eq`,
  `sum_finrank_laplacianEigenspace_eq_card`, `starProjection_laplacianEigenspace_omegaSq_eq_sum`,
  `eq_sum_orthonormalBasis_laplacianEigenspace`, `inner_eigenvector_sum_eq`, `solution_X0_eq`.
* `initialConditions_eq_zero_of_isStrategic`,
  `initialConditions_eq_zero_of_isStrategic_caratheodory`, `healthy_state_unique_of_isStrategic`.
* `residual_eq_zero_on_Icc_zero_T0`, `residual_at_T0_eq_zero`,
  `residual_isNetworkSolOn_Icc_T0_T`, `residual_eq_zero_on_obs_of_Fdis_eq_zero`,
  `residual_eq_zero_on_obs_of_isStrategic`.

## Source correspondence

* `ch.tex`:
  * Section 3.1,
  * Section 3.2,
  * Section 6.1, Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2411_05462

/-! ### 1. Spectral Modal Decomposition and Proposition on `X⁰` -/

section ModalDecomposition

variable {V : Type*}

@[simp]
theorem homogNetworkSol_zero_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) :
    homogNetworkSol G η 0 0 = 0 := by
  ext t i
  rw [homogNetworkSol_def,
    show ((0 : EuclideanSpace ℝ V), (0 : EuclideanSpace ℝ V)) = 0 from rfl, map_zero]
  simp

/-- Spectral orthogonal-projection expansion of the global homogeneous network solution. -/
theorem homogNetworkSol_eq_sum_starProjection (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) (t : ℝ) :
    homogNetworkSol G η X₀ Xbar₀ t =
      ∑ μ ∈ laplacianEigSpectrum G,
        (modalBasisA η μ t • (laplacianEigenspace G μ).starProjection X₀ +
          modalBasisB η μ t • (laplacianEigenspace G μ).starProjection Xbar₀) := by
  let p₀ : ℝ → EuclideanSpace ℝ V := fun μ ↦ (laplacianEigenspace G μ).starProjection X₀
  let pbar₀ : ℝ → EuclideanSpace ℝ V := fun μ ↦ (laplacianEigenspace G μ).starProjection Xbar₀
  let Z : ℝ → EuclideanSpace ℝ V := fun τ ↦
    ∑ μ ∈ laplacianEigSpectrum G, (modalBasisA η μ τ • p₀ μ + modalBasisB η μ τ • pbar₀ μ)
  have hZ_cont : ContDiff ℝ ⊤ Z := ContDiff.sum fun μ _ ↦
    ((contDiff_modalBasisA η μ).smul contDiff_const).add
      ((contDiff_modalBasisB η μ).smul contDiff_const)
  have hZ_d : ∀ τ : ℝ, HasDerivAt Z
      (∑ μ ∈ laplacianEigSpectrum G,
        (deriv (modalBasisA η μ) τ • p₀ μ + deriv (modalBasisB η μ) τ • pbar₀ μ)) τ := fun τ ↦
    HasDerivAt.fun_sum fun μ _ ↦
      (((contDiff_modalBasisA η μ).differentiable (by decide) τ).hasDerivAt.smul_const
        (p₀ μ)).add
      (((contDiff_modalBasisB η μ).differentiable (by decide) τ).hasDerivAt.smul_const (pbar₀ μ))
  have hZ_deriv_eq : deriv Z = fun τ ↦ ∑ μ ∈ laplacianEigSpectrum G,
      (deriv (modalBasisA η μ) τ • p₀ μ + deriv (modalBasisB η μ) τ • pbar₀ μ) :=
    funext fun τ ↦ (hZ_d τ).deriv
  have hZ_d2 : ∀ τ : ℝ, HasDerivAt (deriv Z) (∑ μ ∈ laplacianEigSpectrum G,
      (iteratedDeriv 2 (modalBasisA η μ) τ • p₀ μ +
        iteratedDeriv 2 (modalBasisB η μ) τ • pbar₀ μ)) τ := fun τ ↦ by
    rw [hZ_deriv_eq]
    refine HasDerivAt.fun_sum fun μ _ ↦ ?_
    have hA1 : ContDiff ℝ ⊤ (deriv (modalBasisA η μ)) :=
      (contDiff_succ_iff_deriv.mp (by simpa using contDiff_modalBasisA η μ :
        ContDiff ℝ (⊤ + 1 : WithTop ℕ∞) (modalBasisA η μ))).2.2
    have hB1 : ContDiff ℝ ⊤ (deriv (modalBasisB η μ)) :=
      (contDiff_succ_iff_deriv.mp (by simpa using contDiff_modalBasisB η μ :
        ContDiff ℝ (⊤ + 1 : WithTop ℕ∞) (modalBasisB η μ))).2.2
    have hA : HasDerivAt (deriv (modalBasisA η μ)) (iteratedDeriv 2 (modalBasisA η μ) τ) τ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hA1.differentiable (by decide) τ).hasDerivAt
    have hB : HasDerivAt (deriv (modalBasisB η μ)) (iteratedDeriv 2 (modalBasisB η μ) τ) τ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hB1.differentiable (by decide) τ).hasDerivAt
    exact (hA.smul_const (p₀ μ)).add (hB.smul_const (pbar₀ μ))
  have hsol : IsHomogNetworkSol G η Z := by
    refine ⟨hZ_cont.of_le (by simp), fun τ ↦ ?_⟩
    have hiter : iteratedDeriv 2 Z τ = ∑ μ ∈ laplacianEigSpectrum G,
        (iteratedDeriv 2 (modalBasisA η μ) τ • p₀ μ +
          iteratedDeriv 2 (modalBasisB η μ) τ • pbar₀ μ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hZ_d2 τ).deriv]
    have hlap : laplacianToCLM G (Z τ) = ∑ μ ∈ laplacianEigSpectrum G,
        ((-μ * modalBasisA η μ τ) • p₀ μ + (-μ * modalBasisB η μ τ) • pbar₀ μ) := by
      simp only [Z, p₀, pbar₀, map_sum, map_add, map_smul, laplacianToCLM_starProjection]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_; simp only [smul_smul, mul_comm]
    rw [hiter, hZ_deriv_eq, hlap, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hA_ode := (isSecondOrderLinearSol_modalBasisA η μ).2 τ
    have hB_ode := (isSecondOrderLinearSol_modalBasisB η μ).2 τ
    simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply] at hA_ode hB_ode
    have hcomb :
        (iteratedDeriv 2 (modalBasisA η μ) τ • p₀ μ +
            iteratedDeriv 2 (modalBasisB η μ) τ • pbar₀ μ) +
          η • (deriv (modalBasisA η μ) τ • p₀ μ + deriv (modalBasisB η μ) τ • pbar₀ μ) -
          ((-μ * modalBasisA η μ τ) • p₀ μ + (-μ * modalBasisB η μ τ) • pbar₀ μ) =
        (iteratedDeriv 2 (modalBasisA η μ) τ + η * deriv (modalBasisA η μ) τ +
            μ * modalBasisA η μ τ) • p₀ μ +
          (iteratedDeriv 2 (modalBasisB η μ) τ + η * deriv (modalBasisB η μ) τ +
            μ * modalBasisB η μ τ) • pbar₀ μ := by
      simp only [smul_add, smul_smul]; module
    rw [hcomb, hA_ode, hB_ode, zero_smul, zero_smul, add_zero]
  have hZ0 : Z 0 = X₀ := by
    simp only [Z, modalBasisA_zero, modalBasisB_zero, one_smul, zero_smul, add_zero]
    exact (eq_sum_starProjection_laplacianEigenspace G X₀).symm
  have hZd0 : deriv Z 0 = Xbar₀ := by
    simp only [hZ_deriv_eq, deriv_modalBasisA_zero, deriv_modalBasisB_zero,
      zero_smul, one_smul, zero_add]
    exact (eq_sum_starProjection_laplacianEigenspace G Xbar₀).symm
  have heq := eq_homogNetworkSol_of_isHomogNetworkSol hsol
  rw [hZ0, hZd0] at heq; exact (congrFun heq t).symm

/-- `omegaSq`-indexed spectral orthogonal-projection expansion of `homogNetworkSol`. -/
theorem homogNetworkSol_eq_sum_omegaSq_starProjection (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) (t : ℝ) :
    homogNetworkSol G η X₀ Xbar₀ t =
      ∑ k : Fin (laplacianEigSpectrum G).card,
        (modalBasisA η (omegaSq G k) t •
            (laplacianEigenspace G (omegaSq G k)).starProjection X₀ +
          modalBasisB η (omegaSq G k) t •
            (laplacianEigenspace G (omegaSq G k)).starProjection Xbar₀) := by
  rw [homogNetworkSol_eq_sum_starProjection]; symm
  refine Finset.sum_bij (fun k _ ↦ omegaSq G k) (fun k _ ↦ omegaSq_mem_laplacianEigSpectrum G k)
    (fun k₁ _ k₂ _ h ↦ (omegaSq_strictMono G).injective h) (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, rfl⟩ := (mem_laplacianEigSpectrum_iff_exists_omegaSq G μ).mp hμ
  exact ⟨k, Finset.mem_univ k, rfl⟩

/-- Combined orthonormal basis of `EuclideanSpace ℝ V` formed from orthonormal bases of each
Laplacian eigenspace `laplacianEigenspace G (omegaSq G k)`. -/
def eigenvectorOrthonormalBasis (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k))) :
    OrthonormalBasis (Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) ℝ
      (EuclideanSpace ℝ V) :=
  let vecs : (Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) → EuclideanSpace ℝ V :=
    fun p ↦ (v p.1 p.2 : EuclideanSpace ℝ V)
  have hon : Orthonormal ℝ vecs := by
    refine ⟨fun p ↦ by simpa only [vecs, Submodule.norm_coe] using (v p.1).orthonormal.1 p.2,
      fun {p q} hpq ↦ ?_⟩
    by_cases hk : p.1 = q.1
    · rcases p with ⟨k₁, ℓ₁⟩; rcases q with ⟨k₂, ℓ₂⟩; dsimp only at hk; subst hk
      simpa [vecs] using (v k₁).orthonormal.2 (fun h ↦ hpq (by subst h; rfl))
    · have hne : omegaSq G p.1 ≠ omegaSq G q.1 :=
        fun h ↦ hk ((omegaSq_strictMono G).injective h)
      exact (Submodule.isOrtho_iff_inner_eq.mp (orthogonal_laplacianEigenspace G hne)) _
        (v p.1 p.2).2 _ (v q.1 q.2).2
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vecs) := by
    intro x _
    rw [eq_sum_starProjection_omegaSq G x]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    let px : laplacianEigenspace G (omegaSq G k) :=
      ⟨(laplacianEigenspace G (omegaSq G k)).starProjection x,
        (laplacianEigenspace G (omegaSq G k)).starProjection_apply_mem x⟩
    have hcoe : (laplacianEigenspace G (omegaSq G k)).starProjection x =
        ∑ ℓ : Fin (m k), ⟪v k ℓ, px⟫_ℝ • (v k ℓ : EuclideanSpace ℝ V) := by
      change (px : EuclideanSpace ℝ V) = _
      have hs := congrArg Subtype.val ((v k).sum_repr' px).symm
      simpa using hs
    rw [hcoe]
    exact Submodule.sum_mem _ fun ℓ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, ℓ⟩, rfl⟩)
  OrthonormalBasis.mk hon hsp

@[simp]
theorem eigenvectorOrthonormalBasis_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (p : Σ k : Fin (laplacianEigSpectrum G).card, Fin (m k)) :
    eigenvectorOrthonormalBasis G m v p = (v p.1 p.2 : EuclideanSpace ℝ V) := by
  unfold eigenvectorOrthonormalBasis
  exact congrFun (OrthonormalBasis.coe_mk _ _) p

/-- The sum of the eigenspace basis sizes equals `N = Fintype.card V`. -/
theorem sum_card_eq_fintype_card (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k))) :
    ∑ k, m k = Fintype.card V := by
  simpa [finrank_euclideanSpace] using
    (Module.finrank_eq_card_basis (eigenvectorOrthonormalBasis G m v).toBasis).symm

/-- Each eigenspace dimension equals the index size of any orthonormal basis for it. -/
theorem finrank_laplacianEigenspace_omegaSq_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (k : Fin (laplacianEigSpectrum G).card) :
    Module.finrank ℝ (laplacianEigenspace G (omegaSq G k)) = m k := by
  simpa using Module.finrank_eq_card_basis (v k).toBasis

/-- The sum of Laplacian eigenspace dimensions equals `N = Fintype.card V`. -/
theorem sum_finrank_laplacianEigenspace_eq_card (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ∑ k : Fin (laplacianEigSpectrum G).card,
        Module.finrank ℝ (laplacianEigenspace G (omegaSq G k)) = Fintype.card V :=
  sum_card_eq_fintype_card G _
    fun k ↦ stdOrthonormalBasis ℝ (laplacianEigenspace G (omegaSq G k))

/-- Orthogonal projection onto `laplacianEigenspace G (omegaSq G k)` in a chosen orthonormal
eigenvector basis. -/
theorem starProjection_laplacianEigenspace_omegaSq_eq_sum (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (k : Fin (laplacianEigSpectrum G).card) (x : EuclideanSpace ℝ V) :
    (laplacianEigenspace G (omegaSq G k)).starProjection x =
      ∑ ℓ : Fin (m k), ⟪(v k ℓ : EuclideanSpace ℝ V), x⟫_ℝ • (v k ℓ : EuclideanSpace ℝ V) := by
  let b := eigenvectorOrthonormalBasis G m v
  have hproj_mem : ∀ j ℓ,
      (laplacianEigenspace G (omegaSq G k)).starProjection (v j ℓ : EuclideanSpace ℝ V) =
        if j = k then (v j ℓ : EuclideanSpace ℝ V) else 0 := fun j ℓ ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [Submodule.starProjection_eq_self_iff.mpr (v j ℓ).2]
    · simp only [hjk, ↓reduceIte]
      have hne : omegaSq G j ≠ omegaSq G k :=
        fun h ↦ hjk ((omegaSq_strictMono G).injective h)
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (K := laplacianEigenspace G (omegaSq G k)) (Submodule.zero_mem _)
        fun w hw ↦ by
          rw [sub_zero]
          exact (Submodule.isOrtho_iff_inner_eq.mp (orthogonal_laplacianEigenspace G hne))
            _ (v j ℓ).2 w hw
  conv_lhs => rw [(b.sum_repr' x).symm]
  rw [map_sum, Fintype.sum_sigma, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_smul, eigenvectorOrthonormalBasis_apply, hproj_mem k ℓ,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro j _ hjk
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [map_smul, eigenvectorOrthonormalBasis_apply, hproj_mem j ℓ,
      ite_eq_right_iff.mpr fun h ↦ absurd h hjk, smul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Expansion of any vector in `EuclideanSpace ℝ V` along an orthonormal eigenvector basis. -/
theorem eq_sum_orthonormalBasis_laplacianEigenspace (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (x : EuclideanSpace ℝ V) :
    x = ∑ k, ∑ ℓ : Fin (m k),
      ⟪(v k ℓ : EuclideanSpace ℝ V), x⟫_ℝ • (v k ℓ : EuclideanSpace ℝ V) := by
  let b := eigenvectorOrthonormalBasis G m v
  have hx := (b.sum_repr' x).symm
  rw [Fintype.sum_sigma] at hx; simpa [b] using hx

/-- Recovery of modal coordinates via inner products with the orthonormal eigenvector basis. -/
theorem inner_eigenvector_sum_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (y : ∀ k, Fin (m k) → ℝ) (p : Fin (laplacianEigSpectrum G).card) (q : Fin (m p)) :
    ⟪(v p q : EuclideanSpace ℝ V),
        ∑ k, ∑ ℓ : Fin (m k), y k ℓ • (v k ℓ : EuclideanSpace ℝ V)⟫_ℝ = y p q := by
  let b := eigenvectorOrthonormalBasis G m v
  have hsum : (∑ k, ∑ ℓ : Fin (m k), y k ℓ • (v k ℓ : EuclideanSpace ℝ V)) =
      ∑ r : Σ k, Fin (m k), y r.1 r.2 • b r := by
    rw [Fintype.sum_sigma]; simp [b]
  rw [hsum, inner_sum, Finset.sum_eq_single ⟨p, q⟩]
  · rw [inner_smul_right, ← eigenvectorOrthonormalBasis_apply G m v ⟨p, q⟩,
      real_inner_self_eq_norm_sq, b.orthonormal.1 ⟨p, q⟩, one_pow, mul_one]
  · intro r _ hr
    rw [inner_smul_right, ← eigenvectorOrthonormalBasis_apply G m v ⟨p, q⟩,
      b.orthonormal.2 hr.symm, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Closed-form modal decomposition of `X⁰`**: given orthonormal eigenvector expansions of `X₀`
and `Xbar₀`, `homogNetworkSol G η X₀ Xbar₀ t` equals the explicit modal sum in terms of
`modalBasisA` and `modalBasisB`. -/
theorem solution_X0_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (m : Fin (laplacianEigSpectrum G).card → ℕ)
    (v : ∀ k, OrthonormalBasis (Fin (m k)) ℝ (laplacianEigenspace G (omegaSq G k)))
    (y₀ ybar₀ : ∀ k, Fin (m k) → ℝ) {X₀ Xbar₀ : EuclideanSpace ℝ V}
    (hX₀ : X₀ = ∑ k, ∑ ℓ : Fin (m k), y₀ k ℓ • (v k ℓ : EuclideanSpace ℝ V))
    (hXbar₀ : Xbar₀ = ∑ k, ∑ ℓ : Fin (m k), ybar₀ k ℓ • (v k ℓ : EuclideanSpace ℝ V)) (t : ℝ) :
    homogNetworkSol G η X₀ Xbar₀ t =
      ∑ k, ∑ ℓ : Fin (m k),
        (modalBasisA η (omegaSq G k) t * y₀ k ℓ +
            modalBasisB η (omegaSq G k) t * ybar₀ k ℓ) •
          (v k ℓ : EuclideanSpace ℝ V) := by
  rw [homogNetworkSol_eq_sum_omegaSq_starProjection]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [starProjection_laplacianEigenspace_omegaSq_eq_sum G m v k X₀,
    starProjection_laplacianEigenspace_omegaSq_eq_sum G m v k Xbar₀, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [show ⟪(v k ℓ : EuclideanSpace ℝ V), X₀⟫_ℝ = y₀ k ℓ by rw [hX₀, inner_eigenvector_sum_eq],
    show ⟪(v k ℓ : EuclideanSpace ℝ V), Xbar₀⟫_ℝ = ybar₀ k ℓ by
      rw [hXbar₀, inner_eigenvector_sum_eq],
    smul_smul, smul_smul, ← add_smul]

end ModalDecomposition

/-! ### 2. Uniqueness of Initial Conditions and Healthy Network State -/

section InitialConditionUniqueness

variable {V : Type*}

/-- **Initial-condition uniqueness for strategic sets (classical `C²` form)**: if `S` is
strategic and a homogeneous `C²` solution `X` on `(0, T0)` (continuous on `[0, T0)` with right
derivative `Xbar0` at `0`) vanishes identically on `S × (0, T0)`, then `X 0 = 0`, `Xbar0 = 0`,
and `X = 0` on `[0, T0)`. -/
theorem initialConditions_eq_zero_of_isStrategic (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Set V} {η T0 : ℝ} (hT0 : 0 < T0) (hS : IsStrategic G S)
    {X : ℝ → EuclideanSpace ℝ V} {Xbar0 : EuclideanSpace ℝ V}
    (hcont : ContinuousOn X (Ico 0 T0)) (hderiv0 : HasDerivWithinAt X Xbar0 (Ici 0) 0)
    (hsol : IsHomogNetworkSolOn G η (Ioo 0 T0) X)
    (hvan : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X t n = 0) :
    X 0 = 0 ∧ Xbar0 = 0 ∧ EqOn X 0 (Ico 0 T0) := by
  have heq := (eqOn_homogNetworkSol_of_isHomogNetworkSolOn hT0 hcont hderiv0 hsol).1
  set X₀ := X 0
  set K := (laplacianEigSpectrum G).card
  set p₀ : Fin K → EuclideanSpace ℝ V :=
    fun k ↦ (laplacianEigenspace G (omegaSq G k)).starProjection X₀
  set pbar₀ : Fin K → EuclideanSpace ℝ V :=
    fun k ↦ (laplacianEigenspace G (omegaSq G k)).starProjection Xbar0
  have hvan_eig : ∀ k : Fin K, p₀ k = 0 ∧ pbar₀ k = 0 := fun k ↦ by
    have hvan_coord : ∀ n ∈ S, p₀ k n = 0 ∧ pbar₀ k n = 0 := fun n hnS ↦ by
      let y : ℝ → ℝ := fun t ↦ homogNetworkSol G η X₀ Xbar0 t n
      have hy_eq : ∀ t : ℝ, y t = ∑ j : Fin K, (p₀ j n * modalBasisA η (omegaSq G j) t +
          pbar₀ j n * modalBasisB η (omegaSq G j) t) := fun t ↦ by
        simp only [y, homogNetworkSol_eq_sum_omegaSq_starProjection]
        let pr : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) n
        change pr (∑ j : Fin K, (modalBasisA η (omegaSq G j) t • p₀ j +
          modalBasisB η (omegaSq G j) t • pbar₀ j)) = _
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
          mul_comm (modalBasisB η (omegaSq G j) t)]; rfl
      have hy_van : ∀ t ∈ Ioo 0 T0, y t = 0 := fun t ht ↦ by
        rw [show y t = homogNetworkSol G η (X 0) Xbar0 t n from rfl,
          ← heq (Ioo_subset_Ico_self ht)]; exact hvan t ht n hnS
      have hy_iter : ∀ q : ℕ, ∀ t ∈ Ioo 0 T0, (dampedSecondOrderScalarOp η)^[q] y t = 0 := by
        intro q; induction q with
        | zero => exact hy_van
        | succ q ih =>
            intro t ht
            rw [Function.iterate_succ_apply', dampedSecondOrderScalarOp_apply]
            have hfev : (dampedSecondOrderScalarOp η)^[q] y =ᶠ[𝓝 t] 0 :=
              Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨Ioo 0 T0, isOpen_Ioo.mem_nhds ht, fun τ hτ ↦ ih τ hτ⟩
            rw [show iteratedDeriv 2 ((dampedSecondOrderScalarOp η)^[q] y) t = 0 by
                simpa using hfev.iteratedDeriv_eq 2,
              show deriv ((dampedSecondOrderScalarOp η)^[q] y) t = 0 by
                simpa using hfev.deriv.eq_of_nhds,
              mul_zero, add_zero]
      let w : Fin K → ℝ → ℝ := fun j t ↦
        p₀ j n * modalBasisA η (omegaSq G j) t + pbar₀ j n * modalBasisB η (omegaSq G j) t
      have hw_van : ∀ t ∈ Ioo 0 T0, ∀ j : Fin K, w j t = 0 := fun t ht ↦ by
        have hpow : ∀ q : Fin K, ∑ j : Fin K, w j t * (-omegaSq G j) ^ q.1 = 0 := fun q ↦ by
          have h0 := hy_iter q.1 t ht
          rw [show y = fun τ ↦ ∑ j : Fin K, (p₀ j n * modalBasisA η (omegaSq G j) τ +
              pbar₀ j n * modalBasisB η (omegaSq G j) τ) from funext hy_eq,
            iterate_dampedSecondOrderScalarOp_eq Finset.univ η (omegaSq G)
              (fun j ↦ p₀ j n) (fun j ↦ pbar₀ j n) q.1 t] at h0
          rw [← h0]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        exact fun j ↦ congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
          (fun a b hab ↦ (omegaSq_strictMono G).injective (neg_inj.mp hab)) hpow) j
      let t₀ : ℝ := T0 / 2
      have ht₀ : t₀ ∈ Ioo 0 T0 := ⟨half_pos hT0, half_lt_self hT0⟩
      have hw_ev : w k =ᶠ[𝓝 t₀] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 T0, isOpen_Ioo.mem_nhds ht₀, fun t ht ↦ hw_van t ht k⟩
      have hdw0 : deriv (w k) t₀ = 0 := by simpa using hw_ev.deriv.eq_of_nhds
      have hdw_eq : deriv (w k) t₀ = p₀ k n * deriv (modalBasisA η (omegaSq G k)) t₀ +
          pbar₀ k n * deriv (modalBasisB η (omegaSq G k)) t₀ := by
        have hA := ((contDiff_modalBasisA η (omegaSq G k)).differentiable
          (by decide) t₀).hasDerivAt
        have hB := ((contDiff_modalBasisB η (omegaSq G k)).differentiable
          (by decide) t₀).hasDerivAt
        exact ((hA.const_mul (p₀ k n)).add (hB.const_mul (pbar₀ k n))).deriv
      exact modalBasis_linearIndependent_at η (omegaSq G k) t₀ (hw_van t₀ ht₀ k) (hdw_eq ▸ hdw0)
    have hvan_S := (isStrategic_iff_eigenvector_vanish G S).mp hS (omegaSq G k)
    exact ⟨hvan_S (p₀ k) ((laplacianEigenspace G (omegaSq G k)).starProjection_apply_mem X₀)
        fun n hn ↦ (hvan_coord n hn).1,
      hvan_S (pbar₀ k) ((laplacianEigenspace G (omegaSq G k)).starProjection_apply_mem Xbar0)
        fun n hn ↦ (hvan_coord n hn).2⟩
  have hX₀0 : X₀ = 0 := by
    rw [eq_sum_starProjection_omegaSq G X₀]; exact Finset.sum_eq_zero fun k _ ↦ (hvan_eig k).1
  have hXbar00 : Xbar0 = 0 := by
    rw [eq_sum_starProjection_omegaSq G Xbar0]; exact Finset.sum_eq_zero fun k _ ↦ (hvan_eig k).2
  refine ⟨hX₀0, hXbar00, fun t ht ↦ ?_⟩
  rw [heq ht, hX₀0, hXbar00, homogNetworkSol_zero_zero]

/-- **Initial-condition uniqueness for strategic sets (Carathéodory form)**: if `S` is strategic
and `(X, Vdot)` solves the homogeneous Carathéodory system on `[0, T0]` with `X` vanishing on
`S × (0, T0)`, then `X 0 = 0`, `Vdot 0 = 0`, and `X = Vdot = 0` on `[0, T0]`. -/
theorem initialConditions_eq_zero_of_isStrategic_caratheodory (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Set V} {η T0 : ℝ} (hT0 : 0 < T0)
    (hS : IsStrategic G S) {X Vdot : ℝ → EuclideanSpace ℝ V}
    (hsol : IsNetworkSolOn G η 0 0 T0 X Vdot)
    (hvan : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X t n = 0) :
    X 0 = 0 ∧ Vdot 0 = 0 ∧ EqOn X 0 (Icc 0 T0) ∧ EqOn Vdot 0 (Icc 0 T0) := by
  set Xg := homogNetworkSol G η (X 0) (Vdot 0)
  have hXg_homog := isHomogNetworkSol_homogNetworkSol G η (X 0) (Vdot 0)
  have heq := eqOn_of_isNetworkSolOn hT0.le
    (integrableOn_zero : IntegrableOn (0 : ℝ → EuclideanSpace ℝ V) (Ioo 0 T0))
    hsol (hXg_homog.isNetworkSolOn (a := 0) (b := T0))
    (homogNetworkSol_zero G η (X 0) (Vdot 0)).symm
    (deriv_homogNetworkSol_zero G η (X 0) (Vdot 0)).symm
  have hXg_d0 : HasDerivWithinAt Xg (Vdot 0) (Ici 0) 0 := by
    have hd := hasDerivAt_homogNetworkSol G η (X 0) (Vdot 0) 0
    rw [← deriv_homogNetworkSol, deriv_homogNetworkSol_zero] at hd
    exact hd.hasDerivWithinAt
  have hXg_van : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, Xg t n = 0 := fun t ht n hn ↦ by
    dsimp only [Xg]
    rw [← heq.1 (Ioo_subset_Icc_self ht)]; exact hvan t ht n hn
  obtain ⟨h0, hd0, _⟩ := initialConditions_eq_zero_of_isStrategic G hT0 hS
    hXg_homog.1.continuous.continuousOn hXg_d0
    ⟨fun t _ ↦ hXg_homog.1.contDiffAt, fun t _ ↦ hXg_homog.2 t⟩ hXg_van
  have hX0 : X 0 = 0 := by simpa [Xg] using h0
  have hXg_zero : homogNetworkSol G η (X 0) (Vdot 0) = 0 := by
    rw [hX0, hd0, homogNetworkSol_zero_zero]
  exact ⟨hX0, hd0, fun t ht ↦ by rw [heq.1 ht, hXg_zero],
    fun t ht ↦ by rw [heq.2 ht, hXg_zero]; simp⟩

/-- **Healthy-state uniqueness on `(0, T0)`**: if `S` is strategic and `Fsour` is integrable on
`(0, T0)`, then any two Carathéodory solutions `(X₁, V₁)` and `(X₂, V₂)` of the forward problem
with source `Fsour` that agree on `S × (0, T0)` have identical initial conditions and coincide on
`[0, T0]`. -/
theorem healthy_state_unique_of_isStrategic (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Set V} {η T0 : ℝ} (hT0 : 0 < T0) (hS : IsStrategic G S)
    {Fsour : ℝ → EuclideanSpace ℝ V} (hF : IntegrableOn Fsour (Ioo 0 T0))
    {X₁ V₁ X₂ V₂ : ℝ → EuclideanSpace ℝ V}
    (h₁ : IsNetworkSolOn G η Fsour 0 T0 X₁ V₁) (h₂ : IsNetworkSolOn G η Fsour 0 T0 X₂ V₂)
    (hobs : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X₂ t n = X₁ t n) :
    X₂ 0 = X₁ 0 ∧ V₂ 0 = V₁ 0 ∧ EqOn X₂ X₁ (Icc 0 T0) ∧ EqOn V₂ V₁ (Icc 0 T0) := by
  have hsub := h₂.sub hF hF h₁
  rw [sub_self] at hsub
  obtain ⟨h0, hv0, hXeq, hVeq⟩ := initialConditions_eq_zero_of_isStrategic_caratheodory G hT0 hS
    hsub (fun t ht n hn ↦ by simp [hobs t ht n hn])
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp hv0, fun t ht ↦ sub_eq_zero.mp (hXeq ht),
    fun t ht ↦ sub_eq_zero.mp (hVeq ht)⟩

end InitialConditionUniqueness

/-! ### 3. Healthy State, Residual Problem, and Detection Implication -/

section ResidualAndDetection

variable {V : Type*}

/-- Under `(C1)`, any contaminated solution `(X, Vdot)` and the healthy solution `(XH, VH)`
sharing initial data `(X 0, Vdot 0)` coincide on `[0, T0]`. -/
theorem residual_eq_zero_on_Icc_zero_T0 (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η T0 T : ℝ} (h0T0 : 0 ≤ T0) (hT0T : T0 ≤ T)
    {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V}
    (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot)
    (hX0 : X 0 = XH 0) (hV0 : Vdot 0 = VH 0) (hC1 : SatisfiesC1 T0 Fdis) :
    EqOn X XH (Icc 0 T0) ∧ EqOn Vdot VH (Icc 0 T0) := by
  have hsub : Icc 0 T0 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT0T
  have hae : Fsour + Fdis =ᵐ[volume.restrict (Ioo 0 T0)] Fsour := by
    rw [satisfiesC1_def] at hC1; filter_upwards [hC1] with t ht; simp [ht]
  exact eqOn_of_isNetworkSolOn h0T0 (hFsour.mono_set (Ioo_subset_Ioo_right hT0T))
    ((hsol.mono hsub (hFsour.add hFdis)).congr_ae_forcing hae) (hH.mono hsub hFsour) hX0 hV0

/-- Under `(C1)`, the residual `(X - XH, Vdot - VH)` vanishes at `T0`. -/
theorem residual_at_T0_eq_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η T0 T : ℝ} (h0T0 : 0 ≤ T0) (hT0T : T0 ≤ T)
    {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V}
    (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot)
    (hX0 : X 0 = XH 0) (hV0 : Vdot 0 = VH 0) (hC1 : SatisfiesC1 T0 Fdis) :
    (X - XH) T0 = 0 ∧ (Vdot - VH) T0 = 0 := by
  obtain ⟨hXeq, hVeq⟩ :=
    residual_eq_zero_on_Icc_zero_T0 G h0T0 hT0T hFsour hFdis hH hsol hX0 hV0 hC1
  exact ⟨sub_eq_zero.mpr (hXeq (right_mem_Icc.mpr h0T0)),
    sub_eq_zero.mpr (hVeq (right_mem_Icc.mpr h0T0))⟩

/-- The residual `(X - XH, Vdot - VH)` solves the Carathéodory forward problem driven by `Fdis`
on `[T0, T]`. -/
theorem residual_isNetworkSolOn_Icc_T0_T (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η T0 T : ℝ} (h0T0 : 0 ≤ T0)
    {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V}
    (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot) :
    IsNetworkSolOn G η Fdis T0 T (X - XH) (Vdot - VH) := by
  have hsub : Icc T0 T ⊆ Icc 0 T := Icc_subset_Icc h0T0 le_rfl
  have hIoo : Ioo T0 T ⊆ Ioo 0 T := Ioo_subset_Ioo_left h0T0
  have hres := (hsol.mono hsub (hFsour.add hFdis)).sub ((hFsour.add hFdis).mono_set hIoo)
    (hFsour.mono_set hIoo) (hH.mono hsub hFsour)
  simpa only [add_sub_cancel_left] using hres

/-- **Detection implication**: if `(C1)` holds and `Fdis = 0` almost everywhere on `(T0, Tbar)`
for `Tbar ∈ [T0, T]`, then `X = XH` on `[T0, Tbar]` (and in particular on every observation
node). -/
theorem residual_eq_zero_on_obs_of_Fdis_eq_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V) {η T0 T Tbar : ℝ} (h0T0 : 0 ≤ T0) (hT0T : T0 ≤ T)
    (hTbar : Tbar ∈ Icc T0 T) {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V}
    (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot)
    (hX0 : X 0 = XH 0) (hV0 : Vdot 0 = VH 0) (hC1 : SatisfiesC1 T0 Fdis)
    (hFdis_zero : Fdis =ᵐ[volume.restrict (Ioo T0 Tbar)] 0) :
    EqOn X XH (Icc T0 Tbar) ∧ EqOn Vdot VH (Icc T0 Tbar) ∧
      ∀ t ∈ Ioo T0 Tbar, ∀ n ∈ S, X t n = XH t n := by
  obtain ⟨hXT0, hVT0⟩ :=
    residual_at_T0_eq_zero G h0T0 hT0T hFsour hFdis hH hsol hX0 hV0 hC1
  have hres_zero := ((residual_isNetworkSolOn_Icc_T0_T G h0T0 hFsour hFdis hH hsol).mono
    (Icc_subset_Icc le_rfl hTbar.2) (hFdis.mono_set (Ioo_subset_Ioo_left h0T0))).congr_ae_forcing
    hFdis_zero
  have heq := eqOn_of_isNetworkSolOn hTbar.1
    (integrableOn_zero : IntegrableOn (0 : ℝ → EuclideanSpace ℝ V) (Ioo T0 Tbar)) hres_zero
    (IsNetworkSolOn.zero G η T0 Tbar) hXT0 hVT0
  have hXeq : EqOn X XH (Icc T0 Tbar) := fun t ht ↦ sub_eq_zero.mp (heq.1 ht)
  exact ⟨hXeq, fun t ht ↦ sub_eq_zero.mp (heq.2 ht),
    fun t ht n _ ↦ congrFun (congrArg WithLp.ofLp (hXeq (Ioo_subset_Icc_self ht))) n⟩

/-- End-to-end detection implication starting from agreement of `X` and `XH` on a strategic set
`S` during `(0, T0)`. -/
theorem residual_eq_zero_on_obs_of_isStrategic (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Set V} {η T0 T Tbar : ℝ} (hT0 : 0 < T0) (hT0T : T0 ≤ T)
    (hTbar : Tbar ∈ Icc T0 T) (hS : IsStrategic G S) {Fsour Fdis : ℝ → EuclideanSpace ℝ V}
    (hFsour : IntegrableOn Fsour (Ioo 0 T)) (hFdis : IntegrableOn Fdis (Ioo 0 T))
    {XH VH X Vdot : ℝ → EuclideanSpace ℝ V}
    (hH : IsNetworkSolOn G η Fsour 0 T XH VH)
    (hsol : IsNetworkSolOn G η (Fsour + Fdis) 0 T X Vdot)
    (hC1 : SatisfiesC1 T0 Fdis)
    (hobs0 : ∀ t ∈ Ioo 0 T0, ∀ n ∈ S, X t n = XH t n)
    (hFdis_zero : Fdis =ᵐ[volume.restrict (Ioo T0 Tbar)] 0) :
    EqOn X XH (Icc 0 Tbar) ∧ ∀ t ∈ Ioo T0 Tbar, ∀ n ∈ S, X t n = XH t n := by
  have hsub : Icc 0 T0 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT0T
  have hae : Fsour + Fdis =ᵐ[volume.restrict (Ioo 0 T0)] Fsour := by
    rw [satisfiesC1_def] at hC1; filter_upwards [hC1] with t ht; simp [ht]
  obtain ⟨hX0, hV0, hX_Icc0, _⟩ := healthy_state_unique_of_isStrategic G hT0 hS
    (hFsour.mono_set (Ioo_subset_Ioo_right hT0T)) (hH.mono hsub hFsour)
    ((hsol.mono hsub (hFsour.add hFdis)).congr_ae_forcing hae) hobs0
  obtain ⟨hX_IccTbar, _, hobs_bar⟩ := residual_eq_zero_on_obs_of_Fdis_eq_zero G S hT0.le hT0T
    hTbar hFsour hFdis hH hsol hX0 hV0 hC1 hFdis_zero
  exact ⟨fun t ht ↦ (le_total t T0).elim (fun h ↦ hX_Icc0 ⟨ht.1, h⟩)
    (fun h ↦ hX_IccTbar ⟨h, ht.2⟩), hobs_bar⟩

end ResidualAndDetection

end Papers.arxiv_2411_05462

end
