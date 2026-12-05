module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2411_12670.PaleyWiener

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Optimal Node Sampling, Frame Operators, and Mean Squared Reconstruction Error

Section 3.1 of Aldroubi, Bailey, Krishtal, Miller, and Petrosyan, *Reconstructing Graph Signals from
Noisy Dynamical Samples* (`arXiv:2411.12670v1`), formalized on `EuclideanSpace ℂ`,
`LinearMap.moorePenroseInverse`, `Matrix.Interlaces`, and `ProbabilityTheory` carriers.

## Main declarations

* `Papers.arxiv_2411_12670.frameOperator`, `Papers.arxiv_2411_12670.subspaceFrameOperator`:
  Dynamical frame operators $C_\Omega$ and $C_{(W, \Omega)}$.
* `Papers.arxiv_2411_12670.moorePenroseMatrix`, `Papers.arxiv_2411_12670.leastSquaresEstimate`,
  `Papers.arxiv_2411_12670.reconstructionError`: Moore-Penrose recovery in `EuclideanSpace ℂ`.
* `Papers.arxiv_2411_12670.IsUncorrelatedNoise`, `Papers.arxiv_2411_12670.IsIIDZeroMeanNoise`,
  `Papers.arxiv_2411_12670.expected_normSq_reconstructionError_eq_trace_inv`: Noise models & MSE.
* `Papers.arxiv_2411_12670.interlaces_subspaceFrameOperator`,
  `Papers.arxiv_2411_12670.re_trace_inv_subspaceFrameOperator_lt`,
  `Papers.arxiv_2411_12670.subspaceMSE_lt_fullSpaceMSE`: Poincaré separation bounds.
* `Papers.arxiv_2411_12670.mul_frameOperator_spectralMatrix_mul_conjTranspose_apply`,
  `Papers.arxiv_2411_12670.conjTranspose_mul_frameOperator_spectralMatrix_mul_apply`,
  `Papers.arxiv_2411_12670.tendsto_mul_frameOperator_spectralMatrix_mul_conjTranspose_apply`,
  `Papers.arxiv_2411_12670.tendsto_conjTranspose_mul_frameOperator_spectralMatrix_of_mem_Ioo`,
  `Papers.arxiv_2411_12670.exists_tendsto_fullSpaceMSE_of_posDef`,
  `Papers.arxiv_2411_12670.exists_k2_eq7_eq8_conjugate_counterexample`,
  `Papers.arxiv_2411_12670.exists_k2_optimalSampling_witness`: Spectral entries, MSE convergence,
  Eqs. (7)–(8) conjugation counterexample, and $K_2$ witness.

## Source correspondence

* Section 3.1, Eq. (4) (`\label{trinv_problem}`, lines 425–444): `frameOperator`, `fullSpaceMSE`,
  `posDef_conjTranspose_mul_self_iff_injective`, `posDef_iff_ker_toEuclideanLin_eq_bot`,
  `re_trace_inv_frameOperator_eq_sum_inv_eigenvalues`, `fullSpaceMSE_eq_mul_sum_inv_eigenvalues`,
  `expected_normSq_fullSpace_reconstructionError_of_iid`.
* Section 3.1, Remark 1(1) (line 448): `posDef_inv_le_inv`, `re_trace_inv_le_of_posSemidef_sub`,
  `fullSpaceMSE_anti_time`, `subspaceMSE_anti_time`, `fullSpaceMSE_anti_subset`,
  `subspaceMSE_anti_subset`, `fullSpaceMSE_insert_le`, `subspaceMSE_insert_le`.
* Section 3.1, Remark 1(3), Proposition 1 & Eq. (5) (`\label{pw_trinv_problem}`, lines 456–486):
  `moorePenroseMatrix`, `moorePenroseMatrix_eq_of_posDef`, `noisyMeasurements`,
  `leastSquaresEstimate`, `reconstructionError`, `leastSquaresEstimate_noisyMeasurements_sub`,
  `IsUncorrelatedNoise`, `IsIIDZeroMeanNoise`, `expected_normSq_reconstructionError_eq_trace_inv`,
  `expected_normSq_subspace_reconstructionError`,
  `expected_normSq_subspace_reconstructionError_of_iid`,
  `expected_normSq_fullSpace_reconstructionError`.
* Section 3.1, Proposition 2 & Eq. (6) (`\label{frame_op_pw}`, lines 489–507):
  `subspaceFrameOperator_eq_conjTranspose_mul_frameOperator`, `interlaces_subspaceFrameOperator`,
  `eigenvaluesInc_frameOperator_le_subspaceFrameOperator`, `re_trace_inv_subspaceFrameOperator_le`,
  `re_trace_inv_subspaceFrameOperator_lt`, `subspaceMSE_lt_fullSpaceMSE`,
  `expected_normSq_subspace_lt_fullSpace`, `expected_normSq_subspace_lt_fullSpace_of_iid`.
* Section 3.1, Eqs. (7)–(8) (`\label{BCB_entries}`, lines 511–534):
  `frameOperator_eq_sum_of_isHermitian`, `subspaceFrameOperator_eq_sum_of_isHermitian`,
  `frameOperator_eq_sum_singleton`, `subspaceFrameOperator_eq_sum_singleton`, `eigenbasisInclusion`,
  `range_eigenbasisInclusion_paleyWienerSpace`, `subspaceFrameOperator_eigenbasisInclusion`,
  `mul_frameOperator_spectralMatrix_mul_conjTranspose_apply`,
  `conjTranspose_mul_frameOperator_spectralMatrix_mul_apply`,
  `tendsto_mul_frameOperator_spectralMatrix_mul_conjTranspose_apply`,
  `tendsto_mul_frameOperator_spectralMatrix_of_mem_Ioo`,
  `tendsto_conjTranspose_mul_frameOperator_spectralMatrix_of_mem_Ioo`,
  `exists_tendsto_fullSpaceMSE_of_posDef`, `exists_tendsto_subspaceMSE_of_posDef`,
  `exists_k2_eq7_eq8_conjugate_counterexample`.

## Formalization Notes

* Section 3.1, Eqs. (7)–(8) (`\label{BCB_entries}`, `main.tex` lines 519,
  522–526, 532–534, `arXiv:2411.12670v1`): for $A = B D B^*$ with general complex unitary $B$, the
  $(i, j)$ entry of $B^* C_\Omega B$ has factor $\sum_{v \in \Omega} \overline{b_{vi}} b_{vj}$
  rather than $\sum_{v \in \Omega} b_{vi} \overline{b_{vj}}$ (proved via the $K_2$ counterexample
  `exists_k2_eq7_eq8_conjugate_counterexample` and repaired in
  `conjTranspose_mul_frameOperator_spectralMatrix_mul_apply` and
  `tendsto_conjTranspose_mul_frameOperator_spectralMatrix_of_mem_Ioo`; see
  `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2411_12670
open Finset Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped ComplexOrder ENNReal InnerProductSpace Topology

/-! ## Section 1: Space-Time Dynamical Frame Operators $C_\Omega$ and $C_{(W, \Omega)}$ -/
section FrameOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Full-space dynamical frame operator $C_\Omega = \mathcal{A}_\Omega^* \mathcal{A}_\Omega$. -/
def frameOperator (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) : Matrix V V ℂ :=
  (dynamicalSamplingMatrix A Ω L)ᴴ * dynamicalSamplingMatrix A Ω L
theorem frameOperator_def (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    frameOperator A Ω L = (dynamicalSamplingMatrix A Ω L)ᴴ * dynamicalSamplingMatrix A Ω L := by rfl
/-- Subspace frame operator $\mathcal{A}_{(W, \Omega)}^* \mathcal{A}_{(W, \Omega)}$. -/
def subspaceFrameOperator {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (Ω : Finset V)
    (L : ℕ) : Matrix m m ℂ :=
  (subspaceDynamicalSamplingMatrix A ιW Ω L)ᴴ * subspaceDynamicalSamplingMatrix A ιW Ω L
theorem subspaceFrameOperator_def {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (Ω : Finset V) (L : ℕ) : subspaceFrameOperator A ιW Ω L =
    (subspaceDynamicalSamplingMatrix A ιW Ω L)ᴴ * subspaceDynamicalSamplingMatrix A ιW Ω L := by rfl
/-- $C_\Omega$ is Hermitian. -/
theorem isHermitian_frameOperator (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    (frameOperator A Ω L).IsHermitian := isHermitian_conjTranspose_mul_self _
/-- $C_\Omega$ is positive semidefinite. -/
theorem posSemidef_frameOperator (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    (frameOperator A Ω L).PosSemidef := posSemidef_conjTranspose_mul_self _
/-- $C_{(W, \Omega)}$ is Hermitian. -/
theorem isHermitian_subspaceFrameOperator {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (Ω : Finset V) (L : ℕ) : (subspaceFrameOperator A ιW Ω L).IsHermitian :=
  isHermitian_conjTranspose_mul_self _
/-- $C_{(W, \Omega)}$ is positive semidefinite. -/
theorem posSemidef_subspaceFrameOperator {m : Type*} [Finite m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) : (subspaceFrameOperator A ιW Ω L).PosSemidef :=
  posSemidef_conjTranspose_mul_self _
/-- Compression factorization $C_{(W, \Omega)} = \iota_W^* C_\Omega \iota_W$. -/
theorem subspaceFrameOperator_eq_conjTranspose_mul_frameOperator {m : Type*} (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) :
    subspaceFrameOperator A ιW Ω L = ιWᴴ * frameOperator A Ω L * ιW := by
  rw [subspaceFrameOperator_def, subspaceDynamicalSamplingMatrix_def, conjTranspose_mul,
    frameOperator_def]; simp only [Matrix.mul_assoc]
private lemma frameOperator_eq_sum (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    frameOperator A Ω L = ∑ n : Fin L, (A ^ n.val)ᴴ * subSamplingMatrix Ω * (A ^ n.val) := by
  have hblock (n : Fin L) : (subSamplingMatrix Ω * (A ^ n.val))ᴴ *
      (subSamplingMatrix Ω * (A ^ n.val)) = (A ^ n.val)ᴴ * subSamplingMatrix Ω * (A ^ n.val) := by
    rw [conjTranspose_mul, (isHermitian_subSamplingMatrix Ω).eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc ((A ^ n.val)ᴴ), subSamplingMatrix_mul_self]
  ext i j; rw [frameOperator_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← hblock n, Matrix.mul_apply]; simp [dynamicalSamplingMatrix_apply]
/-- When $A$ is Hermitian, $C_\Omega = \sum_{n=0}^{L-1} A^n S_\Omega A^n$. -/
theorem frameOperator_eq_sum_of_isHermitian {A : Matrix V V ℂ} (hA : A.IsHermitian) (Ω : Finset V)
    (L : ℕ) : frameOperator A Ω L = ∑ n : Fin L, (A ^ n.val) * subSamplingMatrix Ω * (A ^ n.val) :=
  by rw [frameOperator_eq_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [(hA.pow n.val).eq]
/-- Time-step expansion of $C_{(W, \Omega)}$ when $A$ is Hermitian. -/
theorem subspaceFrameOperator_eq_sum_of_isHermitian {m : Type*} {A : Matrix V V ℂ}
    (hA : A.IsHermitian) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) :
    subspaceFrameOperator A ιW Ω L =
      ∑ n : Fin L, ιWᴴ * (A ^ n.val) * subSamplingMatrix Ω * (A ^ n.val) * ιW := by
  rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator,
    frameOperator_eq_sum_of_isHermitian hA, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [Matrix.mul_assoc]
/-- Vertex-singleton decomposition $C_\Omega = \sum_{v \in \Omega} C_{\{v\}}$. -/
theorem frameOperator_eq_sum_singleton (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    frameOperator A Ω L = ∑ v ∈ Ω, frameOperator A ({v} : Finset V) L := by
  simp_rw [frameOperator_eq_sum, subSamplingMatrix_eq_sum_singleton Ω, Matrix.mul_sum,
    Matrix.sum_mul]; rw [Finset.sum_comm]
/-- Vertex-singleton decomposition $C_{(W, \Omega)} = \sum_{v \in \Omega} C_{(W, \{v\})}$. -/
theorem subspaceFrameOperator_eq_sum_singleton {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (Ω : Finset V) (L : ℕ) :
    subspaceFrameOperator A ιW Ω L = ∑ v ∈ Ω, subspaceFrameOperator A ιW ({v} : Finset V) L := by
  simp_rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator,
    frameOperator_eq_sum_singleton A Ω L, Matrix.mul_sum, Matrix.sum_mul]
/-- If $C_\Omega \succ 0$ and $\iota_W^* \iota_W = I$, then $C_{(W, \Omega)} \succ 0$. -/
theorem posDef_subspaceFrameOperator_of_posDef_frameOperator {m : Type*} [Finite m] [DecidableEq m]
    {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {Ω : Finset V} {L : ℕ}
    (hC : (frameOperator A Ω L).PosDef) (hι : ιWᴴ * ιW = 1) :
    (subspaceFrameOperator A ιW Ω L).PosDef := by
  have := Fintype.ofFinite m; rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator]
  refine hC.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h1 : (ιWᴴ * ιW) *ᵥ x = (ιWᴴ * ιW) *ᵥ y := by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  rwa [hι, one_mulVec, one_mulVec] at h1
end FrameOperators

/-- $\Psi^* \Psi$ is positive definite iff $\Psi$ acts injectively on `EuclideanSpace ℂ`. -/
theorem posDef_conjTranspose_mul_self_iff_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (Ψ : Matrix α β ℂ) :
    (Ψᴴ * Ψ).PosDef ↔ Function.Injective Ψ.toEuclideanLin := by
  have hinj : Function.Injective Ψ.mulVec ↔ Function.Injective Ψ.toEuclideanLin := by
    refine ⟨fun h x y hxy ↦ WithLp.ofLp_injective 2 (h ?_), fun h x y hxy ↦ ?_⟩
    · simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp hxy
    · have h' := h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y)
        (WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using hxy))
      simpa using congr_arg WithLp.ofLp h'
  rw [← hinj]
  exact ⟨fun h x y hxy ↦ h.mulVec_injective (by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]),
    PosDef.conjTranspose_mul_self Ψ⟩
/-- $\Psi^* \Psi$ is positive definite iff `LinearMap.ker Ψ.toEuclideanLin = ⊥`. -/
theorem posDef_iff_ker_toEuclideanLin_eq_bot {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Ψ : Matrix α β ℂ) : (Ψᴴ * Ψ).PosDef ↔ LinearMap.ker Ψ.toEuclideanLin = ⊥ := by
  rw [posDef_conjTranspose_mul_self_iff_injective, LinearMap.ker_eq_bot]

section PosDefAndTrace
variable {V m : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]
/-- $C_\Omega \succ 0$ iff $\mathcal{A}_\Omega$ acts injectively on $\ell^2(V)$. -/
theorem posDef_frameOperator_iff_injective (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    (frameOperator A Ω L).PosDef ↔
      Function.Injective (dynamicalSamplingMatrix A Ω L).toEuclideanLin :=
  posDef_conjTranspose_mul_self_iff_injective _
/-- $C_{(W, \Omega)} \succ 0$ iff $\mathcal{A}_{(W, \Omega)}$ acts injectively on $\ell^2(m)$. -/
theorem posDef_subspaceFrameOperator_iff_injective (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (Ω : Finset V) (L : ℕ) : (subspaceFrameOperator A ιW Ω L).PosDef ↔
      Function.Injective (subspaceDynamicalSamplingMatrix A ιW Ω L).toEuclideanLin :=
  posDef_conjTranspose_mul_self_iff_injective _
/-- For $C \succ 0$, $\mathrm{Re}\,\mathrm{tr}(C^{-1}) = \sum_j \mu_j(C)^{-1}$. -/
theorem re_trace_inv_eq_sum_inv_eigenvalues {C : Matrix m m ℂ} (hC : C.PosDef) :
    RCLike.re C⁻¹.trace = ∑ j : m, (hC.isHermitian.eigenvalues j)⁻¹ := by
  let U : Matrix m m ℂ := (hC.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let d : m → ℂ := fun j ↦ (hC.isHermitian.eigenvalues j : ℂ)
  have hU₁ : U * star U = 1 := Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hU₂ : star U * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have hspec : C = U * Matrix.diagonal d * star U := by
    have hst := hC.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at hst
  have hd : Matrix.diagonal d * Matrix.diagonal (fun j ↦ (d j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hC.eigenvalues_pos j).ne')
  have hC_inv : C⁻¹ = U * Matrix.diagonal (fun j ↦ (d j)⁻¹) * star U := Matrix.inv_eq_right_inv (by
    rw [hspec]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U), hU₂, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal d), hd, Matrix.one_mul, hU₁])
  rw [hC_inv, Matrix.trace_mul_cycle, hU₂, Matrix.one_mul, Matrix.trace_diagonal, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [d]; rw [← Complex.ofReal_inv]; rfl
/-- For $C \succ 0$, $\mathrm{Re}\,\mathrm{tr}(C^{-1}) = \sum_i \lambda_i^{\uparrow}(C)^{-1}$. -/
theorem re_trace_inv_eq_sum_inv_eigenvaluesInc {C : Matrix m m ℂ} (hC : C.PosDef) :
    RCLike.re C⁻¹.trace = ∑ i : Fin (Fintype.card m), (hC.isHermitian.eigenvaluesInc i)⁻¹ := by
  let e := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm).trans Fin.revPerm
  rw [re_trace_inv_eq_sum_inv_eigenvalues hC, ← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [e, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
/-- Reciprocal-eigenvalue expansion of $\mathrm{Re}\,\mathrm{tr}(C_\Omega^{-1})$. -/
theorem re_trace_inv_frameOperator_eq_sum_inv_eigenvalues {A : Matrix V V ℂ} {Ω : Finset V} {L : ℕ}
    (hC : (frameOperator A Ω L).PosDef) :
    RCLike.re (frameOperator A Ω L)⁻¹.trace = ∑ j : V, (hC.isHermitian.eigenvalues j)⁻¹ :=
  re_trace_inv_eq_sum_inv_eigenvalues hC
/-- Reciprocal-eigenvalue expansion of $\mathrm{Re}\,\mathrm{tr}(C_{(W, \Omega)}^{-1})$. -/
theorem re_trace_inv_subspaceFrameOperator_eq_sum_inv_eigenvalues {A : Matrix V V ℂ}
    {ιW : Matrix V m ℂ} {Ω : Finset V} {L : ℕ} (hCW : (subspaceFrameOperator A ιW Ω L).PosDef) :
    RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace =
      ∑ j : m, (hCW.isHermitian.eigenvalues j)⁻¹ := re_trace_inv_eq_sum_inv_eigenvalues hCW
end PosDefAndTrace

/-! ## Section 2: Canonical Moore-Penrose Pseudoinverse and Least-Squares Recovery -/
section MoorePenrose
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
/-- Canonical Moore-Penrose pseudoinverse matrix via `LinearMap.moorePenroseInverse`. -/
noncomputable def moorePenroseMatrix (Ψ : Matrix α β ℂ) : Matrix β α ℂ :=
  Matrix.toEuclideanLin.symm Ψ.toEuclideanLin.moorePenroseInverse
/-- Unconditional Euclidean action of `moorePenroseMatrix Ψ`. -/
@[simp, grind =]
theorem toEuclideanLin_moorePenroseMatrix (Ψ : Matrix α β ℂ) :
    (moorePenroseMatrix Ψ).toEuclideanLin = Ψ.toEuclideanLin.moorePenroseInverse :=
  Matrix.toEuclideanLin.apply_symm_apply _
/-- Left-inverse identity $\Psi^\dagger \Psi = I$ when $\Psi$ is injective on Euclidean space. -/
theorem moorePenroseMatrix_mul_self_of_injective {Ψ : Matrix α β ℂ}
    (hΨ : Function.Injective Ψ.toEuclideanLin) : moorePenroseMatrix Ψ * Ψ = 1 :=
  Matrix.toEuclideanLin.injective (by
    rw [Matrix.toLpLin_mul_same 2, toEuclideanLin_moorePenroseMatrix,
      Ψ.toEuclideanLin.moorePenroseInverse_comp_of_injective hΨ, Matrix.toLpLin_one])
/-- When $\Psi^* \Psi \succ 0$, `moorePenroseMatrix Ψ` equals $(\Psi^* \Psi)^{-1} \Psi^*$. -/
theorem moorePenroseMatrix_eq_of_posDef {Ψ : Matrix α β ℂ} (hΨ : (Ψᴴ * Ψ).PosDef) :
    moorePenroseMatrix Ψ = (Ψᴴ * Ψ)⁻¹ * Ψᴴ := by
  let _ : Invertible (Ψᴴ * Ψ) := hΨ.isUnit.invertible
  let D : Matrix β α ℂ := (Ψᴴ * Ψ)⁻¹ * Ψᴴ
  have hDΨ : D * Ψ = 1 := by dsimp [D]; rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible]
  have hpen : Ψ.toEuclideanLin.IsMoorePenroseInverse D.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
      (by rw [Matrix.mul_assoc, hDΨ, Matrix.mul_one]) (by rw [hDΨ, Matrix.one_mul])
      (by dsimp [D]; rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, hΨ.inv.isHermitian.eq, Matrix.mul_assoc])
      (by rw [hDΨ]; exact isHermitian_one)
  exact Matrix.toEuclideanLin.injective (by rw [toEuclideanLin_moorePenroseMatrix,
    (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hpen])
/-- Left-inverse identity $\Psi^\dagger \Psi = I$ when $\Psi^* \Psi \succ 0$. -/
theorem moorePenroseMatrix_mul_self {Ψ : Matrix α β ℂ} (hΨ : (Ψᴴ * Ψ).PosDef) :
    moorePenroseMatrix Ψ * Ψ = 1 :=
  moorePenroseMatrix_mul_self_of_injective ((posDef_conjTranspose_mul_self_iff_injective Ψ).mp hΨ)
/-- Gram identity $\Psi^\dagger (\Psi^\dagger)^* = (\Psi^* \Psi)^{-1}$ for $\Psi^* \Psi \succ 0$. -/
theorem moorePenroseMatrix_mul_conjTranspose {Ψ : Matrix α β ℂ} (hΨ : (Ψᴴ * Ψ).PosDef) :
    moorePenroseMatrix Ψ * (moorePenroseMatrix Ψ)ᴴ = (Ψᴴ * Ψ)⁻¹ := by
  let _ : Invertible (Ψᴴ * Ψ) := hΨ.isUnit.invertible
  rw [moorePenroseMatrix_eq_of_posDef hΨ, conjTranspose_mul, conjTranspose_conjTranspose,
    hΨ.inv.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Ψᴴ, Matrix.mul_inv_of_invertible,
    Matrix.mul_one]
omit [Fintype α] [DecidableEq α] in
/-- Noisy linear measurement vector $y = \Psi u_0 + \eta$ in `EuclideanSpace ℂ α`. -/
noncomputable def noisyMeasurements (Ψ : Matrix α β ℂ) (u₀ : EuclideanSpace ℂ β)
    (η : EuclideanSpace ℂ α) : EuclideanSpace ℂ α := Ψ.toEuclideanLin u₀ + η
/-- Least-squares signal estimate $\hat{u}_0 = \Psi^\dagger y$ in `EuclideanSpace ℂ β`. -/
noncomputable def leastSquaresEstimate (Ψ : Matrix α β ℂ) (y : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β := (moorePenroseMatrix Ψ).toEuclideanLin y
/-- Least-squares reconstruction error $\epsilon = \Psi^\dagger \eta$ in `EuclideanSpace ℂ β`. -/
noncomputable def reconstructionError (Ψ : Matrix α β ℂ) (η : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β := (moorePenroseMatrix Ψ).toEuclideanLin η
/-- Exact noiseless signal recovery $\Psi^\dagger (\Psi u_0) = u_0$ when $\Psi^* \Psi \succ 0$. -/
theorem leastSquaresEstimate_toEuclideanLin {Ψ : Matrix α β ℂ} (hΨ : (Ψᴴ * Ψ).PosDef)
    (u₀ : EuclideanSpace ℂ β) : leastSquaresEstimate Ψ (Ψ.toEuclideanLin u₀) = u₀ := by
  change ((moorePenroseMatrix Ψ).toEuclideanLin ∘ₗ Ψ.toEuclideanLin) u₀ = u₀
  rw [← Matrix.toLpLin_mul_same 2, moorePenroseMatrix_mul_self hΨ, Matrix.toLpLin_one,
    LinearMap.id_apply]
/-- Under $\Psi^* \Psi \succ 0$, $\Psi^\dagger (\Psi u_0 + \eta) - u_0 = \Psi^\dagger \eta$. -/
theorem leastSquaresEstimate_noisyMeasurements_sub {Ψ : Matrix α β ℂ} (hΨ : (Ψᴴ * Ψ).PosDef)
    (u₀ : EuclideanSpace ℂ β) (η : EuclideanSpace ℂ α) :
    leastSquaresEstimate Ψ (noisyMeasurements Ψ u₀ η) - u₀ = reconstructionError Ψ η := by
  change (moorePenroseMatrix Ψ).toEuclideanLin (Ψ.toEuclideanLin u₀ + η) - u₀ = _
  rw [map_add]
  exact sub_eq_of_eq_add' (congrArg (· + _) (leastSquaresEstimate_toEuclideanLin hΨ u₀))
end MoorePenrose

section DynamicalPseudoinv
variable {V m : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]
/-- Canonical Moore-Penrose pseudoinverse $\mathcal{A}_\Omega^\dagger$ of $\mathcal{A}_\Omega$. -/
noncomputable def dynamicalSamplingPseudoinv (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    Matrix V (Fin L × V) ℂ := moorePenroseMatrix (dynamicalSamplingMatrix A Ω L)
/-- Canonical Moore-Penrose pseudoinverse $\mathcal{A}_{(W, \Omega)}^\dagger$. -/
noncomputable def subspaceDynamicalSamplingPseudoinv (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (Ω : Finset V) (L : ℕ) : Matrix m (Fin L × V) ℂ :=
  moorePenroseMatrix (subspaceDynamicalSamplingMatrix A ιW Ω L)
/-- Exact noiseless signal recovery for subspace dynamical sampling. -/
theorem leastSquaresEstimate_subspaceDynamicalSamplingMatrix {A : Matrix V V ℂ} {ιW : Matrix V m ℂ}
    {Ω : Finset V} {L : ℕ} (hCW : (subspaceFrameOperator A ιW Ω L).PosDef)
    (u₀ : EuclideanSpace ℂ m) : leastSquaresEstimate (subspaceDynamicalSamplingMatrix A ιW Ω L)
      ((subspaceDynamicalSamplingMatrix A ιW Ω L).toEuclideanLin u₀) = u₀ :=
  leastSquaresEstimate_toEuclideanLin hCW u₀
end DynamicalPseudoinv

/-! ## Section 3: Zero-Mean i.i.d. / Uncorrelated Noise and Expected Squared Error -/
/-- Pairwise uncorrelated noise with coordinate second moment $\sigma^2 \delta_{i,j}$. -/
def IsUncorrelatedNoise {α Ω₀ : Type*} [DecidableEq α] [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    (σ : ℝ) (η : Ω₀ → EuclideanSpace ℂ α) : Prop :=
  ∀ i j : α, Integrable (fun ω ↦ star ((η ω).ofLp i) * (η ω).ofLp j) μ ∧
    ∫ ω, star ((η ω).ofLp i) * (η ω).ofLp j ∂μ = if i = j then (σ : ℂ) ^ 2 else 0
/-- Zero-mean variance-$\sigma^2$ i.i.d. noise in `EuclideanSpace ℂ α`. -/
def IsIIDZeroMeanNoise {α Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) (σ : ℝ)
    (η : Ω₀ → EuclideanSpace ℂ α) : Prop :=
  iIndepFun (fun i ω ↦ (η ω).ofLp i) μ ∧
    (∀ i j : α, IdentDistrib (fun ω ↦ (η ω).ofLp i) (fun ω ↦ (η ω).ofLp j) μ μ) ∧
    (∀ i : α, MemLp (fun ω ↦ (η ω).ofLp i) 2 μ) ∧
    (∀ i : α, ∫ ω, (η ω).ofLp i ∂μ = 0) ∧ (∀ i : α, ∫ ω, ‖(η ω).ofLp i‖ ^ 2 ∂μ = σ ^ 2)
/-- Every zero-mean variance-$\sigma^2$ i.i.d. noise vector satisfies `IsUncorrelatedNoise`. -/
theorem IsIIDZeroMeanNoise.isUncorrelatedNoise {α Ω₀ : Type*} [DecidableEq α] [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {σ : ℝ} {η : Ω₀ → EuclideanSpace ℂ α} (h : IsIIDZeroMeanNoise μ σ η) :
    IsUncorrelatedNoise μ σ η := by
  rcases h with ⟨hindep, _, hmem, hmean, hvar⟩; intro i j; by_cases hij : i = j
  · subst hij
    have hpt : (fun ω ↦ star ((η ω).ofLp i) * (η ω).ofLp i) =
        fun ω ↦ ((‖(η ω).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      ext ω; rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
    simp only [hpt, ↓reduceIte]; refine ⟨((hmem i).integrable_norm_pow (by norm_num)).ofReal, ?_⟩
    rw [integral_complex_ofReal, hvar i]; push_cast; rfl
  · simp only [hij, ↓reduceIte]; have hstar : MemLp (star fun ω ↦ (η ω).ofLp i) 2 μ := (hmem i).star
    have hind_ij : IndepFun (star fun ω ↦ (η ω).ofLp i) (fun ω ↦ (η ω).ofLp j) μ :=
      (hindep.indepFun hij).comp continuous_star.measurable measurable_id
    refine ⟨hstar.integrable_mul (hmem j), ?_⟩
    change ∫ ω, ((star fun ω ↦ (η ω).ofLp i) * fun ω ↦ (η ω).ofLp j) ω ∂μ = 0
    rw [hind_ij.integral_mul_eq_mul_integral hstar.aestronglyMeasurable
      (hmem j).aestronglyMeasurable, hmean j, mul_zero]

section ExpectedMSE
variable {α β Ω₀ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [MeasurableSpace Ω₀]
private lemma inner_reconstructionError_self_eq (Ψ : Matrix α β ℂ) (v : EuclideanSpace ℂ α) :
    ⟪reconstructionError Ψ v, reconstructionError Ψ v⟫_ℂ = ∑ k : β, ∑ i : α, ∑ j : α,
      (star (moorePenroseMatrix Ψ k i) * moorePenroseMatrix Ψ k j) * (star (v.ofLp i) * v.ofLp j) :=
  by simp only [PiLp.inner_apply, RCLike.inner_apply, reconstructionError, Matrix.toLpLin_apply,
       mulVec, dotProduct, map_sum, map_mul, RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
     exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
       Finset.sum_congr rfl fun j _ ↦ by ring
/-- Expected squared error $\mathbb{E}[\|\Psi^\dagger \eta\|^2] = \sigma^2
\mathrm{Re}\,\mathrm{tr}((\Psi^* \Psi)^{-1})$. -/
theorem expected_normSq_reconstructionError_eq_trace_inv {μ : Measure Ω₀} {σ : ℝ}
    {η : Ω₀ → EuclideanSpace ℂ α} {Ψ : Matrix α β ℂ}
    (hΨ : (Ψᴴ * Ψ).PosDef) (hη : IsUncorrelatedNoise μ σ η) :
    ∫ ω, ‖reconstructionError Ψ (η ω)‖ ^ 2 ∂μ = σ ^ 2 * RCLike.re (Ψᴴ * Ψ)⁻¹.trace := by
  let M := moorePenroseMatrix Ψ
  have hI (k : β) (i j : α) :
      Integrable (fun ω ↦ (star (M k i) * M k j) * (star ((η ω).ofLp i) * (η ω).ofLp j)) μ :=
    (hη i j).1.const_mul _
  have hint : Integrable (fun ω ↦ ⟪reconstructionError Ψ (η ω), reconstructionError Ψ (η ω)⟫_ℂ)
      μ := by
    simp_rw [inner_reconstructionError_self_eq]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hI k i j
  have hcol (k : β) (i : α) : ∫ ω, (∑ j : α, (star (M k i) * M k j) *
      (star ((η ω).ofLp i) * (η ω).ofLp j)) ∂μ = (σ : ℂ) ^ 2 * (M k i * star (M k i)) := by
    rw [integral_finsetSum _ fun j _ ↦ hI k i j]
    simp_rw [integral_const_mul, (hη i _).2]; simp [mul_comm]
  have hrow (k : β) : ∫ ω, (∑ i : α, ∑ j : α, (star (M k i) * M k j) *
      (star ((η ω).ofLp i) * (η ω).ofLp j)) ∂μ = (σ : ℂ) ^ 2 * (M * Mᴴ) k k := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI k i j]
    simp_rw [hcol k, ← Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply]
  have hint_eq : ∫ ω, ⟪reconstructionError Ψ (η ω), reconstructionError Ψ (η ω)⟫_ℂ ∂μ =
      (σ : ℂ) ^ 2 * (Ψᴴ * Ψ)⁻¹.trace := by
    simp_rw [inner_reconstructionError_self_eq]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hI k i j]
    simp_rw [hrow, ← Finset.mul_sum]; change (σ : ℂ) ^ 2 * (M * Mᴴ).trace = _
    rw [moorePenroseMatrix_mul_conjTranspose hΨ]
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [integral_re hint, hint_eq, ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
    Complex.re_ofReal_mul]
end ExpectedMSE

/-! ## Section 4: Loewner Monotonicity and Poincaré Separation Error Bounds -/
section DynamicalMSEAndPoincare
variable {V m Ω₀ : Type*} [Fintype V] [DecidableEq V] [Fintype m] [DecidableEq m]
  [MeasurableSpace Ω₀]
/-- Full-space MSE $\mathrm{MSE}(\Omega) = \sigma^2 \mathrm{Re}\,\mathrm{tr}(C_\Omega^{-1})$. -/
noncomputable def fullSpaceMSE (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) (σ : ℝ) : ℝ :=
  σ ^ 2 * RCLike.re (frameOperator A Ω L)⁻¹.trace
theorem fullSpaceMSE_def (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) (σ : ℝ) :
    fullSpaceMSE A Ω L σ = σ ^ 2 * RCLike.re (frameOperator A Ω L)⁻¹.trace := by rfl
/-- Subspace MSE $\sigma^2 \mathrm{Re}\,\mathrm{tr}(C_{(W, \Omega)}^{-1})$. -/
noncomputable def subspaceMSE (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ)
    (σ : ℝ) : ℝ := σ ^ 2 * RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace
theorem subspaceMSE_def (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) (σ : ℝ) :
    subspaceMSE A ιW Ω L σ = σ ^ 2 * RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace := by rfl
/-- Loewner order monotonicity: $C_1 \succ 0$ and $C_2 - C_1 \succeq 0$ imply
$C_1^{-1} - C_2^{-1} \succeq 0$. -/
theorem posDef_inv_le_inv {C₁ C₂ : Matrix m m ℂ} (hC₁ : C₁.PosDef)
    (hdiff : (C₂ - C₁).PosSemidef) : (C₁⁻¹ - C₂⁻¹).PosSemidef := by
  have hC₂ : C₂.PosDef := by simpa only [add_sub_cancel] using hC₁.add_posSemidef hdiff
  let _ : Invertible C₁ := hC₁.isUnit.invertible; let _ : Invertible C₂ := hC₂.isUnit.invertible
  have h1 : (Matrix.fromBlocks C₁ (1 : Matrix m m ℂ) (1 : Matrix m m ℂ)ᴴ C₁⁻¹).PosSemidef := by
    rw [PosDef.fromBlocks₁₁ (1 : Matrix m m ℂ) C₁⁻¹ hC₁]; simpa using PosSemidef.zero
  let P : Matrix m (m ⊕ m) ℂ := Matrix.of (fun i j ↦ Sum.elim ((1 : Matrix m m ℂ) i) 0 j)
  have hP : Pᴴ * (C₂ - C₁) * P = Matrix.fromBlocks (C₂ - C₁) 0 0 (0 : Matrix m m ℂ) := by
    ext (i | i) (j | j) <;> simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hadd := h1.add (hP ▸ hdiff.conjTranspose_mul_mul_same P)
  rw [fromBlocks_add, add_sub_cancel, add_zero, add_zero, add_zero] at hadd
  simpa using (PosDef.fromBlocks₁₁ (1 : Matrix m m ℂ) C₁⁻¹ hC₂).mp hadd
/-- Trace monotonicity of matrix inversion in the Loewner order. -/
theorem re_trace_inv_le_of_posSemidef_sub {C₁ C₂ : Matrix m m ℂ} (hC₁ : C₁.PosDef)
    (hdiff : (C₂ - C₁).PosSemidef) : RCLike.re C₂⁻¹.trace ≤ RCLike.re C₁⁻¹.trace := by
  have hre := (RCLike.nonneg_iff.mp (posDef_inv_le_inv hC₁ hdiff).trace_nonneg).1
  rwa [trace_sub, map_sub, sub_nonneg] at hre
private lemma posSemidef_frameOperator_sub_of_le (A : Matrix V V ℂ) (Ω : Finset V) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) : (frameOperator A Ω L₂ - frameOperator A Ω L₁).PosSemidef := by
  let g : ℕ → Matrix V V ℂ := fun n ↦ (A ^ n)ᴴ * subSamplingMatrix Ω * (A ^ n)
  rw [frameOperator_eq_sum, frameOperator_eq_sum, Fin.sum_univ_eq_sum_range g,
    Fin.sum_univ_eq_sum_range g, ← Finset.sum_Ico_eq_sub _ hL]
  exact posSemidef_sum _ fun n _ ↦
    (posSemidef_subSamplingMatrix Ω).conjTranspose_mul_mul_same (A ^ n)
private lemma posSemidef_frameOperator_sub_of_subset (A : Matrix V V ℂ) {Ω₁ Ω₂ : Finset V}
    (hΩ : Ω₁ ⊆ Ω₂) (L : ℕ) : (frameOperator A Ω₂ L - frameOperator A Ω₁ L).PosSemidef := by
  rw [frameOperator_eq_sum_singleton A Ω₂ L, frameOperator_eq_sum_singleton A Ω₁ L,
    ← Finset.sum_sdiff hΩ, add_sub_cancel_right]
  exact posSemidef_sum _ fun v _ ↦ posSemidef_frameOperator A ({v} : Finset V) L
/-- Poincaré separation: for $\iota_W^* \iota_W = I$, $C_{(W, \Omega)}$ interlaces $C_\Omega$. -/
theorem interlaces_subspaceFrameOperator (A : Matrix V V ℂ) {ιW : Matrix V m ℂ}
    (hι : ιWᴴ * ιW = 1) (Ω : Finset V) (L : ℕ) :
    Matrix.Interlaces (isHermitian_subspaceFrameOperator A ιW Ω L)
      (isHermitian_frameOperator A Ω L) := by
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul (isHermitian_frameOperator A Ω L) hι
  have hcongr := IsHermitian.eigenvaluesInc_congr
    (subspaceFrameOperator_eq_conjTranspose_mul_frameOperator A ιW Ω L).symm
    (isHermitian_conjTranspose_mul_mul ιW (isHermitian_frameOperator A Ω L))
    (isHermitian_subspaceFrameOperator A ιW Ω L)
  refine ⟨hinter.card_le, fun i ↦ ?_⟩; rw [← hcongr]; exact hinter.2 i
/-- Pointwise Poincaré eigenvalue lower bound $\mu_i \le \rho_i$. -/
theorem eigenvaluesInc_frameOperator_le_subspaceFrameOperator (A : Matrix V V ℂ)
    {ιW : Matrix V m ℂ} (hι : ιWᴴ * ιW = 1) (Ω : Finset V) (L : ℕ) (i : Fin (Fintype.card m)) :
    (isHermitian_frameOperator A Ω L).eigenvaluesInc
      (Fin.castLE (interlaces_subspaceFrameOperator A hι Ω L).card_le i) ≤
      (isHermitian_subspaceFrameOperator A ιW Ω L).eigenvaluesInc i :=
  (interlaces_subspaceFrameOperator A hι Ω L).le_eigenvaluesInc i
private lemma eigenvaluesInc_pos_of_posDef {C : Matrix m m ℂ} (hC : C.PosDef)
    (i : Fin (Fintype.card m)) : 0 < hC.isHermitian.eigenvaluesInc i := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm
  have heq : hC.isHermitian.eigenvaluesInc i = hC.isHermitian.eigenvalues (e.symm i.rev) := by
    simp [e, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
  rw [heq]; exact hC.eigenvalues_pos _

section ImplicitDyn
variable {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {Ω Ω₁ Ω₂ : Finset V} {L L₁ L₂ : ℕ}
  {μ : Measure Ω₀} {σ : ℝ} {η : Ω₀ → EuclideanSpace ℂ (Fin L × V)}
/-- Reciprocal-eigenvalue expansion $\mathrm{MSE}(\Omega) = \sigma^2 \sum_j \mu_j(\Omega)^{-1}$. -/
theorem fullSpaceMSE_eq_mul_sum_inv_eigenvalues (hC : (frameOperator A Ω L).PosDef) (σ : ℝ) :
    fullSpaceMSE A Ω L σ = σ ^ 2 * ∑ j : V, (hC.isHermitian.eigenvalues j)⁻¹ := by
  rw [fullSpaceMSE_def, re_trace_inv_eq_sum_inv_eigenvalues hC]
/-- Reciprocal-eigenvalue expansion of `subspaceMSE`. -/
theorem subspaceMSE_eq_mul_sum_inv_eigenvalues (hCW : (subspaceFrameOperator A ιW Ω L).PosDef)
    (σ : ℝ) : subspaceMSE A ιW Ω L σ = σ ^ 2 * ∑ j : m, (hCW.isHermitian.eigenvalues j)⁻¹ := by
  rw [subspaceMSE_def, re_trace_inv_eq_sum_inv_eigenvalues hCW]
/-- Expected squared $\ell^2$ norm of $\epsilon_{(W, \Omega)}$ equals `subspaceMSE A ιW Ω L σ`. -/
theorem expected_normSq_subspace_reconstructionError
    (hCW : (subspaceFrameOperator A ιW Ω L).PosDef) (hη : IsUncorrelatedNoise μ σ η) :
    ∫ ω, ‖reconstructionError (subspaceDynamicalSamplingMatrix A ιW Ω L) (η ω)‖ ^ 2 ∂μ =
      subspaceMSE A ιW Ω L σ := expected_normSq_reconstructionError_eq_trace_inv hCW hη
/-- Expected squared $\ell^2$ norm of $\epsilon_\Omega$ equals `fullSpaceMSE A Ω L σ`. -/
theorem expected_normSq_fullSpace_reconstructionError (hC : (frameOperator A Ω L).PosDef)
    (hη : IsUncorrelatedNoise μ σ η) :
    ∫ ω, ‖reconstructionError (dynamicalSamplingMatrix A Ω L) (η ω)‖ ^ 2 ∂μ =
      fullSpaceMSE A Ω L σ := expected_normSq_reconstructionError_eq_trace_inv hC hη
/-- Expected squared $\ell^2$ norm of $\epsilon_{(W, \Omega)}$ under i.i.d. noise (Prop. 1). -/
theorem expected_normSq_subspace_reconstructionError_of_iid
    (hCW : (subspaceFrameOperator A ιW Ω L).PosDef) (hη : IsIIDZeroMeanNoise μ σ η) :
    ∫ ω, ‖reconstructionError (subspaceDynamicalSamplingMatrix A ιW Ω L) (η ω)‖ ^ 2 ∂μ =
      subspaceMSE A ιW Ω L σ :=
  expected_normSq_subspace_reconstructionError hCW hη.isUncorrelatedNoise
/-- Expected squared $\ell^2$ norm of $\epsilon_\Omega$ under i.i.d. noise (Eq. (4)). -/
theorem expected_normSq_fullSpace_reconstructionError_of_iid (hC : (frameOperator A Ω L).PosDef)
    (hη : IsIIDZeroMeanNoise μ σ η) :
    ∫ ω, ‖reconstructionError (dynamicalSamplingMatrix A Ω L) (η ω)‖ ^ 2 ∂μ =
      fullSpaceMSE A Ω L σ :=
  expected_normSq_fullSpace_reconstructionError hC hη.isUncorrelatedNoise
/-- `fullSpaceMSE` decreases monotonically as $L$ increases. -/
theorem fullSpaceMSE_anti_time (hC₁ : (frameOperator A Ω L₁).PosDef) (hL : L₁ ≤ L₂) (σ : ℝ) :
    fullSpaceMSE A Ω L₂ σ ≤ fullSpaceMSE A Ω L₁ σ :=
  mul_le_mul_of_nonneg_left (re_trace_inv_le_of_posSemidef_sub hC₁
    (posSemidef_frameOperator_sub_of_le A Ω hL)) (sq_nonneg σ)
/-- `subspaceMSE` decreases monotonically as $L$ increases. -/
theorem subspaceMSE_anti_time (hCW₁ : (subspaceFrameOperator A ιW Ω L₁).PosDef) (hL : L₁ ≤ L₂)
    (σ : ℝ) : subspaceMSE A ιW Ω L₂ σ ≤ subspaceMSE A ιW Ω L₁ σ := by
  refine mul_le_mul_of_nonneg_left (re_trace_inv_le_of_posSemidef_sub hCW₁ ?_) (sq_nonneg σ)
  rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator,
    subspaceFrameOperator_eq_conjTranspose_mul_frameOperator, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (posSemidef_frameOperator_sub_of_le A Ω hL).conjTranspose_mul_mul_same ιW
/-- `fullSpaceMSE` decreases monotonically as $\Omega$ grows. -/
theorem fullSpaceMSE_anti_subset (hC₁ : (frameOperator A Ω₁ L).PosDef) (hΩ : Ω₁ ⊆ Ω₂) (σ : ℝ) :
    fullSpaceMSE A Ω₂ L σ ≤ fullSpaceMSE A Ω₁ L σ :=
  mul_le_mul_of_nonneg_left (re_trace_inv_le_of_posSemidef_sub hC₁
    (posSemidef_frameOperator_sub_of_subset A hΩ L)) (sq_nonneg σ)
/-- `subspaceMSE` decreases monotonically as $\Omega$ grows. -/
theorem subspaceMSE_anti_subset (hCW₁ : (subspaceFrameOperator A ιW Ω₁ L).PosDef) (hΩ : Ω₁ ⊆ Ω₂)
    (σ : ℝ) : subspaceMSE A ιW Ω₂ L σ ≤ subspaceMSE A ιW Ω₁ L σ := by
  refine mul_le_mul_of_nonneg_left (re_trace_inv_le_of_posSemidef_sub hCW₁ ?_) (sq_nonneg σ)
  rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator,
    subspaceFrameOperator_eq_conjTranspose_mul_frameOperator, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (posSemidef_frameOperator_sub_of_subset A hΩ L).conjTranspose_mul_mul_same ιW
/-- Inserting $v \in V$ into $\Omega$ does not increase `fullSpaceMSE`. -/
theorem fullSpaceMSE_insert_le (hC : (frameOperator A Ω L).PosDef) (v : V) (σ : ℝ) :
    fullSpaceMSE A (insert v Ω) L σ ≤ fullSpaceMSE A Ω L σ :=
  fullSpaceMSE_anti_subset hC (Finset.subset_insert v Ω) σ
/-- Inserting $v \in V$ into $\Omega$ does not increase `subspaceMSE`. -/
theorem subspaceMSE_insert_le (hCW : (subspaceFrameOperator A ιW Ω L).PosDef) (v : V) (σ : ℝ) :
    subspaceMSE A ιW (insert v Ω) L σ ≤ subspaceMSE A ιW Ω L σ :=
  subspaceMSE_anti_subset hCW (Finset.subset_insert v Ω) σ
private lemma re_trace_inv_subspace_le_sum_map (hC : (frameOperator A Ω L).PosDef)
    (hι : ιWᴴ * ιW = 1) : RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace ≤
      ∑ k ∈ Finset.univ.map (Fin.castLEEmb (interlaces_subspaceFrameOperator A hι Ω L).card_le),
        (hC.isHermitian.eigenvaluesInc k)⁻¹ := by
  have hCW := posDef_subspaceFrameOperator_of_posDef_frameOperator hC hι
  have hinter := interlaces_subspaceFrameOperator A hι Ω L
  let emb := Fin.castLEEmb hinter.card_le
  rw [re_trace_inv_eq_sum_inv_eigenvaluesInc hCW,
    Finset.sum_map Finset.univ emb fun k ↦ (hC.isHermitian.eigenvaluesInc k)⁻¹]
  exact Finset.sum_le_sum fun i _ ↦
    inv_anti₀ (eigenvaluesInc_pos_of_posDef hC (emb i)) (hinter.le_eigenvaluesInc i)
/-- Weak Poincaré bound $\mathrm{Re}\,\mathrm{tr}(C_{(W, \Omega)}^{-1}) \le
\mathrm{Re}\,\mathrm{tr}(C_\Omega^{-1})$. -/
theorem re_trace_inv_subspaceFrameOperator_le (hC : (frameOperator A Ω L).PosDef)
    (hι : ιWᴴ * ιW = 1) : RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace ≤
      RCLike.re (frameOperator A Ω L)⁻¹.trace := by
  rw [re_trace_inv_eq_sum_inv_eigenvaluesInc hC]
  exact (re_trace_inv_subspace_le_sum_map hC hι).trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦
    inv_nonneg.mpr (eigenvaluesInc_pos_of_posDef hC k).le)
/-- Subspace restriction never increases MSE. -/
theorem subspaceMSE_le_fullSpaceMSE (hC : (frameOperator A Ω L).PosDef) (hι : ιWᴴ * ιW = 1)
    (σ : ℝ) : subspaceMSE A ιW Ω L σ ≤ fullSpaceMSE A Ω L σ :=
  mul_le_mul_of_nonneg_left (re_trace_inv_subspaceFrameOperator_le hC hι) (sq_nonneg σ)
/-- Expected squared $\ell^2$ error bound $\mathbb{E}[\|\epsilon_{(W, \Omega)}\|^2] \le
\mathbb{E}[\|\epsilon_\Omega\|^2]$. -/
theorem expected_normSq_subspace_le_fullSpace (hC : (frameOperator A Ω L).PosDef)
    (hι : ιWᴴ * ιW = 1) (hη : IsUncorrelatedNoise μ σ η) :
    ∫ ω, ‖reconstructionError (subspaceDynamicalSamplingMatrix A ιW Ω L) (η ω)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖reconstructionError (dynamicalSamplingMatrix A Ω L) (η ω)‖ ^ 2 ∂μ := by
  simpa [expected_normSq_subspace_reconstructionError
    (posDef_subspaceFrameOperator_of_posDef_frameOperator hC hι) hη,
    expected_normSq_fullSpace_reconstructionError hC hη] using subspaceMSE_le_fullSpaceMSE hC hι σ
/-- Strict Poincaré inequality $\mathrm{Re}\,\mathrm{tr}(C_{(W, \Omega)}^{-1}) <
\mathrm{Re}\,\mathrm{tr}(C_\Omega^{-1})$ when $|m| < |V|$. -/
theorem re_trace_inv_subspaceFrameOperator_lt (hC : (frameOperator A Ω L).PosDef)
    (hι : ιWᴴ * ιW = 1) (hcard : Fintype.card m < Fintype.card V) :
    RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace <
      RCLike.re (frameOperator A Ω L)⁻¹.trace := by
  let emb := Fin.castLEEmb (interlaces_subspaceFrameOperator A hι Ω L).card_le
  let k₀ : Fin (Fintype.card V) := ⟨Fintype.card m, hcard⟩
  have hk₀ : k₀ ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun i h ↦ i.isLt.ne (congr_arg Fin.val h)
  rw [re_trace_inv_eq_sum_inv_eigenvaluesInc hC]
  exact (re_trace_inv_subspace_le_sum_map hC hι).trans_lt
    (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k₀) hk₀
      (inv_pos.mpr (eigenvaluesInc_pos_of_posDef hC k₀))
      fun k _ _ ↦ inv_nonneg.mpr (eigenvaluesInc_pos_of_posDef hC k).le)
/-- Strict MSE reduction for $|m| < |V|$ and $\sigma \ne 0$. -/
theorem subspaceMSE_lt_fullSpaceMSE (hC : (frameOperator A Ω L).PosDef) (hι : ιWᴴ * ιW = 1)
    (hcard : Fintype.card m < Fintype.card V) (hσ : σ ≠ 0) :
    subspaceMSE A ιW Ω L σ < fullSpaceMSE A Ω L σ :=
  mul_lt_mul_of_pos_left (re_trace_inv_subspaceFrameOperator_lt hC hι hcard) (sq_pos_of_ne_zero hσ)
/-- Strict expected squared error bound under uncorrelated noise ($\sigma \ne 0$, $|m| < |V|$). -/
theorem expected_normSq_subspace_lt_fullSpace (hC : (frameOperator A Ω L).PosDef)
    (hι : ιWᴴ * ιW = 1) (hcard : Fintype.card m < Fintype.card V) (hσ : σ ≠ 0)
    (hη : IsUncorrelatedNoise μ σ η) :
    ∫ ω, ‖reconstructionError (subspaceDynamicalSamplingMatrix A ιW Ω L) (η ω)‖ ^ 2 ∂μ <
      ∫ ω, ‖reconstructionError (dynamicalSamplingMatrix A Ω L) (η ω)‖ ^ 2 ∂μ := by
  simpa [expected_normSq_subspace_reconstructionError
    (posDef_subspaceFrameOperator_of_posDef_frameOperator hC hι) hη,
    expected_normSq_fullSpace_reconstructionError hC hη] using
      subspaceMSE_lt_fullSpaceMSE hC hι hcard hσ
/-- Strict expected squared error bound under i.i.d. noise ($\sigma \ne 0$, $|m| < |V|$). -/
theorem expected_normSq_subspace_lt_fullSpace_of_iid (hC : (frameOperator A Ω L).PosDef)
    (hι : ιWᴴ * ιW = 1) (hcard : Fintype.card m < Fintype.card V) (hσ : σ ≠ 0)
    (hη : IsIIDZeroMeanNoise μ σ η) :
    ∫ ω, ‖reconstructionError (subspaceDynamicalSamplingMatrix A ιW Ω L) (η ω)‖ ^ 2 ∂μ <
      ∫ ω, ‖reconstructionError (dynamicalSamplingMatrix A Ω L) (η ω)‖ ^ 2 ∂μ :=
  expected_normSq_subspace_lt_fullSpace hC hι hcard hσ hη.isUncorrelatedNoise
end ImplicitDyn
end DynamicalMSEAndPoincare

/-! ## Section 5: Explicit Spectral Entries and Infinite-Horizon Limit -/
section SpectralEntries
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
/-- Isometric inclusion matrix $\iota_W \in \mathbb{C}^{V \times m}$ selecting columns of $B^*$. -/
def eigenbasisInclusion {m : Type*} (B : Matrix V V ℂ) (e : m → V) : Matrix V m ℂ :=
  (Matrix.conjTranspose B).submatrix id e
omit [Fintype V] [DecidableEq V] in
@[simp, grind =]
theorem eigenbasisInclusion_apply {m : Type*} (B : Matrix V V ℂ) (e : m → V) (v : V) (j : m) :
    eigenbasisInclusion B e v j = star (B (e j) v) := by rfl
/-- When $B \in \mathrm{U}(V, \mathbb{C})$ and $e$ is injective, $\iota_W^* \iota_W = I$. -/
theorem conjTranspose_mul_eigenbasisInclusion {m : Type*} [DecidableEq m] {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {e : m → V} (he : Function.Injective e) :
    (eigenbasisInclusion B e)ᴴ * eigenbasisInclusion B e = 1 := by
  have hBB : B * Bᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hB
  ext j₁ j₂; trans (B * Bᴴ) (e j₁) (e j₂)
  · simp [eigenbasisInclusion, Matrix.mul_apply]
  · rw [hBB]; simp [Matrix.one_apply, he.eq_iff]
/-- Principal $m \times m$ submatrix identity $C_{(W, \Omega)} = (B C_\Omega B^*)|_{e \times e}$. -/
theorem subspaceFrameOperator_eigenbasisInclusion {m : Type*} (A B : Matrix V V ℂ) (e : m → V)
    (Ω : Finset V) (L : ℕ) : subspaceFrameOperator A (eigenbasisInclusion B e) Ω L =
      (B * frameOperator A Ω L * Bᴴ).submatrix e e := by
  rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator]; ext; simp [Matrix.mul_apply]
/-- For $B \in \mathrm{U}(V, \mathbb{C})$, the range of `eigenbasisInclusion B Subtype.val` on
$\{v : V \mid (\mathrm{block}\,v).\mathrm{val} < k\}$ equals `paleyWienerSpace B block k`. -/
theorem range_eigenbasisInclusion_paleyWienerSpace {n : ℕ} {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (block : V → Fin n) (k : ℕ) :
    LinearMap.range
        (eigenbasisInclusion B (Subtype.val : {v : V // (block v).val < k} → V)).toEuclideanLin =
      paleyWienerSpace B block k := by
  rw [paleyWienerSpace_eq_span_cols hB]
  let ι := eigenbasisInclusion B (Subtype.val : {v : V // (block v).val < k} → V)
  have hcol (v : {v : V // (block v).val < k}) :
      ι.toEuclideanLin (EuclideanSpace.single v 1) = WithLp.toLp 2 (fun x : V ↦ Bᴴ x v.1) := by
    ext x
    change (ι *ᵥ Pi.single v 1) x = Bᴴ x v.1
    rw [mulVec_single_one, Matrix.col_apply]; rfl
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    have hu : u = ∑ v : {v : V // (block v).val < k},
        u.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
      ext v; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Pi.single_apply]
    rw [hu, map_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    rw [map_smul, hcol v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v.1, v.2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_range]
    exact ⟨EuclideanSpace.single ⟨v, hv⟩ 1, hcol ⟨v, hv⟩⟩
private lemma mul_spectralMatrix_pow_subSamplingMatrix_apply {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (Ω : Finset V) (n : ℕ) (i j : V) :
    (B * ((spectralMatrix B d ^ n) * subSamplingMatrix Ω * (spectralMatrix B d ^ n)) * Bᴴ) i j =
      (((d i * d j : ℝ) : ℂ) ^ n) * ∑ v ∈ Ω, B i v * star (B j v) := by
  let D : Matrix V V ℂ := Matrix.diagonal fun k ↦ (d k : ℂ) ^ n
  have hBB : B * Bᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hB
  have hS : (B * subSamplingMatrix Ω * Bᴴ) i j = ∑ v ∈ Ω, B i v * star (B j v) := by
    rw [subSamplingMatrix_def, Matrix.mul_apply]; simp [Matrix.mul_diagonal, mul_ite, ite_mul]
  have hL : B * (spectralMatrix B d ^ n) = D * B := by
    rw [spectralMatrix_pow hB, spectralMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBB,
      Matrix.one_mul]; congr 1; ext k₁ k₂; by_cases hk : k₁ = k₂ <;> simp [D, hk]
  have hR : (spectralMatrix B d ^ n) * Bᴴ = Bᴴ * D := by
    rw [spectralMatrix_pow hB, spectralMatrix_def, Matrix.mul_assoc, hBB, Matrix.mul_one]
    congr 1; ext k₁ k₂; by_cases hk : k₁ = k₂ <;> simp [D, hk]
  have hP : B * ((spectralMatrix B d ^ n) * subSamplingMatrix Ω * (spectralMatrix B d ^ n)) * Bᴴ =
      D * (B * subSamplingMatrix Ω * Bᴴ) * D := by
    simp only [Matrix.mul_assoc] at hL hR ⊢; rw [← Matrix.mul_assoc B, hL]
    simp [Matrix.mul_assoc, hR]
  rw [hP]; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hS, Complex.ofReal_mul, mul_pow]
  ring
/-- Closed-form spectral entries of $B C_\Omega B^*$ for $A = B^* \mathrm{diag}(d) B$. -/
theorem mul_frameOperator_spectralMatrix_mul_conjTranspose_apply {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (Ω : Finset V) (L : ℕ) (i j : V) :
    (B * frameOperator (spectralMatrix B d) Ω L * Bᴴ) i j =
      (if d i * d j = 1 then (L : ℂ)
        else (1 - ((d i * d j : ℝ) : ℂ) ^ L) / (1 - ((d i * d j : ℝ) : ℂ))) *
        ∑ v ∈ Ω, B i v * star (B j v) := by
  have hgeom : (∑ n : Fin L, (((d i * d j : ℝ) : ℂ) ^ n.val)) = if d i * d j = 1 then (L : ℂ)
      else (1 - ((d i * d j : ℝ) : ℂ) ^ L) / (1 - ((d i * d j : ℝ) : ℂ)) := by
    rw [Fin.sum_univ_eq_sum_range]; split_ifs with hr
    · simp [hr]
    · have hrC : ((d i * d j : ℝ) : ℂ) ≠ 1 := by exact_mod_cast hr
      rw [geom_sum_eq hrC, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [frameOperator_eq_sum_of_isHermitian (isHermitian_spectralMatrix B d), Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_apply]
  simp_rw [mul_spectralMatrix_pow_subSamplingMatrix_apply hB d Ω _ i j, ← Finset.sum_mul, hgeom]
/-- Closed-form spectral entries of $B^* C_\Omega B$ for $A = B \mathrm{diag}(d) B^*$
(repaired Eq. (7) with factor $\sum_{v \in \Omega} \overline{b_{vi}} b_{vj}$). -/
theorem conjTranspose_mul_frameOperator_spectralMatrix_mul_apply {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (Ω : Finset V) (L : ℕ) (i j : V) :
    (Bᴴ * frameOperator (spectralMatrix Bᴴ d) Ω L * B) i j =
      (if d i * d j = 1 then (L : ℂ)
        else (1 - ((d i * d j : ℝ) : ℂ) ^ L) / (1 - ((d i * d j : ℝ) : ℂ))) *
        ∑ v ∈ Ω, star (B v i) * B v j := by
  simpa [conjTranspose_conjTranspose] using mul_frameOperator_spectralMatrix_mul_conjTranspose_apply
    (conjTranspose_mem_unitaryGroup hB) d Ω L i j
/-- Infinite-horizon limit ($L \to \infty$) of $(B C_\Omega B^*)_{i,j}$ when $|d_k| < 1$. -/
theorem tendsto_mul_frameOperator_spectralMatrix_mul_conjTranspose_apply {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {d : V → ℝ} (hd : ∀ k : V, |d k| < 1)
    (Ω : Finset V) (i j : V) :
    Tendsto (fun L : ℕ ↦ (B * frameOperator (spectralMatrix B d) Ω L * Bᴴ) i j) atTop
      (𝓝 ((1 / (1 - ((d i * d j : ℝ) : ℂ))) * ∑ v ∈ Ω, B i v * star (B j v))) := by
  let r : ℂ := ((d i * d j : ℝ) : ℂ)
  have hlt1 : |d i * d j| < 1 := by
    rw [abs_mul]; simpa using mul_lt_mul' (hd i).le (hd j) (abs_nonneg _) zero_lt_one
  have hne : d i * d j ≠ 1 := fun h1 ↦ lt_irrefl (1 : ℝ) (by rwa [h1, abs_one] at hlt1)
  have hpow : Tendsto (fun L : ℕ ↦ r ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [r, Complex.norm_real] using hlt1)
  have hquot : Tendsto (fun L : ℕ ↦ (1 - r ^ L) / (1 - r)) atTop (𝓝 (1 / (1 - r))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hpow).div_const (1 - r)
  have hfn : (fun L : ℕ ↦ (B * frameOperator (spectralMatrix B d) Ω L * Bᴴ) i j) =
      fun L : ℕ ↦ ((1 - r ^ L) / (1 - r)) * ∑ v ∈ Ω, B i v * star (B j v) := by
    ext L; rw [mul_frameOperator_spectralMatrix_mul_conjTranspose_apply hB d Ω L i j]; simp [r, hne]
  rw [hfn]; exact hquot.mul_const _
/-- Infinite-horizon limit ($L \to \infty$) of $(B C_\Omega B^*)_{i,j}$ when $d_k \in (0, 1)$. -/
theorem tendsto_mul_frameOperator_spectralMatrix_of_mem_Ioo {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {d : V → ℝ} (hd : ∀ k : V, d k ∈ Set.Ioo (0 : ℝ) 1)
    (Ω : Finset V) (i j : V) :
    Tendsto (fun L : ℕ ↦ (B * frameOperator (spectralMatrix B d) Ω L * Bᴴ) i j) atTop
      (𝓝 ((1 / (1 - ((d i * d j : ℝ) : ℂ))) * ∑ v ∈ Ω, B i v * star (B j v))) :=
  tendsto_mul_frameOperator_spectralMatrix_mul_conjTranspose_apply hB
    (fun k ↦ by rw [abs_of_pos (hd k).1]; exact (hd k).2) Ω i j
/-- Infinite-horizon limit ($L \to \infty$) of $(B^* C_\Omega B)_{i,j}$ for
$A = B \mathrm{diag}(d) B^*$ when $d_k \in (0, 1)$ (repaired Eq. (8) with factor
$\sum_{v \in \Omega} \overline{b_{vi}} b_{vj}$). -/
theorem tendsto_conjTranspose_mul_frameOperator_spectralMatrix_of_mem_Ioo {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {d : V → ℝ} (hd : ∀ k : V, d k ∈ Set.Ioo (0 : ℝ) 1)
    (Ω : Finset V) (i j : V) :
    Tendsto (fun L : ℕ ↦ (Bᴴ * frameOperator (spectralMatrix Bᴴ d) Ω L * B) i j) atTop
      (𝓝 ((1 / (1 - ((d i * d j : ℝ) : ℂ))) * ∑ v ∈ Ω, star (B v i) * B v j)) := by
  simpa [conjTranspose_conjTranspose] using
    tendsto_mul_frameOperator_spectralMatrix_of_mem_Ioo (conjTranspose_mem_unitaryGroup hB) hd Ω i j
/-- Convergence of `fullSpaceMSE A Ω L σ` as $L \to \infty$ whenever $C_\Omega(L_0) \succ 0$ for
some finite horizon $L_0$ (`main.tex` line 531). -/
theorem exists_tendsto_fullSpaceMSE_of_posDef {A : Matrix V V ℂ} {Ω : Finset V} {L₀ : ℕ}
    (hC₀ : (frameOperator A Ω L₀).PosDef) (σ : ℝ) :
    ∃ c : ℝ, Tendsto (fun L : ℕ ↦ fullSpaceMSE A Ω L σ) atTop (𝓝 c) := by
  let f : ℕ → ℝ := fun k ↦ fullSpaceMSE A Ω (k + L₀) σ
  have hpos (k : ℕ) : (frameOperator A Ω (k + L₀)).PosDef := by
    have hdiff := posSemidef_frameOperator_sub_of_le A Ω (Nat.le_add_left L₀ k)
    simpa only [add_comm (frameOperator A Ω L₀), sub_add_cancel] using hC₀.add_posSemidef hdiff
  have hanti : Antitone f := fun a b hab ↦
    fullSpaceMSE_anti_time (hpos a) (Nat.add_le_add_right hab L₀) σ
  have hbdd : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact mul_nonneg (sq_nonneg σ) (RCLike.nonneg_iff.mp (hpos k).inv.posSemidef.trace_nonneg).1⟩
  refine ⟨⨅ k, f k, (tendsto_add_atTop_iff_nat L₀).mp (tendsto_atTop_ciInf hanti hbdd)⟩
/-- Convergence of `subspaceMSE A ιW Ω L σ` as $L \to \infty$ whenever
$C_{(W, \Omega)}(L_0) \succ 0$ for some finite horizon $L_0$. -/
theorem exists_tendsto_subspaceMSE_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {Ω : Finset V} {L₀ : ℕ}
    (hCW₀ : (subspaceFrameOperator A ιW Ω L₀).PosDef) (σ : ℝ) :
    ∃ c : ℝ, Tendsto (fun L : ℕ ↦ subspaceMSE A ιW Ω L σ) atTop (𝓝 c) := by
  let f : ℕ → ℝ := fun k ↦ subspaceMSE A ιW Ω (k + L₀) σ
  have hpos (k : ℕ) : (subspaceFrameOperator A ιW Ω (k + L₀)).PosDef := by
    have hdiff : (subspaceFrameOperator A ιW Ω (k + L₀) -
        subspaceFrameOperator A ιW Ω L₀).PosSemidef := by
      rw [subspaceFrameOperator_eq_conjTranspose_mul_frameOperator,
        subspaceFrameOperator_eq_conjTranspose_mul_frameOperator,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (posSemidef_frameOperator_sub_of_le A Ω
        (Nat.le_add_left L₀ k)).conjTranspose_mul_mul_same ιW
    simpa only [add_comm (subspaceFrameOperator A ιW Ω L₀), sub_add_cancel] using
      hCW₀.add_posSemidef hdiff
  have hanti : Antitone f := fun a b hab ↦
    subspaceMSE_anti_time (hpos a) (Nat.add_le_add_right hab L₀) σ
  have hbdd : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact mul_nonneg (sq_nonneg σ) (RCLike.nonneg_iff.mp (hpos k).inv.posSemidef.trace_nonneg).1⟩
  refine ⟨⨅ k, f k, (tendsto_add_atTop_iff_nat L₀).mp (tendsto_atTop_ciInf hanti hbdd)⟩
end SpectralEntries

/-! ## Section 6: Concrete Rademacher Probability Witness and Joint $K_2$ Verification -/
/-- Uniform product probability measure on the Boolean hypercube $\alpha \to \mathrm{Bool}$. -/
noncomputable def rademacherMeasure (α : Type*) [Fintype α] : Measure (α → Bool) :=
  Measure.pi fun _ : α ↦ ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool)
private instance instIsProbabilityMeasureFairCoin :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool) where
  measure_univ := by
    simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
/-- `rademacherMeasure α` is a probability measure. -/
instance instIsProbabilityMeasureRademacher (α : Type*) [Fintype α] :
    IsProbabilityMeasure (rademacherMeasure α) := by dsimp [rademacherMeasure]; infer_instance
/-- Rademacher sign noise on $\alpha \to \mathrm{Bool}$ at scale $\sigma$. -/
noncomputable def rademacherNoise {α : Type*} (σ : ℝ) (ω : α → Bool) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun i ↦ if ω i then (σ : ℂ) else -(σ : ℂ)
/-- `rademacherNoise σ` on `rademacherMeasure α` satisfies `IsIIDZeroMeanNoise`. -/
theorem isIIDZeroMeanNoise_rademacherNoise {α : Type*} [Fintype α] (σ : ℝ) :
    IsIIDZeroMeanNoise (rademacherMeasure α) σ (rademacherNoise σ) := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let g : Bool → ℂ := fun b ↦ if b then (σ : ℂ) else -(σ : ℂ)
  have hg : Measurable g := measurable_of_finite g
  have hev (i : α) : MeasurePreserving (Function.eval i) (rademacherMeasure α) ν :=
    MeasureTheory.measurePreserving_eval (μ := fun _ : α ↦ ν) i
  have hm (k : α) : Measurable (fun ω : α → Bool ↦ (rademacherNoise σ ω).ofLp k) :=
    hg.comp (measurable_pi_apply k)
  refine ⟨?_, fun i j ↦ ⟨(hm i).aemeasurable, (hm j).aemeasurable, ?_⟩, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · simpa [rademacherNoise, g, rademacherMeasure, ν] using
      iIndepFun_pi (μ := fun _ : α ↦ ν) (X := fun _ : α ↦ g) fun _ ↦ hg.aemeasurable
  · change (rademacherMeasure α).map (g ∘ _) = (rademacherMeasure α).map (g ∘ _)
    rw [← Measure.map_map hg (measurable_pi_apply i), ← Measure.map_map hg (measurable_pi_apply j),
      (hev i).map_eq, (hev j).map_eq]
  · refine MemLp.of_bound (hm i).aestronglyMeasurable |σ| (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖if ω i then (σ : ℂ) else -(σ : ℂ)‖ ≤ |σ|; cases ω i <;> simp [Complex.norm_real]
  · have hc : ∫ ω, (rademacherNoise σ ω).ofLp i ∂rademacherMeasure α = ∫ b : Bool, g b ∂ν := by
      rw [← (hev i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        hg.aestronglyMeasurable]; rfl
    have hν (b : Bool) : ν.real {b} = (2 : ℝ)⁻¹ := by simp [ν, Measure.real, smul_apply]
    rw [hc, integral_fintype (Integrable.of_finite), Fintype.sum_bool]; simp [g, hν]
  · have hn (ω : α → Bool) : ‖(rademacherNoise σ ω).ofLp i‖ ^ 2 = σ ^ 2 := by
      change ‖if ω i then (σ : ℂ) else -(σ : ℂ)‖ ^ 2 = σ ^ 2
      cases ω i <;> simp [Complex.norm_real, sq_abs]
    simp_rw [hn]; simp
private noncomputable def k2Hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • !![(1 : ℂ), 1; 1, -1]
private lemma k2Hadamard_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
private lemma k2Hadamard_mem_unitaryGroup : k2Hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [k2Hadamard, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [k2Hadamard_sq]
private lemma k2LapMatrix_eq_spectralMatrix :
    (⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ = spectralMatrix k2Hadamard ![0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, spectralMatrix_apply,
      k2Hadamard, Fin.sum_univ_two] <;> ring_nf <;> simp [k2Hadamard_sq]
/-- Joint non-vacuity witness on $K_2$ (`V = Fin 2`) with single-vertex sampling $\Omega = \{0\}$,
$L = 2$ time steps, $1$-dimensional Paley-Wiener subspace (`m = Fin 1`), and Rademacher noise. -/
theorem exists_k2_optimalSampling_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (ιW : Matrix (Fin 2) (Fin 1) ℂ),
      IsGraphOperator (⊤ : SimpleGraph (Fin 2)) A ∧ ιWᴴ * ιW = 1 ∧
      Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      (frameOperator A ({0} : Finset (Fin 2)) 2).PosDef ∧
      IsIIDZeroMeanNoise (rademacherMeasure (Fin 2 × Fin 2)) 1
        (rademacherNoise (α := Fin 2 × Fin 2) 1) ∧
      (∫ ω, ‖reconstructionError (subspaceDynamicalSamplingMatrix A ιW ({0} : Finset (Fin 2)) 2)
          (rademacherNoise 1 ω)‖ ^ 2 ∂rademacherMeasure (Fin 2 × Fin 2) <
        ∫ ω, ‖reconstructionError (dynamicalSamplingMatrix A ({0} : Finset (Fin 2)) 2)
          (rademacherNoise 1 ω)‖ ^ 2 ∂rademacherMeasure (Fin 2 × Fin 2)) := by
  let dA : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let A : Matrix (Fin 2) (Fin 2) ℂ := spectralMatrix k2Hadamard dA
  let ιW : Matrix (Fin 2) (Fin 1) ℂ := eigenbasisInclusion k2Hadamard (fun _ ↦ 0)
  have hB : k2Hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := k2Hadamard_mem_unitaryGroup
  have hGraph : IsGraphOperator (⊤ : SimpleGraph (Fin 2)) A := by
    rw [isGraphOperator_def]; use k2Hadamard, ![0, 2], dA; rw [isGraphOperatorWithBasis_def]
    exact ⟨hB, k2LapMatrix_eq_spectralMatrix, rfl, fun i ↦ by fin_cases i <;> norm_num [dA]⟩
  have hι : ιWᴴ * ιW = 1 :=
    conjTranspose_mul_eigenbasisInclusion hB (Function.injective_of_subsingleton _)
  have hA : A = !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, dA, spectralMatrix_apply, k2Hadamard, Fin.sum_univ_two] <;>
      ring_nf <;> simp [k2Hadamard_sq] <;> norm_num
  have hC : (frameOperator A ({0} : Finset (Fin 2)) 2).PosDef := by
    rw [posDef_frameOperator_iff_injective, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx
    have h0 := congr_fun (congr_arg WithLp.ofLp hx) ((0 : Fin 2), (0 : Fin 2))
    have h1 := congr_fun (congr_arg WithLp.ofLp hx) ((1 : Fin 2), (0 : Fin 2))
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.toLpLin_apply,
      dynamicalSamplingMatrix_mulVec, Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one,
      subSamplingMatrix_mulVec, Finset.mem_singleton, ↓reduceIte] at h0 h1
    have hx1 : x.ofLp 1 = 0 := by
      rw [hA] at h1; simpa [mulVec, dotProduct, Fin.sum_univ_two, h0] using h1
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [h0, hx1])
  have hiid := isIIDZeroMeanNoise_rademacherNoise (α := Fin 2 × Fin 2) 1
  exact ⟨A, ιW, hGraph, hι, by decide, hC, hiid,
    expected_normSq_subspace_lt_fullSpace_of_iid hC hι (by decide) one_ne_zero hiid⟩

/-- Source erratum counterexample for Eqs. (7)–(8) (`\label{BCB_entries}`,
`main.tex` lines 519, 522–526, 532–534 of `arXiv:2411.12670v1`): on $K_2$ with the complex unitary
Laplacian eigenbasis $B = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & i \\ 1 & -i \end{pmatrix}$ and
graph operator $A = B \mathrm{diag}(1/2, 1/4) B^*$ satisfying $\sigma(A) \subset (0, 1)$, the
literal formula with factor $\sum_{v \in \Omega} b_{vi} \overline{b_{vj}}$ differs from
$(B^* C_\Omega B)_{0, 1}$ at $L = 1$ and in the $L \to \infty$ limit (the sharp repair uses
$\overline{b_{vi}} b_{vj}$). -/
theorem exists_k2_eq7_eq8_conjugate_counterexample :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      B ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      IsGraphOperatorWithBasis (⊤ : SimpleGraph (Fin 2)) Bᴴ ![0, 2] d A ∧
      (∀ k : Fin 2, d k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (Bᴴ * frameOperator A ({0} : Finset (Fin 2)) 1 * B) 0 1 ≠
        ((1 - ((d 0 * d 1 : ℝ) : ℂ) ^ 1) / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
          ∑ v ∈ ({0} : Finset (Fin 2)), B v 0 * star (B v 1) ∧
      Tendsto (fun L : ℕ ↦ (Bᴴ * frameOperator A ({0} : Finset (Fin 2)) L * B) 0 1) atTop
        (𝓝 ((1 / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
          ∑ v ∈ ({0} : Finset (Fin 2)), star (B v 0) * B v 1)) ∧
      ((1 / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
          ∑ v ∈ ({0} : Finset (Fin 2)), star (B v 0) * B v 1 ≠
        (1 / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
          ∑ v ∈ ({0} : Finset (Fin 2)), B v 0 * star (B v 1)) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.sqrt 2 : ℂ)⁻¹ • !![(1 : ℂ), Complex.I; 1, -Complex.I]
  let d : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let A : Matrix (Fin 2) (Fin 2) ℂ := spectralMatrix Bᴴ d
  have hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [k2Hadamard_sq] <;> norm_num
  have hB' : Bᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := conjTranspose_mem_unitaryGroup hB
  have hlap : (⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ = spectralMatrix Bᴴ ![0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        spectralMatrix_apply, B, Fin.sum_univ_two] <;>
      ring_nf <;> simp [k2Hadamard_sq]
  have hGraph : IsGraphOperatorWithBasis (⊤ : SimpleGraph (Fin 2)) Bᴴ ![0, 2] d A := by
    rw [isGraphOperatorWithBasis_def]
    exact ⟨hB', hlap, rfl, fun i ↦ by fin_cases i <;> norm_num [d]⟩
  have hd : ∀ k : Fin 2, d k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by fin_cases k <;> norm_num [d]
  have hterm_ne : star (B 0 0) * B 0 1 ≠ B 0 0 * star (B 0 1) := by
    intro heq
    have hval1 : star (B 0 0) * B 0 1 = (2 : ℂ)⁻¹ * Complex.I := by
      simp [B]; ring_nf; simp [k2Hadamard_sq]; ring
    have hval2 : B 0 0 * star (B 0 1) = -((2 : ℂ)⁻¹ * Complex.I) := by
      simp [B]; ring_nf; simp [k2Hadamard_sq]; ring
    rw [hval1, hval2] at heq
    have hI : Complex.I = 0 := by
      have h2 : (2 : ℂ)⁻¹ * Complex.I + (2 : ℂ)⁻¹ * Complex.I = 0 := by
        simpa [sub_eq_add_neg] using sub_eq_zero.mpr heq
      have h3 : (2 : ℂ) * ((2 : ℂ)⁻¹ * Complex.I + (2 : ℂ)⁻¹ * Complex.I) = 2 * Complex.I := by
        ring
      rw [h2, mul_zero] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI
  have hfac_ne : (1 - ((d 0 * d 1 : ℝ) : ℂ)) ≠ 0 := by norm_num [d]
  have hL1 : (Bᴴ * frameOperator A ({0} : Finset (Fin 2)) 1 * B) 0 1 ≠
      ((1 - ((d 0 * d 1 : ℝ) : ℂ) ^ 1) / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
        ∑ v ∈ ({0} : Finset (Fin 2)), B v 0 * star (B v 1) := by
    rw [conjTranspose_mul_frameOperator_spectralMatrix_mul_apply hB d ({0} : Finset (Fin 2)) 1 0 1]
    have hdne : d 0 * d 1 ≠ 1 := by norm_num [d]
    simp only [hdne, ↓reduceIte, pow_one, div_self hfac_ne, one_mul, Finset.sum_singleton]
    exact hterm_ne
  have hlim_ne : (1 / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
        ∑ v ∈ ({0} : Finset (Fin 2)), star (B v 0) * B v 1 ≠
      (1 / (1 - ((d 0 * d 1 : ℝ) : ℂ))) *
        ∑ v ∈ ({0} : Finset (Fin 2)), B v 0 * star (B v 1) := by
    simp only [Finset.sum_singleton]
    intro heq
    exact hterm_ne (mul_left_cancel₀ (one_div_ne_zero hfac_ne) heq)
  exact ⟨B, d, A, hB, hGraph, hd, hL1,
    tendsto_conjTranspose_mul_frameOperator_spectralMatrix_of_mem_Ioo hB hd {0} 0 1, hlim_ne⟩
end Papers.arxiv_2411_12670
