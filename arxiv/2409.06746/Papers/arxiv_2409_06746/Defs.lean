module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v1),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Preliminaries, Matrix Partitioning, and Collaborative Update Rules (`arXiv:2409.06746v1`, §§2–4)

This module formalizes the eigenvalue problem bridges, row-wise matrix partitioning, distributed
collaborative eigenvalue update operators, and Definitions 1–8 from Sections 2, 3, and 4 of Ronald
Katende, *"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v1`).

All definitions are stated on canonical `Mathlib` and `PaperLib` carriers:
- `Module.End.HasEigenvalue`, `Matrix n n ℝ`, `Matrix.IsHermitian`, `Matrix.PosDef`, and
  `Matrix.IsHermitian.eigenvalues` for real/complex eigenvalues of symmetric positive definite
  matrices and their submatrices;
- `doublyStochastic ℝ V` (`Mathlib`) for doubly stochastic communication weight matrices;
- `SimpleGraph V`, `SimpleGraph.Connected`, `SimpleGraph.lapMatrix`, and `Matrix.centeringProj V`
  for inter-agent communication graphs and consensus projections.

## Main declarations

- **Section 2.1, Assumption 1 & Definition 4 (Eigenvalues and Row Partitioning)**:
  - `hasEigenvalue_toLin'_iff`, `hasEigenvalue_map_ofReal_of_real`, `hasEigenvalue_eigenvalues`,
    `posDef_eigenvalues_pos`, `posDef_complex_eigenvalues_real_pos`: canonical eigenvalue bridges
    and Assumption 1 (all complex and real eigenvalues of `A.PosDef` are real and strictly
    positive).
  - `RowPartition`, `RowPartition.sum_blockSize`, `RowPartition.rowEmb`,
    `RowPartition.rowSubmatrix`, `RowPartition.principalSubmatrix`,
    `RowPartition.isHermitian_principalSubmatrix`, `RowPartition.posDef_principalSubmatrix`,
    `flattenSquareMatrix`, `RowPartition.flattenPrincipalSubmatrix`, `uniformRowPartition`: block
    row partitioning $\sum_{i \in V} k_i = n$, extracted blocks $\mathbf{A}^{(i)}$, principal
    submatrices, and vectorized inputs.
- **Sections 2.2.2, 3.2, 3.3 (Collaborative Update Rules & Algorithm 1)**:
  - `localDiffUpdateStep`, `localDiffUpdateIterate`: componentwise neighbor-difference update
    $\lambda_j^{(i, k+1)} = f_i + \sum_{l \in \mathcal{N}_i} \alpha_{il}
      (\lambda_j^{(l, k)} - \lambda_j^{(i, k)})$.
  - `matrixConsensusStep`, `matrixConsensusIterate`,
    `localDiffUpdateStep_eq_matrixConsensusStep_sub`, `localDiffUpdateStep_eq_sub_one_mulVec`:
    matrix update
    $\boldsymbol{\lambda}_j^{(k+1)} = \mathbf{W}\boldsymbol{\lambda}_j^{(k)} + \mathbf{f}_j$ and its
    exact algebraic difference from `localDiffUpdateStep`.
  - `dampedConsensusStep`, `dampedConsensusIterate`: external anchored convex-combination update
    $\boldsymbol{\lambda}_j^{(k+1)} =
      (1 - \gamma)\mathbf{W}\boldsymbol{\lambda}_j^{(k)} + \gamma \mathbf{f}_j$
    (an algorithmic modification documented in `README.md#formalization-notes`, distinct from
    Algorithm 1).
  - `globalEigenEstimate`, `globalEigenEstimate_const`, `abs_globalEigenEstimate_sub_le`.
- **Section 4 (Definitions 1–3, 5–8)**:
  - `agentMean`, `centeringProj_mulVec_eq_sub_agentMean`, `l2ConsensusError`,
    `pairwiseConsensusError`, norm equivalences, `estimationError`, `TimeVaryingGraph`,
    `unionGraph`, `IsConsensusVector`.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v1`):
- §2.1 (`lines 61–81`): `hasEigenvalue_toLin'_iff`, `RowPartition`, `RowPartition.rowSubmatrix`,
  `RowPartition.principalSubmatrix`.
- §2.2.2 & §§3.2–3.3 (`lines 104–127, 145–178`): `localDiffUpdateStep`, `localDiffUpdateIterate`,
  `matrixConsensusStep`, `matrixConsensusIterate`, `globalEigenEstimate`.
- §4.1 Assumption (i) (`lines 188–189`): `posDef_eigenvalues_pos`,
  `posDef_complex_eigenvalues_real_pos`.
- §4.1 Definition 1 (`lines 203–206, 224`): `agentMean`, `l2ConsensusError`,
  `pairwiseConsensusError`.
- §4.2 Definition 2 (`lines 275–279`): `estimationError`.
- §4.4 Definitions 3–8 (`lines 323–345`): `TimeVaryingGraph`, `unionGraph`,
  `Module.End.HasEigenvalue`, `doublyStochastic`, `SimpleGraph.Connected`, `IsConsensusVector`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the algebraic mismatch between
`localDiffUpdateStep` (`lines 110, 148, 169, 218, 241, 355`) and `matrixConsensusStep`
(`lines 221, 259, 358`) and its consequences for Theorem 1, Corollary 1, Theorem 2, and Theorem 4.
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### 1. Eigenvalue Bridges and Row-Wise Matrix Partitioning (§2.1 & §4.1 Assumption 1) -/

section MatrixPartitioning

/-- Characterization of `Module.End.HasEigenvalue (Matrix.toLin' A) μ` by existence of a
non-zero eigenvector $\mathbf{v}$ with $\mathbf{A}\mathbf{v} = \mu\mathbf{v}$ (§2.1 lines 63–65,
§4.4 Definition 4 lines 327–329). -/
theorem hasEigenvalue_toLin'_iff {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hmem, hv⟩
    rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply] at hmem
    exact ⟨v, hv, hmem⟩
  · rintro ⟨v, hv, heq⟩
    refine ⟨v, ?_, hv⟩
    rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
    exact heq

/-- Any real eigenvalue of `A : Matrix n n ℝ` embeds as a complex eigenvalue of
`A.map Complex.ofReal`. -/
theorem hasEigenvalue_map_ofReal_of_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) (μ : ℂ) := by
  rw [hasEigenvalue_toLin'_iff] at hμ ⊢
  obtain ⟨v, hv, heq⟩ := hμ
  refine ⟨Complex.ofReal ∘ v, ?_, ?_⟩
  · intro h0
    apply hv
    ext i
    have hi := congr_fun h0 i
    simpa [Function.comp_apply] using congrArg Complex.re hi
  · ext i
    have hi := congr_fun heq i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at hi ⊢
    exact_mod_cast hi

/-- **Assumption 1 (§4.1, lines 188–189)**: For any real symmetric positive definite matrix
$\mathbf{A} \in \mathbb{R}^{n \times n}$ (`A.PosDef`), all of its real spectral eigenvalues
`hA.isHermitian.eigenvalues i` are strictly positive. -/
theorem posDef_eigenvalues_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (i : n) :
    0 < hA.isHermitian.eigenvalues i :=
  hA.eigenvalues_pos i

/-- Every spectral eigenvalue `hA.eigenvalues i` of a real symmetric (`IsHermitian`) matrix `A`
satisfies `Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i)`. -/
theorem hasEigenvalue_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
  rw [hasEigenvalue_toLin'_iff]
  refine ⟨⇑(hA.eigenvectorBasis i), ?_, hA.mulVec_eigenvectorBasis i⟩
  intro h0
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hzero : hA.eigenvectorBasis i = 0 := by
    ext j
    exact congr_fun h0 j
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-- **Assumption 1 Complex Spectrum (§2.1 eq. 65 & §4.1 lines 188–189)**: Every complex eigenvalue
$\mu \in \mathbb{C}$ of a real symmetric positive definite matrix
$\mathbf{A} \in \mathbb{R}^{n \times n}$ (`A.PosDef`) is purely real (`μ.im = 0`) and strictly
positive (`0 < μ.re`). -/
theorem posDef_complex_eigenvalues_real_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    μ.im = 0 ∧ 0 < μ.re := by
  rw [hasEigenvalue_toLin'_iff] at hμ
  obtain ⟨v, hv, heq⟩ := hμ
  let vr : n → ℝ := fun i ↦ (v i).re
  let vi : n → ℝ := fun i ↦ (v i).im
  have hsym : ∀ i j : n, A j i = A i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.isHermitian.eq i) j
  have hdot_expand :
      star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) =
        ∑ i : n, ∑ j : n, (A i j : ℂ) * (star (v i) * v j) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdot_lhs :
      star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) =
        ((vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi) : ℝ) : ℂ) := by
    rw [hdot_expand]
    have hre :
        (∑ i : n, ∑ j : n, (A i j : ℂ) * (star (v i) * v j)).re =
          vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi) := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, dotProduct, mulVec, vr, vi]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have him : (∑ i : n, ∑ j : n, (A i j : ℂ) * (star (v i) * v j)).im = 0 := by
      have hexp :
          (∑ i : n, ∑ j : n, (A i j : ℂ) * (star (v i) * v j)).im =
            (∑ i : n, ∑ j : n, A i j * (vr i * vi j)) -
              ∑ i : n, ∑ j : n, A i j * (vi i * vr j) := by
        simp only [Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, vr, vi]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hswap : ∑ i : n, ∑ j : n, A i j * (vi i * vr j) =
          ∑ i : n, ∑ j : n, A i j * (vr i * vi j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym i j]
        ring
      linarith
    exact Complex.ext hre him
  have hdot_rhs : star v ⬝ᵥ (μ • v) = μ * ((∑ i : n, (vr i ^ 2 + vi i ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt : star (v i) * v i = ((vr i ^ 2 + vi i ^ 2 : ℝ) : ℂ) := by
      rw [sq, sq]
      apply Complex.ext <;>
        simp [vr, vi, Complex.mul_re, Complex.mul_im]
      ring
    rw [← hpt]
    ring
  set Q : ℝ := vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi)
  set S : ℝ := ∑ i : n, (vr i ^ 2 + vi i ^ 2)
  have hS_pos : 0 < S := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hj_pos : 0 < vr j ^ 2 + vi j ^ 2 := by
      have hne : vr j ≠ 0 ∨ vi j ≠ 0 := by
        by_contra h
        push Not at h
        exact hj (Complex.ext h.1 h.2)
      rcases hne with hr | hi
      · positivity
      · positivity
    exact Finset.sum_pos' (fun i _ ↦ by positivity) ⟨j, Finset.mem_univ j, hj_pos⟩
  have hquad_pos : 0 < Q := by
    have hr_nn : 0 ≤ vr ⬝ᵥ (A *ᵥ vr) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg vr
    have hi_nn : 0 ≤ vi ⬝ᵥ (A *ᵥ vi) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg vi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    by_cases hrj : vr j ≠ 0
    · have hr0 : vr ≠ 0 := fun h0 ↦ hrj (congr_fun h0 j)
      have hr_pos : 0 < vr ⬝ᵥ (A *ᵥ vr) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hr0
      dsimp only [Q]
      linarith
    · have hij : vi j ≠ 0 := fun h0 ↦ hj (Complex.ext (not_not.mp hrj) h0)
      have hi0 : vi ≠ 0 := fun h0 ↦ hij (congr_fun h0 j)
      have hi_pos : 0 < vi ⬝ᵥ (A *ᵥ vi) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hi0
      dsimp only [Q]
      linarith
  have heq_dot : (Q : ℂ) = μ * (S : ℂ) := by
    dsimp only [Q, S]
    rw [← hdot_lhs, heq, hdot_rhs]
  have him_eq : (0 : ℝ) = μ.im * S := by
    have h := congrArg Complex.im heq_dot
    rwa [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add] at h
  have hre_eq : Q = μ.re * S := by
    have h := congrArg Complex.re heq_dot
    rwa [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h
  have him_zero : μ.im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h0 | hS0
    · exact h0
    · linarith
  refine ⟨him_zero, ?_⟩
  nlinarith

/-- **Row-wise Matrix Partitioning (§2.1.1, lines 68–78)**: A partition of the row index set `n`
across agents `V`, associating to each agent $i \in V$ a block size $k_i$ and a global bijection
$\Sigma_{i \in V} \mathrm{Fin}(k_i) \simeq n$ so that $\sum_{i \in V} k_i = |n|$. -/
@[ext]
structure RowPartition (V n : Type*) [Fintype V] [Fintype n] where
  /-- Number of rows $k_i$ assigned to agent $i \in V$. -/
  blockSize : V → ℕ
  /-- Global bijection identifying partitioned local row indices $(i, r)$ with row indices in
  `n`. -/
  equiv : (Σ i : V, Fin (blockSize i)) ≃ n

namespace RowPartition

variable {V n : Type*} [Fintype V] [Fintype n]

/-- Total block row sum identity $\sum_{i \in V} k_i = |n|$ (§2.1.1 eq. 77). -/
theorem sum_blockSize (P : RowPartition V n) :
    ∑ i : V, P.blockSize i = Fintype.card n := by
  have hcard : Fintype.card (Σ i : V, Fin (P.blockSize i)) = Fintype.card n :=
    Fintype.card_congr P.equiv
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

/-- Injective row-index embedding $\iota_i : \mathrm{Fin}(k_i) \hookrightarrow n$ for agent $i$. -/
def rowEmb (P : RowPartition V n) (i : V) : Fin (P.blockSize i) ↪ n where
  toFun r := P.equiv ⟨i, r⟩
  inj' r₁ r₂ h := by
    have hsigma : (⟨i, r₁⟩ : Σ j : V, Fin (P.blockSize j)) = ⟨i, r₂⟩ := P.equiv.injective h
    exact Sigma.ext_iff.mp hsigma |>.2 |> eq_of_heq

/-- Entrywise evaluation of `RowPartition.rowEmb`. -/
@[simp, grind =]
theorem rowEmb_apply (P : RowPartition V n) (i : V) (r : Fin (P.blockSize i)) :
    P.rowEmb i r = P.equiv ⟨i, r⟩ := by
  rfl

/-- Agent $i$'s row-block submatrix $\mathbf{A}^{(i)} \in \mathbb{R}^{k_i \times n}$ (§2.1.1). -/
def rowSubmatrix (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) :
    Matrix (Fin (P.blockSize i)) n ℝ :=
  A.submatrix (P.rowEmb i) id

/-- Definitional expansion of `RowPartition.rowSubmatrix`. -/
theorem rowSubmatrix_def (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) :
    P.rowSubmatrix A i = A.submatrix (P.rowEmb i) id := by
  rfl

/-- Entrywise evaluation of `RowPartition.rowSubmatrix`. -/
@[simp, grind =]
theorem rowSubmatrix_apply (P : RowPartition V n) (A : Matrix n n ℝ) (i : V)
    (r : Fin (P.blockSize i)) (c : n) :
    P.rowSubmatrix A i r c = A (P.rowEmb i r) c := by
  rfl

/-- Agent $i$'s square $k_i \times k_i$ principal block submatrix
$\mathbf{A}^{(i)}_{\mathrm{prin}} \in \mathbb{R}^{k_i \times k_i}$ (§2.1.2 & §4.3). -/
def principalSubmatrix (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) :
    Matrix (Fin (P.blockSize i)) (Fin (P.blockSize i)) ℝ :=
  A.submatrix (P.rowEmb i) (P.rowEmb i)

/-- Definitional expansion of `RowPartition.principalSubmatrix`. -/
theorem principalSubmatrix_def (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) :
    P.principalSubmatrix A i = A.submatrix (P.rowEmb i) (P.rowEmb i) := by
  rfl

/-- Entrywise evaluation of `RowPartition.principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply (P : RowPartition V n) (A : Matrix n n ℝ) (i : V)
    (r c : Fin (P.blockSize i)) :
    P.principalSubmatrix A i r c = A (P.rowEmb i r) (P.rowEmb i c) := by
  rfl

/-- Every principal block submatrix of a symmetric matrix is symmetric. -/
theorem isHermitian_principalSubmatrix (P : RowPartition V n) {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (i : V) : (P.principalSubmatrix A i).IsHermitian :=
  hA.submatrix (P.rowEmb i)

/-- Every principal block submatrix of a positive definite matrix is positive definite, so all its
local eigenvalues $\{\lambda_j^{(i)}\}_{j=1}^{k_i}$ are real and strictly positive. -/
theorem posDef_principalSubmatrix (P : RowPartition V n) {A : Matrix n n ℝ}
    (hA : A.PosDef) (i : V) : (P.principalSubmatrix A i).PosDef :=
  hA.submatrix (P.rowEmb i).injective

end RowPartition

/-- Row-major vectorization flattening a square $k \times k$ matrix $\mathbf{S}$ into a vector in
$\mathbb{R}^{k^2}$ as neural network input (§4.3 line 309). -/
def flattenSquareMatrix {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : Fin (k * k) → ℝ :=
  fun p ↦ S (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Definitional expansion of `flattenSquareMatrix`. -/
theorem flattenSquareMatrix_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    flattenSquareMatrix S =
      fun p ↦ S (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  rfl

/-- Entrywise evaluation of `flattenSquareMatrix` at encoded pair `(r, c)`. -/
@[simp, grind =]
theorem flattenSquareMatrix_apply {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (r c : Fin k) :
    flattenSquareMatrix S (finProdFinEquiv (r, c)) = S r c := by
  simp [flattenSquareMatrix_def]

/-- Flattened principal submatrix vector $\mathrm{vec}(\mathbf{A}^{(i)}_{\mathrm{prin}}) \in
\mathbb{R}^{k_i^2}$ assigned to agent $i$ under row partition `P`. -/
def RowPartition.flattenPrincipalSubmatrix {V n : Type*} [Fintype V] [Fintype n]
    (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) :
    Fin (P.blockSize i * P.blockSize i) → ℝ :=
  flattenSquareMatrix (P.principalSubmatrix A i)

/-- Definitional expansion of `RowPartition.flattenPrincipalSubmatrix`. -/
theorem RowPartition.flattenPrincipalSubmatrix_def {V n : Type*} [Fintype V] [Fintype n]
    (P : RowPartition V n) (A : Matrix n n ℝ) (i : V) :
    P.flattenPrincipalSubmatrix A i = flattenSquareMatrix (P.principalSubmatrix A i) := by
  rfl

/-- Canonical uniform row partition of `Fin (m * b)` across `m` agents, each holding a block of
`b` rows. -/
def uniformRowPartition (m b : ℕ) : RowPartition (Fin m) (Fin (m * b)) where
  blockSize := fun _ ↦ b
  equiv := (Equiv.sigmaEquivProd (Fin m) (Fin b)).trans finProdFinEquiv

/-- Each agent's block size in `uniformRowPartition m b` equals `b`. -/
@[simp, grind =]
theorem uniformRowPartition_blockSize (m b : ℕ) (i : Fin m) :
    (uniformRowPartition m b).blockSize i = b := by
  rfl

end MatrixPartitioning

/-! ### 2. Collaborative Eigenvalue Update Rules and Algorithm 1 (§2.2.2 & §§3.2–3.3) -/

section CollaborativeUpdates

variable {V : Type*} [Fintype V]

/-- **Componentwise Neighbor-Difference Update Rule (§2.2.2 eq. 110, §3.2 eq. 148, §3.3 eq. 169,
§4.1 eq. 218)**:
$$\lambda_j^{(i, k+1)} =
  f_{\theta_i}(\mathbf{A}^{(i)})_j +
  \sum_{l \in \mathcal{N}_i} \alpha_{il} \left(\lambda_j^{(l, k)} - \lambda_j^{(i, k)}\right),$$
evaluated across all agents $i \in V$ on a communication graph $G$. -/
def localDiffUpdateStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam : V → ℝ) (i : V) : ℝ :=
  f i + ∑ l ∈ G.neighborFinset i, α i l * (lam l - lam i)

/-- Definitional expansion of `localDiffUpdateStep`. -/
theorem localDiffUpdateStep_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam : V → ℝ) (i : V) :
    localDiffUpdateStep G α f lam i =
      f i + ∑ l ∈ G.neighborFinset i, α i l * (lam l - lam i) := by
  rfl

/-- $k$-step trajectory generated by the literal Algorithm 1 update `localDiffUpdateStep`. -/
def localDiffUpdateIterate (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  (localDiffUpdateStep G α f)^[k] lam₀

/-- Base case $k = 0$ of `localDiffUpdateIterate`. -/
@[simp, grind =]
theorem localDiffUpdateIterate_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam₀ : V → ℝ) :
    localDiffUpdateIterate G α f lam₀ 0 = lam₀ := by
  rfl

/-- Successor step $k + 1$ of `localDiffUpdateIterate`. -/
@[simp, grind =]
theorem localDiffUpdateIterate_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) :
    localDiffUpdateIterate G α f lam₀ (k + 1) =
      localDiffUpdateStep G α f (localDiffUpdateIterate G α f lam₀ k) :=
  Function.iterate_succ_apply' (localDiffUpdateStep G α f) k lam₀

/-- **Matrix-Form Distributed Consensus Update (§4.1 eq. 221, §4.4 eq. 358)**:
$$\boldsymbol{\lambda}_j^{(k+1)} = \mathbf{W} \boldsymbol{\lambda}_j^{(k)} + \mathbf{f}_j,$$
where $\mathbf{W} \in \mathbb{R}^{V \times V}$ is the inter-agent weight matrix and
$\mathbf{f}_j \in \mathbb{R}^V$ is the vector of neural network predictions across agents. -/
def matrixConsensusStep (W : Matrix V V ℝ) (f lam : V → ℝ) : V → ℝ :=
  W *ᵥ lam + f

/-- Definitional expansion of `matrixConsensusStep`. -/
theorem matrixConsensusStep_def (W : Matrix V V ℝ) (f lam : V → ℝ) :
    matrixConsensusStep W f lam = W *ᵥ lam + f := by
  rfl

/-- Componentwise evaluation of `matrixConsensusStep`. -/
@[simp, grind =]
theorem matrixConsensusStep_apply (W : Matrix V V ℝ) (f lam : V → ℝ) (i : V) :
    matrixConsensusStep W f lam i = (W *ᵥ lam) i + f i := by
  rfl

/-- $k$-step trajectory $\boldsymbol{\lambda}_j^{(k)}$ generated by the matrix update
$\boldsymbol{\lambda}_j^{(k+1)} = \mathbf{W} \boldsymbol{\lambda}_j^{(k)} + \mathbf{f}_j$. -/
def matrixConsensusIterate (W : Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  (matrixConsensusStep W f)^[k] lam₀

/-- Base case $k = 0$ of `matrixConsensusIterate`. -/
@[simp, grind =]
theorem matrixConsensusIterate_zero (W : Matrix V V ℝ) (f lam₀ : V → ℝ) :
    matrixConsensusIterate W f lam₀ 0 = lam₀ := by
  rfl

/-- Successor step $k + 1$ of `matrixConsensusIterate`. -/
@[simp, grind =]
theorem matrixConsensusIterate_succ (W : Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) :
    matrixConsensusIterate W f lam₀ (k + 1) =
      W *ᵥ matrixConsensusIterate W f lam₀ k + f :=
  Function.iterate_succ_apply' (matrixConsensusStep W f) k lam₀

/-- Exact algebraic relation between the componentwise neighbor-difference update (eq. 218) and the
matrix update (eq. 221): when $\alpha_{il}$ is supported on `G.neighborFinset i` and normalized by
$\sum_{l \in \mathcal{N}_i} \alpha_{il} = 1$, `localDiffUpdateStep` equals
`matrixConsensusStep α f lam i - lam i`. -/
theorem localDiffUpdateStep_eq_matrixConsensusStep_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam : V → ℝ) (i : V)
    (hsupp : ∀ l, l ∉ G.neighborFinset i → α i l = 0)
    (hsum : ∑ l ∈ G.neighborFinset i, α i l = 1) :
    localDiffUpdateStep G α f lam i = matrixConsensusStep α f lam i - lam i := by
  classical
  rw [localDiffUpdateStep_def, matrixConsensusStep_apply, Matrix.mulVec, dotProduct]
  have h1 : ∑ l ∈ G.neighborFinset i, α i l * (lam l - lam i) =
      (∑ l ∈ G.neighborFinset i, α i l * lam l) -
        (∑ l ∈ G.neighborFinset i, α i l) * lam i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : ∑ l : V, α i l * lam l = ∑ l ∈ G.neighborFinset i, α i l * lam l := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [hsupp l hl, zero_mul]
  rw [h1, hsum, one_mul, h2]
  ring

/-- Vector-form equivalence under Assumption 3:
`localDiffUpdateStep G α f lam = (α - 1) *ᵥ lam + f`. -/
theorem localDiffUpdateStep_eq_sub_one_mulVec [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Matrix V V ℝ) (f lam : V → ℝ)
    (hsupp : ∀ i l, l ∉ G.neighborFinset i → α i l = 0)
    (hsum : ∀ i, ∑ l ∈ G.neighborFinset i, α i l = 1) :
    localDiffUpdateStep G α f lam = (α - 1) *ᵥ lam + f := by
  ext i
  rw [localDiffUpdateStep_eq_matrixConsensusStep_sub G α f lam i (hsupp i) (hsum i)]
  simp [matrixConsensusStep_apply, sub_mulVec, one_mulVec]
  ring

/-- **External Erratum-Repair Anchored / Damped Consensus Update**:
$$\boldsymbol{\lambda}_j^{(k+1)} =
  (1 - \gamma) \mathbf{W} \boldsymbol{\lambda}_j^{(k)} + \gamma \mathbf{f}_j.$$
This is an external algorithmic repair (not the paper's Algorithm 1; see
`README.md#formalization-notes`) that takes
a convex combination ($\gamma \in (0, 1)$) of the neighbor-averaged state and the local neural
network prediction, eliminating the unbounded linear drift of `matrixConsensusStep`. -/
def dampedConsensusStep (γ : ℝ) (W : Matrix V V ℝ) (f lam : V → ℝ) : V → ℝ :=
  (1 - γ) • (W *ᵥ lam) + γ • f

/-- Definitional expansion of `dampedConsensusStep`. -/
theorem dampedConsensusStep_def (γ : ℝ) (W : Matrix V V ℝ) (f lam : V → ℝ) :
    dampedConsensusStep γ W f lam = (1 - γ) • (W *ᵥ lam) + γ • f := by
  rfl

/-- $k$-step trajectory generated by the external erratum-repair update `dampedConsensusStep`. -/
def dampedConsensusIterate (γ : ℝ) (W : Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  (dampedConsensusStep γ W f)^[k] lam₀

/-- Base case $k = 0$ of `dampedConsensusIterate`. -/
@[simp, grind =]
theorem dampedConsensusIterate_zero (γ : ℝ) (W : Matrix V V ℝ) (f lam₀ : V → ℝ) :
    dampedConsensusIterate γ W f lam₀ 0 = lam₀ := by
  rfl

/-- Successor step $k + 1$ of `dampedConsensusIterate`. -/
@[simp, grind =]
theorem dampedConsensusIterate_succ (γ : ℝ) (W : Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) :
    dampedConsensusIterate γ W f lam₀ (k + 1) =
      (1 - γ) • (W *ᵥ dampedConsensusIterate γ W f lam₀ k) + γ • f :=
  Function.iterate_succ_apply' (dampedConsensusStep γ W f) k lam₀

/-- **Global Eigenvalue Update Rule (§2.2.2 eq. 121, §3.2 eq. 151, §3.3 eq. 175)**:
$$\Lambda_j^{(k+1)} = \sum_{i=1}^m \beta_i \lambda_j^{(i, k+1)},$$
combining the refined eigenvalue estimates across all agents with weights $\beta_i$. -/
def globalEigenEstimate (β lam : V → ℝ) : ℝ :=
  ∑ i : V, β i * lam i

/-- Definitional expansion of `globalEigenEstimate`. -/
theorem globalEigenEstimate_def (β lam : V → ℝ) :
    globalEigenEstimate β lam = ∑ i : V, β i * lam i := by
  rfl

/-- When the aggregation weights are normalized ($\sum_i \beta_i = 1$) and all agents agree on a
consensus value $c$, the global eigenvalue estimate equals $c$. -/
theorem globalEigenEstimate_const {β : V → ℝ} (hβ : ∑ i : V, β i = 1) (c : ℝ) :
    globalEigenEstimate β (fun _ ↦ c) = c := by
  rw [globalEigenEstimate_def, ← Finset.sum_mul, hβ, one_mul]

/-- For non-negative normalized aggregation weights ($\beta_i \ge 0$, $\sum_i \beta_i = 1$), the
global estimation error $|\Lambda_j^{(k)} - \lambda_j^*|$ is bounded by the $\beta$-weighted average
of the individual agents' estimation errors $|\lambda_j^{(i, k)} - \lambda_j^*|$. -/
theorem abs_globalEigenEstimate_sub_le {β : V → ℝ} (hβ_nonneg : ∀ i, 0 ≤ β i)
    (hβ_sum : ∑ i : V, β i = 1) (lam : V → ℝ) (lamStar : ℝ) :
    |globalEigenEstimate β lam - lamStar| ≤ ∑ i : V, β i * |lam i - lamStar| := by
  have heq : globalEigenEstimate β lam - lamStar = ∑ i : V, β i * (lam i - lamStar) := by
    calc globalEigenEstimate β lam - lamStar
        = (∑ i : V, β i * lam i) - (∑ i : V, β i) * lamStar := by
          rw [globalEigenEstimate_def, hβ_sum, one_mul]
      _ = ∑ i : V, β i * (lam i - lamStar) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hβ_nonneg i)]

end CollaborativeUpdates

/-! ### 3. Theoretical Results Definitions 1–3, 5–8 (§4.1, §4.2, §4.4) -/

section TheoreticalDefinitions

/-- The average eigenvalue estimate across all agents (`line 225`):
$$\bar{\lambda}_j^{(k)} = \frac{1}{|V|} \sum_{i \in V} \lambda_j^{(i, k)}.$$ -/
noncomputable def agentMean {V : Type*} [Fintype V] (lam : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, lam i

/-- Definitional expansion of `agentMean`. -/
theorem agentMean_def {V : Type*} [Fintype V] (lam : V → ℝ) :
    agentMean lam = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, lam i := by
  rfl

/-- Applying `Matrix.centeringProj V` to an agent estimate vector `lam` subtracts `agentMean lam`
from each component: `(centeringProj V *ᵥ lam) i = lam i - agentMean lam`. -/
@[simp, grind =]
theorem centeringProj_mulVec_eq_sub_agentMean {V : Type*} [Fintype V] [DecidableEq V]
    (lam : V → ℝ) (i : V) :
    (Matrix.centeringProj V *ᵥ lam) i = lam i - agentMean lam := by
  rw [Matrix.centeringProj_mulVec_apply, agentMean_def]

/-- **$L^2$ Consensus Error (§4.1 Theorem 1 proof, line 224)**:
$$e_2^{(k)} = \left\| \boldsymbol{\lambda}_j^{(k)} - \bar{\lambda}_j^{(k)} \mathbf{1} \right\|_2 =
  \sqrt{\sum_{i \in V} \left(\lambda_j^{(i, k)} - \bar{\lambda}_j^{(k)}\right)^2}.$$ -/
noncomputable def l2ConsensusError {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) : ℝ :=
  Real.sqrt (∑ i : V, ((Matrix.centeringProj V *ᵥ lam) i) ^ 2)

/-- Definitional expansion of `l2ConsensusError`. -/
theorem l2ConsensusError_def {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) :
    l2ConsensusError lam = Real.sqrt (∑ i : V, ((Matrix.centeringProj V *ᵥ lam) i) ^ 2) := by
  rfl

/-- `l2ConsensusError` is always non-negative. -/
theorem l2ConsensusError_nonneg {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) :
    0 ≤ l2ConsensusError lam :=
  Real.sqrt_nonneg _

/-- The square of `l2ConsensusError` is $\sum_{i \in V} (\lambda_i - \bar{\lambda})^2$. -/
@[simp, grind =]
theorem l2ConsensusError_sq {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) :
    l2ConsensusError lam ^ 2 = ∑ i : V, ((Matrix.centeringProj V *ᵥ lam) i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `l2ConsensusError lam = 0` if and only if every agent's estimate equals `agentMean lam`. -/
@[simp, grind =]
theorem l2ConsensusError_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) :
    l2ConsensusError lam = 0 ↔ ∀ i : V, lam i = agentMean lam := by
  rw [l2ConsensusError_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- **Definition 1 (§4.1, lines 203–206, Pairwise Maximum Consensus Error)**:
$$e_{\max}^{(k)} = \max_{i, l \in V} \left| \lambda_j^{(i, k)} - \lambda_j^{(l, k)} \right|,$$
defined as the supremum of $|\lambda_i - \lambda_l|$ over all pairs $(i, l) \in V \times V$
(and $0$ if $V$ is empty). -/
noncomputable def pairwiseConsensusError {V : Type*} [Fintype V] (lam : V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (V × V)).Nonempty then
    (Finset.univ : Finset (V × V)).sup' h (fun p ↦ |lam p.1 - lam p.2|)
  else 0

/-- Definitional expansion of `pairwiseConsensusError`. -/
theorem pairwiseConsensusError_def {V : Type*} [Fintype V] (lam : V → ℝ) :
    pairwiseConsensusError lam =
      if h : (Finset.univ : Finset (V × V)).Nonempty then
        (Finset.univ : Finset (V × V)).sup' h (fun p ↦ |lam p.1 - lam p.2|)
      else 0 := by
  rfl

/-- Every pairwise difference $|\lambda_i - \lambda_l|$ is bounded above by
`pairwiseConsensusError lam`. -/
theorem abs_sub_le_pairwiseConsensusError {V : Type*} [Fintype V] (lam : V → ℝ) (i l : V) :
    |lam i - lam l| ≤ pairwiseConsensusError lam := by
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(i, l), Finset.mem_univ _⟩
  rw [pairwiseConsensusError_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : V × V ↦ |lam p.1 - lam p.2|) (Finset.mem_univ (i, l))

/-- Exact equality when a maximizing pair attains `pairwiseConsensusError`. -/
theorem pairwiseConsensusError_eq_of_pair {V : Type*} [Fintype V] (lam : V → ℝ)
    {c : ℝ} (hupper : ∀ i l : V, |lam i - lam l| ≤ c)
    (hattain : ∃ i l : V, c ≤ |lam i - lam l|) :
    pairwiseConsensusError lam = c := by
  obtain ⟨i, l, hil⟩ := hattain
  have hle : pairwiseConsensusError lam ≤ c := by
    have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(i, l), Finset.mem_univ _⟩
    rw [pairwiseConsensusError_def]
    simp only [hne, ↓reduceDIte, Finset.sup'_le_iff]
    rintro ⟨u, v⟩ _
    exact hupper u v
  exact le_antisymm hle (hil.trans (abs_sub_le_pairwiseConsensusError lam i l))

/-- `pairwiseConsensusError` is always non-negative. -/
theorem pairwiseConsensusError_nonneg {V : Type*} [Fintype V] (lam : V → ℝ) :
    0 ≤ pairwiseConsensusError lam := by
  by_cases h : (Finset.univ : Finset (V × V)).Nonempty
  · obtain ⟨⟨i, l⟩, _⟩ := h
    exact (abs_nonneg (lam i - lam l)).trans (abs_sub_le_pairwiseConsensusError lam i l)
  · simp [pairwiseConsensusError_def, h]

/-- Norm comparison between Definition 1 (`pairwiseConsensusError`) and the proof metric
(`l2ConsensusError`, line 224):
$e_{\max}(\boldsymbol{\lambda}) \le \sqrt{2}\, e_2(\boldsymbol{\lambda})$. -/
theorem pairwiseConsensusError_le_sqrt_two_mul_l2ConsensusError
    {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) :
    pairwiseConsensusError lam ≤ Real.sqrt 2 * l2ConsensusError lam := by
  have hpair : ∀ i l : V, |lam i - lam l| ≤ Real.sqrt 2 * l2ConsensusError lam := by
    intro i l
    by_cases h : i = l
    · subst h
      rw [sub_self, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (l2ConsensusError_nonneg lam)
    · set ci := (Matrix.centeringProj V *ᵥ lam) i
      set cl := (Matrix.centeringProj V *ᵥ lam) l
      have hsub : lam i - lam l = ci - cl := by simp [ci, cl]
      have h2 : (ci - cl) ^ 2 ≤ 2 * (ci ^ 2 + cl ^ 2) := by
        have : 0 ≤ (ci + cl) ^ 2 := sq_nonneg _
        linarith
      have hsum : ci ^ 2 + cl ^ 2 ≤ ∑ u : V, ((Matrix.centeringProj V *ᵥ lam) u) ^ 2 := by
        have hsub_fin : ({i, l} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hpair_sum : ∑ u ∈ ({i, l} : Finset V), ((Matrix.centeringProj V *ᵥ lam) u) ^ 2 =
            ci ^ 2 + cl ^ 2 := by
          rw [Finset.sum_pair h]
        rw [← hpair_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun _ _ _ ↦ sq_nonneg _)
      have hsq : |lam i - lam l| ^ 2 ≤ (Real.sqrt 2 * l2ConsensusError lam) ^ 2 := by
        rw [sq_abs, hsub, mul_pow, Real.sq_sqrt (by norm_num), l2ConsensusError_sq]
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq
        (mul_nonneg (Real.sqrt_nonneg _) (l2ConsensusError_nonneg lam))
        (by simpa only [sq] using hsq)
  by_cases h : (Finset.univ : Finset (V × V)).Nonempty
  · rw [pairwiseConsensusError_def]
    simp only [h, ↓reduceDIte, Finset.sup'_le_iff]
    rintro ⟨i, l⟩ _
    exact hpair i l
  · rw [pairwiseConsensusError_def]
    simp only [h, ↓reduceDIte]
    exact mul_nonneg (Real.sqrt_nonneg _) (l2ConsensusError_nonneg lam)

/-- Reverse norm comparison:
$e_2(\boldsymbol{\lambda}) \le \sqrt{|V|}\, e_{\max}(\boldsymbol{\lambda})$. -/
theorem l2ConsensusError_le_sqrt_card_mul_pairwiseConsensusError
    {V : Type*} [Fintype V] [DecidableEq V] (lam : V → ℝ) :
    l2ConsensusError lam ≤ Real.sqrt (Fintype.card V : ℝ) * pairwiseConsensusError lam := by
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcomp : ∀ i : V, |(Matrix.centeringProj V *ᵥ lam) i| ≤ pairwiseConsensusError lam := by
      intro i
      rw [centeringProj_mulVec_eq_sub_agentMean, agentMean_def]
      have hrewrite : lam i - (Fintype.card V : ℝ)⁻¹ * ∑ l : V, lam l =
          (Fintype.card V : ℝ)⁻¹ * ∑ l : V, (lam i - lam l) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hpos.ne']
      rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      have hle :
          |∑ l : V, (lam i - lam l)| ≤ (Fintype.card V : ℝ) * pairwiseConsensusError lam := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l : V, |lam i - lam l|
            ≤ ∑ _l : V, pairwiseConsensusError lam :=
              Finset.sum_le_sum fun l _ ↦ abs_sub_le_pairwiseConsensusError lam i l
          _ = (Fintype.card V : ℝ) * pairwiseConsensusError lam := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc (Fintype.card V : ℝ)⁻¹ * |∑ l : V, (lam i - lam l)|
          ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * pairwiseConsensusError lam) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
        _ = pairwiseConsensusError lam := inv_mul_cancel_left₀ hpos.ne' _
    have hsq : l2ConsensusError lam ^ 2 ≤
        (Real.sqrt (Fintype.card V : ℝ) * pairwiseConsensusError lam) ^ 2 := by
      rw [l2ConsensusError_sq, mul_pow, Real.sq_sqrt hpos.le]
      calc ∑ i : V, ((Matrix.centeringProj V *ᵥ lam) i) ^ 2
          ≤ ∑ _i : V, pairwiseConsensusError lam ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs ((Matrix.centeringProj V *ᵥ lam) i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
        _ = (Fintype.card V : ℝ) * pairwiseConsensusError lam ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg (Real.sqrt_nonneg _) (pairwiseConsensusError_nonneg lam))
      (by simpa only [sq] using hsq)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [l2ConsensusError_def, pairwiseConsensusError_def]

/-- **Definition 2 (§4.2, lines 275–279, Estimation Error)**:
$$\epsilon_j^{(i, k)} = \left| \lambda_j^{(i, k)} - \lambda_j^* \right|,$$
quantifying the difference between agent $i$'s eigenvalue estimate and the true eigenvalue
$\lambda_j^*$. -/
def estimationError {V : Type*} (lam : V → ℝ) (lamStar : ℝ) (i : V) : ℝ :=
  |lam i - lamStar|

/-- Definitional expansion of `estimationError`. -/
theorem estimationError_def {V : Type*} (lam : V → ℝ) (lamStar : ℝ) (i : V) :
    estimationError lam lamStar i = |lam i - lamStar| := by
  rfl

/-- `estimationError` is always non-negative. -/
theorem estimationError_nonneg {V : Type*} (lam : V → ℝ) (lamStar : ℝ) (i : V) :
    0 ≤ estimationError lam lamStar i :=
  abs_nonneg _

/-- `estimationError lam lamStar i = 0` if and only if `lam i = lamStar`. -/
@[simp, grind =]
theorem estimationError_eq_zero_iff {V : Type*} (lam : V → ℝ) (lamStar : ℝ) (i : V) :
    estimationError lam lamStar i = 0 ↔ lam i = lamStar := by
  rw [estimationError_def, abs_eq_zero, sub_eq_zero]

/-- **Definition 3 (§4.4, lines 323–325, Time-Varying Communication Graph)**:
A time-indexed sequence of simple graphs $\mathcal{G}_t = (\mathcal{V}, \mathcal{E}_t)$ on the
agent set $V$. -/
abbrev TimeVaryingGraph (V : Type*) := ℕ → SimpleGraph V

/-- **Infinite Union Graph (§4.4 Theorem 4 proof, line 350)**:
$$\mathcal{G}^\infty = \bigcup_{t=0}^\infty \mathcal{G}_t =
  \bigsqcup_{t : \mathbb{N}} \mathcal{G}_t,$$
in which two agents are adjacent if and only if a communication link connects them at some time
$t \in \mathbb{N}$. -/
def unionGraph {V : Type*} (G : TimeVaryingGraph V) : SimpleGraph V :=
  ⨆ t : ℕ, G t

/-- Two agents $u, v \in V$ are adjacent in `unionGraph G` iff they are adjacent in `G t` for some
$t \in \mathbb{N}$. -/
@[simp, grind =]
theorem unionGraph_adj_iff {V : Type*} (G : TimeVaryingGraph V) (u v : V) :
    (unionGraph G).Adj u v ↔ ∃ t : ℕ, (G t).Adj u v := by
  simp [unionGraph]

/-- Each time-slice graph $\mathcal{G}_t$ is a subgraph of $\mathcal{G}^\infty$. -/
theorem le_unionGraph {V : Type*} (G : TimeVaryingGraph V) (t : ℕ) :
    G t ≤ unionGraph G :=
  le_iSup G t

/-- **Definition 8 (§4.4, lines 343–345, Consensus Value)**:
A vector of agent estimates $\boldsymbol{\lambda} \in \mathbb{R}^V$ is in consensus with consensus
value $c \in \mathbb{R}$ if $\lambda_i = c$ for all $i \in V$. -/
def IsConsensusVector {V : Type*} (lam : V → ℝ) (c : ℝ) : Prop :=
  ∀ i : V, lam i = c

/-- Characterization of `IsConsensusVector`. -/
@[simp, grind =]
theorem isConsensusVector_iff {V : Type*} (lam : V → ℝ) (c : ℝ) :
    IsConsensusVector lam c ↔ ∀ i : V, lam i = c := by
  rfl

/-- The constant vector `fun _ ↦ c` is in consensus at value `c`. -/
theorem isConsensusVector_const {V : Type*} (c : ℝ) :
    IsConsensusVector (fun _ : V ↦ c) c := by
  intro _
  rfl

/-- If `lam` is a consensus vector at value `c`, both `l2ConsensusError lam` and
`pairwiseConsensusError lam` vanish. -/
theorem consensusError_eq_zero_of_isConsensusVector {V : Type*} [Fintype V] [DecidableEq V]
    {lam : V → ℝ} {c : ℝ} (h : IsConsensusVector lam c) :
    l2ConsensusError lam = 0 ∧ pairwiseConsensusError lam = 0 := by
  have hfun : lam = fun _ ↦ c := funext h
  subst hfun
  constructor
  · rw [l2ConsensusError_eq_zero_iff]
    intro i
    have : Nonempty V := ⟨i⟩
    have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [agentMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hpos]
  · by_cases hne : (Finset.univ : Finset (V × V)).Nonempty
    · simp [pairwiseConsensusError_def, hne]
    · simp [pairwiseConsensusError_def, hne]

end TheoreticalDefinitions

end Papers.arxiv_2409_06746
