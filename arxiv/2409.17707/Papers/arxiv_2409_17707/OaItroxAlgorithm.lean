module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik
   Ranjan Adhikary, Zilong Liu, "Oversampled Low Ambiguity Zone Sequences for Channel Estimation
   over Doubly Selective Channels", arXiv:2409.17707 (v1), https://arxiv.org/abs/2409.17707v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2409_17707.OaItroxMatrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# OA-ITROX Rank-1 SVD Projection, Sequence Extraction, and Algorithm 1

This module formalizes the second half of Section IV.B of Zhi Gu, Zhengchun Zhou, Pingzhi Fan,
Avik Ranjan Adhikary, and Zilong Liu, *Oversampled Low Ambiguity Zone Sequences for Channel
Estimation over Doubly Selective Channels* (`arXiv:2409.17707v1`). It provides block-to-matrix
flattening via `finProdFinEquiv`, constructs `canonicalSVD` for arbitrary square complex matrices
via `TauCeti.Analysis.InnerProductSpace.SingularValues`, proves Theorems 2 and 3 together with
their source-note counterexamples, and defines the callback-free Algorithm 1 iteration.

## Main declarations

* `Papers.arxiv_2409_17707.flattenBlockVec`, `unflattenBlockVec`, `flattenBlockMatrix`,
  `unflattenBlockMatrix`, `flattenBlockMatrix_vecOuter`,
  `blockFrobNormSq_eq_sum_flattenBlockMatrix`, `inLambda_iff_exists_flatten`: bijective flattening
  between $M \times M$ block matrices of $N \times N$ blocks and $(MN) \times (MN)$ matrices via
  `finProdFinEquiv`.
* `Papers.arxiv_2409_17707.IsUnitVec`, `SVDDecomposition`, `SVDDecomposition.diagonal`,
  `SVDDecomposition.leftMatrix`, `SVDDecomposition.rightMatrix`, `SVDDecomposition.matrix_eq`,
  `canonicalSVD`, `nonempty_svdDecomposition`, `canonicalSVD_sigma_antitone`,
  `canonicalSVD_sigma_le_zero`: unit-vector predicate, SVD interface and matrix factorization
  $\mathbf{S}\mathbf{\Sigma}\mathbf{V}^\mathrm{H} = \mathbf{Y}$, canonical existence for all
  square complex matrices via `TauCeti`, and nonincreasing singular value ordering.
* `Papers.arxiv_2409_17707.theorem_ITROX_2`, `theorem_ITROX_2_le_inLambda`,
  `erratum_theorem2_not_inLambda`: optimal rank-$1$ Frobenius projection, Frobenius optimality over
  $\Lambda$, and counterexample showing the rank-$1$ SVD matrix need not lie in $\Lambda$.
* `Papers.arxiv_2409_17707.oaSeqObjective`, `oaPhaseArg`, `oaItroxSeqUpdate`,
  `isUnimodular_oaItroxSeqUpdate`, `theorem_ITROX_3`, `theorem_ITROX_3_eq_iff`,
  `oaMatrixSeqObjective`, `oaMatrixSeqObjective_eq_flatten`,
  `erratum_eq_almost_opt3_not_equivalent`, `erratum_theorem3_stride_oob`,
  `erratum_theorem3_stride_counterexample`: closed-form unimodular sequence extraction, global
  optimality and uniqueness, matrix-level vs. decoupled objective non-equivalence counterexample,
  and counterexamples to the $k + m M$ stride formula.
* `Papers.arxiv_2409_17707.oaItroxStep`, `oaItroxIter`, `isUnimodular_oaItroxStep`,
  `isUnimodular_oaItroxIter_of_pos`, `isUnimodular_oaItroxIter`, `oaItrox_nondegenerate_witness`:
  callback-free Algorithm 1 iteration wired to `canonicalSVD`, unimodularity of all iterates, and
  joint non-vacuity witness.

## Source correspondence

* Section IV.B, Theorem 2 (`\label{theorem ITROX 2}`, lines 950--971): `IsUnitVec`,
  `SVDDecomposition`, `SVDDecomposition.leftMatrix`, `SVDDecomposition.rightMatrix`,
  `SVDDecomposition.matrix_eq`, `canonicalSVD`, `theorem_ITROX_2`, `theorem_ITROX_2_le_inLambda`.
* Section IV.B, Problems, Theorem 3, and Algorithm 1 (`\label{Algorithm ITROX}`, lines 974--1018):
  `oaMatrixSeqObjective`, `oaMatrixSeqObjective_eq_flatten`, `oaSeqObjective`, `oaPhaseArg`,
  `oaItroxSeqUpdate`, `isUnimodular_oaItroxSeqUpdate`, `theorem_ITROX_3`, `theorem_ITROX_3_eq_iff`,
  `oaItroxStep`, `oaItroxIter`, `isUnimodular_oaItroxStep`, `isUnimodular_oaItroxIter`.

## Formalization notes

* In Section IV.B, Theorem 2 (`\label{theorem ITROX 2}`, lines 956--967), the paper states that
  $\mathbf{X} = MN\,\mathbf{s}\mathbf{v}^\mathrm{H}$ (using the dominant singular vectors of
  $\mathbf{Y} \in \Gamma_Z$) is the optimal projection of $\mathbf{Y}$ onto $\Lambda$. Although
  $MN\,\mathbf{s}\mathbf{v}^\mathrm{H}$ achieves squared Frobenius distance $\le \|\mathbf{X}' -
  \mathbf{Y}\|_F^2$ for every $\mathbf{X}' \in \Lambda$ (`theorem_ITROX_2_le_inLambda`), it need
  not itself belong to $\Lambda$: for $M = 1, N = 2, Z = 0, f_\delta = 0$ and $\mathbf{Y}_{0,0} =
  \mathrm{diag}(2, 0) \in \Gamma_0$, every dominant rank-$1$ SVD approximation satisfies
  $|(2\,\mathbf{s}\mathbf{v}^\mathrm{H})_{0,0}| \ge 2 \neq 1$ (`erratum_theorem2_not_inLambda`).
* In Section IV.B (`\label{equation_almost}` and `\label{Opt_3}`, lines 976--985), the paper
  claims that minimizing $\|\mathbf{X}_{\mathbf{a}} - MN\,\mathbf{s}\mathbf{v}^\mathrm{H}\|_F^2$
  is equivalent to minimizing $\|\mathbf{x}_{\mathbf{a}} - \sqrt{MN}\mathbf{s}\|_F^2 +
  \|\mathbf{y}_{\mathbf{a}} - \sqrt{MN}\mathbf{v}\|_F^2$. The two problems are not equivalent: for
  $M = 1, N = 2, f_\delta = 0$ and unit vectors $\mathbf{s} = [4i/5, 3/5]^\mathrm{T}$,
  $\mathbf{v} = [3/5, -4i/5]^\mathrm{T}$, the closed-form sequence
  $\mathbf{a}_{\mathrm{opt}} = [(3+4i)/5, (3-4i)/5]^\mathrm{T}$ uniquely minimizes Problem,
  whereas $\mathbf{a}_{\mathrm{alt}} = [1, -1]^\mathrm{T}$ achieves strictly
  smaller matrix Frobenius error in Problem, $172/25 < 4804/625$
  (`erratum_eq_almost_opt3_not_equivalent`).
* In Section IV.B, Theorem 3 (`\label{theorem ITROX 3}`, line 990), the closed-form sequence
  update indexes the stacked vectors $\mathbf{s}, \mathbf{v} \in \mathbb{C}^{MN}$ as
  $s[k + m M]$ and $v[k + m M]$ instead of $s[k + m N]$ and $v[k + m N]$. Whenever $M \neq N$,
  using stride $M$ misaligns block entries (`erratum_theorem3_stride_counterexample` at
  $M = 2, N = 3, f_\delta = 0$), and when $M > N$ it exceeds $MN - 1$
  (`erratum_theorem3_stride_oob` at $M = 3, N = 2, m = 2, k = 1$, where $7 \ge 6$).

All proofs in this module are complete and verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_17707

open scoped BigOperators Matrix

/-! ### Section IV.B: Block-to-Matrix Flattening via `finProdFinEquiv` -/

/-- Flatten a stacked $M$-block vector $\mathbf{x} : \mathrm{Fin}\,M \to \mathrm{Fin}\,N \to
\mathbb{C}$ into a length-$MN$ vector using row-major block order `finProdFinEquiv`. -/
def flattenBlockVec {M N : ℕ} (x : Fin M → Fin N → ℂ) : Fin (M * N) → ℂ :=
  fun idx ↦ x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definitional unfolding of `flattenBlockVec`. -/
theorem flattenBlockVec_def {M N : ℕ} (x : Fin M → Fin N → ℂ) :
    flattenBlockVec x =
      fun idx : Fin (M * N) ↦
        x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Entrywise evaluation of `flattenBlockVec`. -/
theorem flattenBlockVec_apply {M N : ℕ} (x : Fin M → Fin N → ℂ) (idx : Fin (M * N)) :
    flattenBlockVec x idx =
      x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

/-- Evaluating `flattenBlockVec` at `finProdFinEquiv (m, k)` recovers `x m k`. -/
@[simp, grind =]
theorem flattenBlockVec_finProdFinEquiv {M N : ℕ} (x : Fin M → Fin N → ℂ)
    (m : Fin M) (k : Fin N) :
    flattenBlockVec x (finProdFinEquiv (m, k)) = x m k := by
  rw [flattenBlockVec_apply, Equiv.symm_apply_apply]

/-- Unflatten a length-$MN$ complex vector into $M$ blocks of length $N$ via `finProdFinEquiv`. -/
def unflattenBlockVec {M N : ℕ} (s : Fin (M * N) → ℂ) : Fin M → Fin N → ℂ :=
  fun m k ↦ s (finProdFinEquiv (m, k))

/-- Definitional unfolding of `unflattenBlockVec`. -/
theorem unflattenBlockVec_def {M N : ℕ} (s : Fin (M * N) → ℂ) :
    unflattenBlockVec s = fun (m : Fin M) (k : Fin N) ↦ s (finProdFinEquiv (m, k)) := by rfl

/-- Entrywise evaluation of `unflattenBlockVec`. -/
@[simp, grind =]
theorem unflattenBlockVec_apply {M N : ℕ} (s : Fin (M * N) → ℂ) (m : Fin M) (k : Fin N) :
    unflattenBlockVec s m k = s (finProdFinEquiv (m, k)) := by rfl

/-- Explicit block-stride evaluation `unflattenBlockVec s m k = s[k + N * m]`. -/
theorem unflattenBlockVec_apply_val {M N : ℕ} (s : Fin (M * N) → ℂ) (m : Fin M) (k : Fin N)
    (hk : (k : ℕ) + N * (m : ℕ) < M * N) :
    unflattenBlockVec s m k = s ⟨(k : ℕ) + N * (m : ℕ), hk⟩ := by
  rw [unflattenBlockVec_apply]
  exact congrArg s (Fin.ext rfl)

/-- Left inverse of `flattenBlockVec` under `unflattenBlockVec`. -/
@[simp]
theorem unflattenBlockVec_flattenBlockVec {M N : ℕ} (x : Fin M → Fin N → ℂ) :
    unflattenBlockVec (flattenBlockVec x) = x := by
  ext m k; rw [unflattenBlockVec_apply, flattenBlockVec_finProdFinEquiv]

/-- Right inverse of `unflattenBlockVec` under `flattenBlockVec`. -/
@[simp]
theorem flattenBlockVec_unflattenBlockVec {M N : ℕ} (s : Fin (M * N) → ℂ) :
    flattenBlockVec (unflattenBlockVec s) = s := by
  ext idx; rw [flattenBlockVec_apply, unflattenBlockVec_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Block-wise unimodularity is equivalent to unimodularity of the flattened vector. -/
theorem isUnimodular_flattenBlockVec_iff {M N : ℕ} (x : Fin M → Fin N → ℂ) :
    IsUnimodular (flattenBlockVec x) ↔ ∀ m : Fin M, IsUnimodular (x m) := by
  simp only [isUnimodular_iff]
  refine ⟨fun h m k ↦ ?_, fun h idx ↦ by rw [flattenBlockVec_apply]; exact h _ _⟩
  simpa [flattenBlockVec_finProdFinEquiv] using h (finProdFinEquiv (m, k))

/-- Unimodularity of a flat length-$MN$ vector is equivalent to block-wise unimodularity. -/
theorem isUnimodular_unflattenBlockVec_iff {M N : ℕ} (s : Fin (M * N) → ℂ) :
    (∀ m : Fin M, IsUnimodular (unflattenBlockVec s m)) ↔ IsUnimodular s := by
  rw [← isUnimodular_flattenBlockVec_iff, flattenBlockVec_unflattenBlockVec]

/-- Flatten an $M \times M$ block matrix of $N \times N$ complex matrices into an $(MN) \times
(MN)$ matrix via `finProdFinEquiv`. -/
def flattenBlockMatrix {M N : ℕ} (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
  fun idx₁ idx₂ ↦
    Y (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1
      (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2

/-- Definitional unfolding of `flattenBlockMatrix`. -/
theorem flattenBlockMatrix_def {M N : ℕ}
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    flattenBlockMatrix Y =
      fun idx₁ idx₂ : Fin (M * N) ↦
        Y (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1
          (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2 := by rfl

/-- Entrywise evaluation of `flattenBlockMatrix`. -/
theorem flattenBlockMatrix_apply {M N : ℕ}
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) (idx₁ idx₂ : Fin (M * N)) :
    flattenBlockMatrix Y idx₁ idx₂ =
      Y (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1
        (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2 := by rfl

/-- Evaluating `flattenBlockMatrix Y` at `finProdFinEquiv` indices recovers `Y m n i j`. -/
@[simp, grind =]
theorem flattenBlockMatrix_finProdFinEquiv {M N : ℕ}
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) (m n : Fin M) (i j : Fin N) :
    flattenBlockMatrix Y (finProdFinEquiv (m, i)) (finProdFinEquiv (n, j)) = Y m n i j := by
  rw [flattenBlockMatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Unflatten an $(MN) \times (MN)$ matrix into an $M \times M$ block matrix of $N \times N$
matrices via `finProdFinEquiv`. -/
def unflattenBlockMatrix {M N : ℕ} (A : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) :
    Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ :=
  fun m n i j ↦ A (finProdFinEquiv (m, i)) (finProdFinEquiv (n, j))

/-- Definitional unfolding of `unflattenBlockMatrix`. -/
theorem unflattenBlockMatrix_def {M N : ℕ} (A : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) :
    unflattenBlockMatrix A =
      fun m n i j ↦ A (finProdFinEquiv (m, i)) (finProdFinEquiv (n, j)) := by rfl

/-- Entrywise evaluation of `unflattenBlockMatrix`. -/
@[simp, grind =]
theorem unflattenBlockMatrix_apply {M N : ℕ} (A : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    (m n : Fin M) (i j : Fin N) :
    unflattenBlockMatrix A m n i j = A (finProdFinEquiv (m, i)) (finProdFinEquiv (n, j)) := by
  rfl

/-- Left inverse of `flattenBlockMatrix` under `unflattenBlockMatrix`. -/
@[simp]
theorem unflattenBlockMatrix_flattenBlockMatrix {M N : ℕ}
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    unflattenBlockMatrix (flattenBlockMatrix Y) = Y := by
  ext m n i j; rw [unflattenBlockMatrix_apply, flattenBlockMatrix_finProdFinEquiv]

/-- Right inverse of `unflattenBlockMatrix` under `flattenBlockMatrix`. -/
@[simp]
theorem flattenBlockMatrix_unflattenBlockMatrix {M N : ℕ}
    (A : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) :
    flattenBlockMatrix (unflattenBlockMatrix A) = A := by
  ext idx₁ idx₂
  rw [flattenBlockMatrix_apply, unflattenBlockMatrix_apply, Prod.mk.eta, Prod.mk.eta,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Flattening a block outer product `fun m n ↦ vecOuter (x m) (y n)` yields the outer product
of the flattened block vectors. -/
theorem flattenBlockMatrix_vecOuter {M N : ℕ} (x y : Fin M → Fin N → ℂ) :
    flattenBlockMatrix (fun m n ↦ vecOuter (x m) (y n)) =
      vecOuter (flattenBlockVec x) (flattenBlockVec y) := by
  ext idx₁ idx₂
  rw [flattenBlockMatrix_apply, vecOuter_apply, vecOuter_apply, flattenBlockVec_apply,
    flattenBlockVec_apply]

/-- Unflattening a scaled rank-$1$ outer product yields block-wise scaled outer products. -/
theorem unflattenBlockMatrix_smul_vecOuter {M N : ℕ} (c : ℂ) (s v : Fin (M * N) → ℂ)
    (m n : Fin M) :
    unflattenBlockMatrix (c • vecOuter s v) m n =
      c • vecOuter (unflattenBlockVec s m) (unflattenBlockVec v n) := by
  ext i j; simp [unflattenBlockMatrix_apply, vecOuter_apply, unflattenBlockVec_apply]

/-- The squared block Frobenius norm `blockFrobNormSq Y` equals the squared Frobenius norm of the
flattened matrix `flattenBlockMatrix Y`. -/
theorem blockFrobNormSq_eq_sum_flattenBlockMatrix {M N : ℕ}
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    blockFrobNormSq Y =
      ∑ idx₁ : Fin (M * N), ∑ idx₂ : Fin (M * N), ‖flattenBlockMatrix Y idx₁ idx₂‖ ^ 2 := by
  rw [blockFrobNormSq_def]
  have heq :
      (∑ idx₁ : Fin (M * N), ∑ idx₂ : Fin (M * N), ‖flattenBlockMatrix Y idx₁ idx₂‖ ^ 2) =
        ∑ p₁ : Fin M × Fin N, ∑ p₂ : Fin M × Fin N, ‖Y p₁.1 p₂.1 p₁.2 p₂.2‖ ^ 2 := by
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp]
    exact Finset.sum_congr rfl fun p₂ _ ↦ by rw [flattenBlockMatrix_finProdFinEquiv]
  rw [heq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm

/-- Squared Frobenius distance between block matrices expressed via `flattenBlockMatrix`. -/
theorem blockFrobNormSq_sub_eq_sum_flattenBlockMatrix {M N : ℕ}
    (X Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    blockFrobNormSq (fun m n ↦ X m n - Y m n) =
      ∑ idx₁ : Fin (M * N), ∑ idx₂ : Fin (M * N),
        ‖flattenBlockMatrix X idx₁ idx₂ - flattenBlockMatrix Y idx₁ idx₂‖ ^ 2 := by
  rw [blockFrobNormSq_eq_sum_flattenBlockMatrix]
  refine Finset.sum_congr rfl fun idx₁ _ ↦ Finset.sum_congr rfl fun idx₂ _ ↦ ?_
  rw [flattenBlockMatrix_apply, flattenBlockMatrix_apply, flattenBlockMatrix_apply,
    Matrix.sub_apply]

/-- Characterization of `InLambda X` in terms of unimodular flat vectors `s, v` and
`flattenBlockMatrix X = vecOuter s v`. -/
theorem inLambda_iff_exists_flatten {M N : ℕ}
    (X : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ) :
    InLambda X ↔
      ∃ s v : Fin (M * N) → ℂ,
        IsUnimodular s ∧ IsUnimodular v ∧ flattenBlockMatrix X = vecOuter s v := by
  rw [inLambda_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hXY⟩
    refine ⟨flattenBlockVec x, flattenBlockVec y,
      (isUnimodular_flattenBlockVec_iff x).mpr hx,
      (isUnimodular_flattenBlockVec_iff y).mpr hy, ?_⟩
    have hX : X = fun m n ↦ vecOuter (x m) (y n) := funext fun m ↦ funext fun n ↦ hXY m n
    rw [hX, flattenBlockMatrix_vecOuter]
  · rintro ⟨s, v, hs, hv, hflat⟩
    refine ⟨unflattenBlockVec s, unflattenBlockVec v,
      (isUnimodular_unflattenBlockVec_iff s).mpr hs,
      (isUnimodular_unflattenBlockVec_iff v).mpr hv, fun m n ↦ ?_⟩
    have hmn := congrFun (congrFun (congrArg unflattenBlockMatrix hflat) m) n
    rw [unflattenBlockMatrix_flattenBlockMatrix] at hmn
    have h1 := unflattenBlockMatrix_smul_vecOuter (1 : ℂ) s v m n
    simp only [one_smul] at h1
    exact hmn.trans h1

/-! ### Section IV.B: Canonical SVD Interface and Existence via `TauCeti` -/

/-- A complex vector $\mathbf{u} \in \mathbb{C}^D$ is a unit vector if its Euclidean energy
$\sum_{i=0}^{D-1} |u_i|^2$ equals $1$. -/
def IsUnitVec {D : ℕ} (u : Fin D → ℂ) : Prop := ∑ i : Fin D, ‖u i‖ ^ 2 = 1

/-- Definitional unfolding of `IsUnitVec`. -/
theorem isUnitVec_def {D : ℕ} (u : Fin D → ℂ) :
    IsUnitVec u = (∑ i : Fin D, ‖u i‖ ^ 2 = 1) := by rfl

/-- Characterization of `IsUnitVec` by unit Euclidean energy. -/
@[simp, grind =]
theorem isUnitVec_iff {D : ℕ} (u : Fin D → ℂ) :
    IsUnitVec u ↔ ∑ i : Fin D, ‖u i‖ ^ 2 = 1 := Iff.rfl

/-- Singular value decomposition data $\mathbf{Y} = \mathbf{S}\mathbf{\Sigma}\mathbf{V}^\mathrm{H}$
for a $D \times D$ complex matrix $\mathbf{Y}$, consisting of orthonormal left singular vectors
$\mathbf{S}_k$, orthonormal right singular vectors $\mathbf{V}_k$, and nonnegative singular values
$\sigma_k \ge 0$ ($k \in \mathrm{Fin}\,D$). -/
structure SVDDecomposition {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℂ) where
  /-- Left singular vectors $\mathbf{S}_k \in \mathbb{C}^D$ ($k \in \mathrm{Fin}\,D$). -/
  S : Fin D → Fin D → ℂ
  /-- Right singular vectors $\mathbf{V}_k \in \mathbb{C}^D$ ($k \in \mathrm{Fin}\,D$). -/
  V : Fin D → Fin D → ℂ
  /-- Singular values $\sigma_k \in \mathbb{R}$ ($k \in \mathrm{Fin}\,D$). -/
  sigma : Fin D → ℝ
  /-- All singular values are nonnegative. -/
  sigma_nonneg : ∀ k : Fin D, 0 ≤ sigma k
  /-- Orthonormality of the left singular vectors. -/
  S_orthonormal : ∀ i j : Fin D, seqInner (S i) (S j) = if i = j then 1 else 0
  /-- Orthonormality of the right singular vectors. -/
  V_orthonormal : ∀ i j : Fin D, seqInner (V i) (V j) = if i = j then 1 else 0
  /-- Parseval identity for the left singular basis. -/
  S_parseval : ∀ u : Fin D → ℂ, (∑ k : Fin D, ‖seqInner (S k) u‖ ^ 2) = ∑ i : Fin D, ‖u i‖ ^ 2
  /-- Parseval identity for the right singular basis. -/
  V_parseval : ∀ u : Fin D → ℂ, (∑ k : Fin D, ‖seqInner (V k) u‖ ^ 2) = ∑ i : Fin D, ‖u i‖ ^ 2
  /-- Matrix factorization $Y_{i,j} = \sum_{k=0}^{D-1} \sigma_k S_{k,i} V_{k,j}^*$. -/
  decomp : ∀ i j : Fin D, Y i j = ∑ k : Fin D, (sigma k : ℂ) * S k i * star (V k j)

/-- Orthonormality of standard basis vectors for `seqInner`. -/
private theorem seqInner_ite_one_zero {D : ℕ} (i j : Fin D) :
    seqInner (fun k : Fin D ↦ if i = k then (1 : ℂ) else 0)
      (fun k : Fin D ↦ if j = k then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
  rw [seqInner_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- Canonical `SVDDecomposition` for any diagonal matrix with nonnegative real diagonal entries
$\sigma_k \ge 0$. -/
def SVDDecomposition.diagonal {D : ℕ} (sigma : Fin D → ℝ) (hsigma : ∀ k : Fin D, 0 ≤ sigma k) :
    SVDDecomposition (Matrix.diagonal (fun k : Fin D ↦ (sigma k : ℂ))) where
  S k i := if k = i then 1 else 0
  V k j := if k = j then 1 else 0
  sigma := sigma
  sigma_nonneg := hsigma
  S_orthonormal := seqInner_ite_one_zero
  V_orthonormal := seqInner_ite_one_zero
  S_parseval u := Finset.sum_congr rfl fun k _ ↦ by rw [seqInner_def]; simp [ite_mul]
  V_parseval u := Finset.sum_congr rfl fun k _ ↦ by rw [seqInner_def]; simp [ite_mul]
  decomp i j := by
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp
    · simp only [hij, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Every left singular vector in an `SVDDecomposition` has unit Euclidean norm. -/
theorem SVDDecomposition.isUnitVec_S {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) (k : Fin D) : IsUnitVec (svd.S k) := by
  rw [isUnitVec_iff, ← seqEnergy_def]
  have h := svd.S_orthonormal k k
  simp only [↓reduceIte, seqInner_self_eq_seqEnergy] at h
  exact_mod_cast h

/-- Every right singular vector in an `SVDDecomposition` has unit Euclidean norm. -/
theorem SVDDecomposition.isUnitVec_V {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) (k : Fin D) : IsUnitVec (svd.V k) := by
  rw [isUnitVec_iff, ← seqEnergy_def]
  have h := svd.V_orthonormal k k
  simp only [↓reduceIte, seqInner_self_eq_seqEnergy] at h
  exact_mod_cast h

/-- Bilinear form expansion $\mathbf{s}^\mathrm{H}\mathbf{Y}\mathbf{v} =
\sum_{k=0}^{D-1} \sigma_k \langle \mathbf{S}_k, \mathbf{s} \rangle
\langle \mathbf{V}_k, \mathbf{v} \rangle^*$ in terms of an `SVDDecomposition` of $\mathbf{Y}$. -/
theorem SVDDecomposition.bilinear_eq_sum {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) (s v : Fin D → ℂ) :
    (∑ i : Fin D, ∑ j : Fin D, star (s i) * Y i j * v j) =
      ∑ k : Fin D,
        (svd.sigma k : ℂ) * seqInner (svd.S k) s * star (seqInner (svd.V k) v) := by
  have hrow :
      ∀ i : Fin D,
        (∑ j : Fin D, star (s i) * Y i j * v j) =
          ∑ k : Fin D,
            (svd.sigma k : ℂ) * (svd.S k i * star (s i)) * star (seqInner (svd.V k) v) := by
    intro i
    simp_rw [svd.decomp i, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [seqInner_def, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_mul, star_star]; ring
  simp_rw [hrow]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  symm; rw [seqInner_def, Finset.mul_sum, Finset.sum_mul]

/-- The $D \times D$ left singular vector matrix $\mathbf{S}$ whose $k$-th column is
$\mathbf{S}_k$. -/
def SVDDecomposition.leftMatrix {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) : Matrix (Fin D) (Fin D) ℂ :=
  fun i k ↦ svd.S k i

/-- Entrywise evaluation of `SVDDecomposition.leftMatrix`. -/
@[simp, grind =]
theorem SVDDecomposition.leftMatrix_apply {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) (i k : Fin D) :
    svd.leftMatrix i k = svd.S k i := by rfl

/-- The $D \times D$ right singular vector matrix $\mathbf{V}$ whose $k$-th column is
$\mathbf{V}_k$. -/
def SVDDecomposition.rightMatrix {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) : Matrix (Fin D) (Fin D) ℂ :=
  fun j k ↦ svd.V k j

/-- Entrywise evaluation of `SVDDecomposition.rightMatrix`. -/
@[simp, grind =]
theorem SVDDecomposition.rightMatrix_apply {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) (j k : Fin D) :
    svd.rightMatrix j k = svd.V k j := by rfl

/-- The left singular matrix $\mathbf{S}$ satisfies $\mathbf{S}^\mathrm{H}\mathbf{S} =
\mathbf{I}_D$. -/
theorem SVDDecomposition.leftMatrix_conjTranspose_mul_self {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) :
    svd.leftMatrix.conjTranspose * svd.leftMatrix = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ i : Fin D, svd.leftMatrix.conjTranspose k₁ i * svd.leftMatrix i k₂) =
        seqInner (svd.S k₂) (svd.S k₁) := by
    rw [seqInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  rw [hsum, svd.S_orthonormal]
  by_cases h : k₁ = k₂ <;> simp [h, Ne.symm]

/-- The right singular matrix $\mathbf{V}$ satisfies $\mathbf{V}^\mathrm{H}\mathbf{V} =
\mathbf{I}_D$. -/
theorem SVDDecomposition.rightMatrix_conjTranspose_mul_self {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) :
    svd.rightMatrix.conjTranspose * svd.rightMatrix = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ j : Fin D, svd.rightMatrix.conjTranspose k₁ j * svd.rightMatrix j k₂) =
        seqInner (svd.V k₂) (svd.V k₁) := by
    rw [seqInner_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  rw [hsum, svd.V_orthonormal]
  by_cases h : k₁ = k₂ <;> simp [h, Ne.symm]

/-- Matrix-multiplication form of the SVD factorization
$\mathbf{S}\mathbf{\Sigma}\mathbf{V}^\mathrm{H} = \mathbf{Y}$. -/
theorem SVDDecomposition.matrix_eq {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ}
    (svd : SVDDecomposition Y) :
    svd.leftMatrix * Matrix.diagonal (fun k : Fin D ↦ (svd.sigma k : ℂ)) *
      svd.rightMatrix.conjTranspose = Y := by
  ext i j
  rw [Matrix.mul_apply, svd.decomp i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, SVDDecomposition.leftMatrix_apply, Matrix.conjTranspose_apply,
    SVDDecomposition.rightMatrix_apply]
  ring

/-- Helper converting `seqInner` on `EuclideanSpace ℂ (Fin D)` to the inner product. -/
private theorem seqInner_eq_inner_euclideanSpace {D : ℕ}
    (x : EuclideanSpace ℂ (Fin D)) (u : Fin D → ℂ) :
    seqInner (fun i ↦ x i) u =
      @inner ℂ (EuclideanSpace ℂ (Fin D)) _ ((EuclideanSpace.equiv (Fin D) ℂ).symm u) x := by
  rw [seqInner_def, PiLp.inner_apply]
  simp [RCLike.inner_apply]

/-- Orthonormality of coordinate vectors from an `OrthonormalBasis` of
`EuclideanSpace ℂ (Fin D)`. -/
private theorem seqInner_onb_eq_ite {D : ℕ}
    (b : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (i j : Fin D) :
    seqInner (fun k ↦ b i k) (fun k ↦ b j k) = if i = j then 1 else 0 := by
  have h := seqInner_eq_inner_euclideanSpace (b i) (fun k ↦ b j k)
  have heqv : ((EuclideanSpace.equiv (Fin D) ℂ).symm fun k ↦ b j k) = b j := by ext k; rfl
  rw [heqv] at h
  rw [h, orthonormal_iff_ite.mp b.orthonormal j i]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Parseval identity for coordinate vectors from an `OrthonormalBasis` of
`EuclideanSpace ℂ (Fin D)`. -/
private theorem parseval_onb {D : ℕ}
    (b : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (u : Fin D → ℂ) :
    (∑ k : Fin D, ‖seqInner (fun i ↦ b k i) u‖ ^ 2) = ∑ i : Fin D, ‖u i‖ ^ 2 := by
  set x : EuclideanSpace ℂ (Fin D) := (EuclideanSpace.equiv (Fin D) ℂ).symm u
  have hsum :
      ((∑ k : Fin D, ‖seqInner (fun i ↦ b k i) u‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin D, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hterm :
        ∀ k : Fin D,
          ((‖seqInner (fun i ↦ b k i) u‖ ^ 2 : ℝ) : ℂ) =
            @inner ℂ _ _ x (b k) * @inner ℂ _ _ (b k) x := by
      intro k
      rw [seqInner_eq_inner_euclideanSpace (b k) u]
      have hconj : @inner ℂ _ _ (b k) x = star (@inner ℂ _ _ x (b k)) :=
        (inner_conj_symm (b k) x).symm
      rw [hconj]
      change _ = _ * (starRingEnd ℂ) _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    rw [b.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    calc ((‖x‖ : ℂ) ^ 2)
        = ((‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((∑ i : Fin D, ‖u i‖ ^ 2 : ℝ) : ℂ) :=
          congrArg (fun r : ℝ ↦ (r : ℂ)) (EuclideanSpace.norm_sq_eq x)
  exact Complex.ofReal_inj.mp hsum

/-- Canonical singular value decomposition for any $D \times D$ complex matrix $\mathbf{Y}$,
constructed from the singular system of `Matrix.toLin` on `EuclideanSpace ℂ (Fin D)` via
`TauCeti.Analysis.InnerProductSpace.SingularValues`. -/
noncomputable def canonicalSVD {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℂ) : SVDDecomposition Y :=
  let e := EuclideanSpace.basisFun (Fin D) ℂ
  let A := Matrix.toLin e.toBasis e.toBasis Y
  let hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin D)) = D := finrank_euclideanSpace_fin
  let w₀ := Classical.choose A.exists_orthonormalBasis_apply_eq_leftSingularVector
  let w : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) := w₀.reindex (finCongr hd)
  let v : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) :=
    A.rightSingularBasis.reindex (finCongr hd)
  { S := fun k i ↦ w k i
    V := fun k j ↦ v k j
    sigma := fun k ↦ A.singularValues (k : ℕ)
    sigma_nonneg := fun k ↦ A.singularValues_nonneg (k : ℕ)
    S_orthonormal := seqInner_onb_eq_ite w
    V_orthonormal := seqInner_onb_eq_ite v
    S_parseval := parseval_onb w
    V_parseval := parseval_onb v
    decomp := fun i j ↦ by
      have hw₀ := Classical.choose_spec A.exists_orthonormalBasis_apply_eq_leftSingularVector
      have hlhs : @inner ℂ _ _ (e i) (A (e j)) = Y i j := by
        rw [show A (e j) = ∑ r : Fin D, Y r j • e r by
          simpa [A] using Matrix.toLin_self e.toBasis e.toBasis Y j]
        rw [inner_sum]
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
        rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [Ne.symm hri])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        simp
      have hrhs :
          @inner ℂ _ _ (e i) (A (e j)) =
            ∑ k : Fin D, (A.singularValues (k : ℕ) : ℂ) * (w k i) * star (v k j) := by
        have hA := A.eq_sum_singularValues_smul_rankOne
        conv_lhs => rw [hA]
        simp only [LinearMap.coe_sum, LinearMap.coe_smul, ContinuousLinearMap.coe_coe,
          Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply, inner_sum,
          inner_smul_right]
        rw [← (finCongr hd).symm.sum_comp]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        set k' : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin D))) := (finCongr hd).symm k
        have hk'_val : (k' : ℕ) = (k : ℕ) := rfl
        have hv_k : A.rightSingularBasis k' = v k := by
          simp [v, OrthonormalBasis.reindex_apply, k']
        rw [hk'_val, hv_k]
        by_cases hσ : A.singularValues (k : ℕ) = 0
        · simp [hσ]
        · have hw_eq : w₀ k' = A.leftSingularVector k' := hw₀ k' k' rfl (hk'_val ▸ hσ)
          have hw_k : w k = w₀ k' := by simp [w, OrthonormalBasis.reindex_apply, k']
          rw [← hw_eq, ← hw_k]
          have hei : @inner ℂ _ _ (e i) (w k) = w k i :=
            EuclideanSpace.basisFun_inner (Fin D) ℂ (w k) i
          have hvj : @inner ℂ _ _ (v k) (e j) = star (v k j) := by
            rw [← inner_conj_symm, EuclideanSpace.basisFun_inner (Fin D) ℂ (v k) j]; rfl
          rw [hei, hvj]; ac_rfl
      exact hlhs.symm.trans hrhs }

/-- Every $D \times D$ complex matrix admits an `SVDDecomposition`. -/
theorem nonempty_svdDecomposition {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℂ) :
    Nonempty (SVDDecomposition Y) :=
  ⟨canonicalSVD Y⟩

/-- The singular values of `canonicalSVD Y` are nonincreasing in the index
$k \in \mathrm{Fin}\,D$. -/
theorem canonicalSVD_sigma_antitone {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℂ) :
    Antitone (canonicalSVD Y).sigma := fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij

/-- For any positive dimension $D$, index $0$ attains the maximum singular value of
`canonicalSVD Y`. -/
theorem canonicalSVD_sigma_le_zero {D : ℕ} [NeZero D] (Y : Matrix (Fin D) (Fin D) ℂ)
    (k : Fin D) :
    (canonicalSVD Y).sigma k ≤ (canonicalSVD Y).sigma 0 :=
  canonicalSVD_sigma_antitone Y (Fin.zero_le k)

/-! ### Section IV.B: Optimal Rank-1 Projection via SVD (Theorem 2 and Erratum) -/

/-- Complex squared-norm polarization identity
$\|z - w\|^2 = \|z\|^2 + \|w\|^2 - 2\,\mathrm{Re}(z^* w)$. -/
private theorem norm_sub_sq_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (star z * w).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Expansion of the squared Frobenius distance $\|D\,\mathbf{s}\mathbf{v}^\mathrm{H} -
\mathbf{Y}\|_F^2$ for unit vectors $\mathbf{s}, \mathbf{v} \in \mathbb{C}^D$. -/
private theorem frob_scale_vecOuter_sub_eq {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℂ)
    {s v : Fin D → ℂ} (hs : IsUnitVec s) (hv : IsUnitVec v) :
    (∑ i : Fin D, ∑ j : Fin D, ‖((D : ℂ) • vecOuter s v) i j - Y i j‖ ^ 2) =
      (D : ℝ) ^ 2 + (∑ i : Fin D, ∑ j : Fin D, ‖Y i j‖ ^ 2) -
        2 * (D : ℝ) * (∑ i : Fin D, ∑ j : Fin D, (star (s i) * Y i j * v j).re) := by
  have hentry : ∀ i j : Fin D, ‖((D : ℂ) • vecOuter s v) i j - Y i j‖ ^ 2 =
      (D : ℝ) ^ 2 * ‖s i‖ ^ 2 * ‖v j‖ ^ 2 + ‖Y i j‖ ^ 2 -
        2 * (D : ℝ) * (star (s i) * Y i j * v j).re := by
    intro i j
    rw [norm_sub_sq_complex]
    simp only [Matrix.smul_apply, vecOuter_apply, smul_eq_mul, norm_mul, Complex.norm_natCast,
      norm_star]
    rw [show star ((D : ℂ) * (s i * star (v j))) * Y i j =
        ((D : ℝ) : ℂ) * (star (s i) * Y i j * v j) by
      simp only [star_mul, star_natCast, star_star, Complex.ofReal_natCast]; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hnorm_sv :
      (∑ i : Fin D, ∑ j : Fin D, (D : ℝ) ^ 2 * ‖s i‖ ^ 2 * ‖v j‖ ^ 2) = (D : ℝ) ^ 2 := by
    simp_rw [← Finset.mul_sum, (isUnitVec_iff v).mp hv, mul_one, ← Finset.mul_sum,
      (isUnitVec_iff s).mp hs, mul_one]
  have hre_sum :
      (∑ i : Fin D, ∑ j : Fin D, 2 * (D : ℝ) * (star (s i) * Y i j * v j).re) =
        2 * (D : ℝ) * (∑ i : Fin D, ∑ j : Fin D, (star (s i) * Y i j * v j).re) := by
    simp_rw [← Finset.mul_sum]
  rw [hnorm_sv, hre_sum]

/-- Optimal rank-$1$ Frobenius projection via singular value decomposition (Theorem 2): given an
`SVDDecomposition` of $\mathbf{Y}$ and a dominant singular value index $k_{\max}$
($\sigma_k \le \sigma_{k_{\max}}$ for all $k$), the rank-$1$ matrix
$\mathbf{X} = D\,\mathbf{S}_{k_{\max}}\mathbf{V}_{k_{\max}}^\mathrm{H}$ achieves the maximum
bilinear alignment $\sigma_{k_{\max}}$ and minimizes $\|D\,\mathbf{s}'(\mathbf{v}')^\mathrm{H} -
\mathbf{Y}\|_F^2$ over all unit vectors $\mathbf{s}', \mathbf{v}' \in \mathbb{C}^D$. -/
theorem theorem_ITROX_2 {D : ℕ} {Y : Matrix (Fin D) (Fin D) ℂ} (svd : SVDDecomposition Y)
    {k_max : Fin D} (hmax : ∀ k : Fin D, svd.sigma k ≤ svd.sigma k_max)
    {s' v' : Fin D → ℂ} (hs' : IsUnitVec s') (hv' : IsUnitVec v') :
    (∑ i : Fin D, ∑ j : Fin D, (star (svd.S k_max i) * Y i j * svd.V k_max j).re) =
        svd.sigma k_max ∧
      (∑ i : Fin D, ∑ j : Fin D, (star (s' i) * Y i j * v' j).re) ≤ svd.sigma k_max ∧
      (∑ i : Fin D, ∑ j : Fin D,
          ‖((D : ℂ) • vecOuter (svd.S k_max) (svd.V k_max)) i j - Y i j‖ ^ 2) ≤
        ∑ i : Fin D, ∑ j : Fin D, ‖((D : ℂ) • vecOuter s' v') i j - Y i j‖ ^ 2 := by
  have hre_sum :
      ∀ s v : Fin D → ℂ,
        (∑ i : Fin D, ∑ j : Fin D, (star (s i) * Y i j * v j).re) =
          (∑ i : Fin D, ∑ j : Fin D, star (s i) * Y i j * v j).re :=
    fun _ _ ↦ by simp [Complex.re_sum]
  have hclaim1 :
      (∑ i : Fin D, ∑ j : Fin D, (star (svd.S k_max i) * Y i j * svd.V k_max j).re) =
        svd.sigma k_max := by
    rw [hre_sum, svd.bilinear_eq_sum]
    simp_rw [svd.S_orthonormal, svd.V_orthonormal]
    rw [Finset.sum_eq_single k_max (fun k _ hk ↦ by simp [hk])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k_max)))]
    simp
  have hclaim2 :
      (∑ i : Fin D, ∑ j : Fin D, (star (s' i) * Y i j * v' j).re) ≤ svd.sigma k_max := by
    rw [hre_sum, svd.bilinear_eq_sum, Complex.re_sum]
    have hterm_le :
        ∀ k : Fin D,
          ((svd.sigma k : ℂ) * seqInner (svd.S k) s' * star (seqInner (svd.V k) v')).re ≤
            svd.sigma k_max *
              ((‖seqInner (svd.S k) s'‖ ^ 2 + ‖seqInner (svd.V k) v'‖ ^ 2) / 2) := by
      intro k
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre_norm :
          (seqInner (svd.S k) s' * star (seqInner (svd.V k) v')).re ≤
            ‖seqInner (svd.S k) s'‖ * ‖seqInner (svd.V k) v'‖ := by
        refine (Complex.re_le_norm _).trans ?_; rw [norm_mul, norm_star]
      have h_amgm :
          ‖seqInner (svd.S k) s'‖ * ‖seqInner (svd.V k) v'‖ ≤
            (‖seqInner (svd.S k) s'‖ ^ 2 + ‖seqInner (svd.V k) v'‖ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq ‖seqInner (svd.S k) s'‖ ‖seqInner (svd.V k) v'‖]
      exact (mul_le_mul_of_nonneg_left (hre_norm.trans h_amgm) (svd.sigma_nonneg k)).trans
        (mul_le_mul_of_nonneg_right (hmax k) (by positivity))
    refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, svd.S_parseval s',
      svd.V_parseval v', (isUnitVec_iff s').mp hs', (isUnitVec_iff v').mp hv']
    linarith
  refine ⟨hclaim1, hclaim2, ?_⟩
  rw [frob_scale_vecOuter_sub_eq Y (svd.isUnitVec_S k_max) (svd.isUnitVec_V k_max),
    frob_scale_vecOuter_sub_eq Y hs' hv', hclaim1]
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  nlinarith

/-- Frobenius optimality over $\Lambda$: for any block matrix $\mathbf{Y}$ and any candidate
$\mathbf{X}' \in \Lambda$, the scaled dominant rank-$1$ SVD approximation
$MN\,\mathbf{S}_{k_{\max}}\mathbf{V}_{k_{\max}}^\mathrm{H}$ achieves squared Frobenius distance to
`flattenBlockMatrix Y` at most `blockFrobNormSq (fun m n ↦ X' m n - Y m n)`. -/
theorem theorem_ITROX_2_le_inLambda {M N : ℕ} [NeZero M] [NeZero N]
    (Y : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ)
    (svd : SVDDecomposition (flattenBlockMatrix Y)) {k_max : Fin (M * N)}
    (hmax : ∀ k : Fin (M * N), svd.sigma k ≤ svd.sigma k_max)
    {X' : Fin M → Fin M → Matrix (Fin N) (Fin N) ℂ} (hX' : InLambda X') :
    (∑ i : Fin (M * N), ∑ j : Fin (M * N),
      ‖((M * N : ℂ) • vecOuter (svd.S k_max) (svd.V k_max)) i j -
        flattenBlockMatrix Y i j‖ ^ 2) ≤
      blockFrobNormSq (fun m n ↦ X' m n - Y m n) := by
  rcases (inLambda_iff_exists_flatten X').mp hX' with ⟨s, v, hs, hv, hflat⟩
  set c : ℝ := 1 / Real.sqrt (M * N)
  set s' : Fin (M * N) → ℂ := fun i ↦ (c : ℂ) * s i
  set v' : Fin (M * N) → ℂ := fun j ↦ (c : ℂ) * v j
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_neZero M)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_neZero N)
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := mul_pos hM_pos hN_pos
  have hc_sq : (M : ℝ) * (N : ℝ) * c ^ 2 = 1 := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hMN_pos.le, mul_one_div, div_self hMN_pos.ne']
  have hunit : ∀ {u : Fin (M * N) → ℂ}, IsUnimodular u → IsUnitVec (fun i ↦ (c : ℂ) * u i) := by
    intro u hu
    rw [isUnitVec_iff]
    have hnorm : ∀ i : Fin (M * N), ‖(c : ℂ) * u i‖ ^ 2 = c ^ 2 := fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (isUnimodular_iff u).mp hu i,
        mul_one, sq_abs]
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, hc_sq]
  have hs' : IsUnitVec s' := hunit hs
  have hv' : IsUnitVec v' := hunit hv
  have hscale : ((M * N : ℕ) : ℂ) • vecOuter s' v' = flattenBlockMatrix X' := by
    rw [hflat]; ext i j
    have hc_mul : ((M * N : ℕ) : ℂ) * (c : ℂ) ^ 2 = 1 := by push_cast; exact_mod_cast hc_sq
    have hsc : star ((c : ℂ) * v j) = (c : ℂ) * star (v j) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    simp only [Matrix.smul_apply, vecOuter_apply, smul_eq_mul, s', v', hsc]
    rw [show ((M * N : ℕ) : ℂ) * ((c : ℂ) * s i * ((c : ℂ) * star (v j))) =
      (((M * N : ℕ) : ℂ) * (c : ℂ) ^ 2) * (s i * star (v j)) by ring, hc_mul, one_mul]
  have hopt := (theorem_ITROX_2 svd hmax hs' hv').2.2
  rw [hscale] at hopt
  simpa [Nat.cast_mul, blockFrobNormSq_sub_eq_sum_flattenBlockMatrix] using hopt

/-- Counterexample showing that Theorem 2's rank-$1$ SVD matrix
$MN\,\mathbf{s}\mathbf{v}^\mathrm{H}$ need not lie in $\Lambda$: for $M = 1$, $N = 2$, $Z = 0$,
$f_\delta = 0$, and $\mathbf{Y}_{0,0} = \mathrm{diag}(2, 0) \in \Gamma_0$, every dominant SVD
approximation $2\,\mathbf{S}_{k_{\max}}\mathbf{V}_{k_{\max}}^\mathrm{H}$ (and in particular
`canonicalSVD` at $k_{\max} = 0$) violates unimodularity at entry $(0, 0)$ and hence fails
`InLambda`. -/
theorem erratum_theorem2_not_inLambda :
    let Y : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ Matrix.diagonal ![2, 0]
    InGammaZ 0 0 Y ∧
      (∀ (svd : SVDDecomposition (flattenBlockMatrix Y)) {k_max : Fin (1 * 2)},
        (∀ k : Fin (1 * 2), svd.sigma k ≤ svd.sigma k_max) →
          ¬ InLambda (unflattenBlockMatrix ((2 : ℂ) • vecOuter (svd.S k_max) (svd.V k_max)))) ∧
      ¬ InLambda (unflattenBlockMatrix
        ((2 : ℂ) • vecOuter ((canonicalSVD (flattenBlockMatrix Y)).S 0)
          ((canonicalSVD (flattenBlockMatrix Y)).V 0))) := by
  dsimp only
  set Y : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ Matrix.diagonal ![2, 0]
  have hc0 : cyclicIdx 2 (0 + (((0 : Fin 2) : ℕ) : ℤ)) = 0 := by decide
  have hc1 : cyclicIdx 2 (0 + (((1 : Fin 2) : ℕ) : ℤ)) = 1 := by decide
  have hds0 : periodicDiagSum (Y 0 0) 0 = (2 : ℂ) := by
    rw [periodicDiagSum_def, Fin.sum_univ_two, periodicDiag_apply, periodicDiag_apply, hc0, hc1]
    simp [Y]
  have hgamma : InGammaZ 0 0 Y := by
    rw [inGammaZ_iff]
    refine ⟨hds0, fun m ↦ ?_, fun m τ hτ ↦ ?_⟩
    · obtain rfl : m = 0 := Fin.eq_zero m
      have hzeta : (∑ n : Fin 2, zetaPow 2 (((0 : Fin 1) : ℝ) * 0 * (n : ℝ))) = (2 : ℂ) := by
        simp
      rw [hzeta]; exact ⟨hds0, hds0⟩
    · rw [inConstrainedZone_iff] at hτ; omega
  have huniv :
      ∀ (svd : SVDDecomposition (flattenBlockMatrix Y)) {k_max : Fin (1 * 2)},
        (∀ k : Fin (1 * 2), svd.sigma k ≤ svd.sigma k_max) →
          ¬ InLambda (unflattenBlockMatrix ((2 : ℂ) • vecOuter (svd.S k_max) (svd.V k_max))) := by
    intro svd k_max hmax hLambda
    have hA00 : flattenBlockMatrix Y 0 0 = 2 :=
      (flattenBlockMatrix_finProdFinEquiv Y 0 0 0 0).trans (by simp [Y])
    have hA01 : flattenBlockMatrix Y 0 1 = 0 :=
      (flattenBlockMatrix_finProdFinEquiv Y 0 0 0 1).trans (by simp [Y])
    have hA10 : flattenBlockMatrix Y 1 0 = 0 :=
      (flattenBlockMatrix_finProdFinEquiv Y 0 0 1 0).trans (by simp [Y])
    have hA11 : flattenBlockMatrix Y 1 1 = 0 :=
      (flattenBlockMatrix_finProdFinEquiv Y 0 0 1 1).trans (by simp [Y])
    set s' : Fin (1 * 2) → ℂ := ![1, 0]
    have hs' : IsUnitVec s' := by rw [isUnitVec_iff, Fin.sum_univ_two]; simp [s']
    have ht2 := theorem_ITROX_2 (Y := flattenBlockMatrix Y) svd hmax hs' hs'
    have hsigma_ge : (2 : ℝ) ≤ svd.sigma k_max := by
      have h2 : (∑ i : Fin 2, ∑ j : Fin 2,
          (star (s' i) * flattenBlockMatrix Y i j * s' j).re) ≤ svd.sigma k_max := ht2.2.1
      simp only [Fin.sum_univ_two, s', Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
        star_zero, zero_mul, mul_zero, Complex.zero_re, add_zero, hA00, one_mul, mul_one,
        Complex.re_ofNat] at h2
      exact h2
    have hsigma_eq : (star (svd.S k_max 0) * 2 * svd.V k_max 0).re = svd.sigma k_max := by
      have h1 : (∑ i : Fin 2, ∑ j : Fin 2,
          (star (svd.S k_max i) * flattenBlockMatrix Y i j * svd.V k_max j).re) =
          svd.sigma k_max := ht2.1
      simp only [Fin.sum_univ_two, hA00, hA01, hA10, hA11, mul_zero, zero_mul, Complex.zero_re,
        add_zero] at h1
      exact h1
    have hnorm_ge : (2 : ℝ) ≤ ‖(2 : ℂ) * svd.S k_max 0 * star (svd.V k_max 0)‖ := by
      have hle := Complex.re_le_norm (star (svd.S k_max 0) * 2 * svd.V k_max 0)
      have hnorm_eq :
          ‖star (svd.S k_max 0) * 2 * svd.V k_max 0‖ =
            ‖(2 : ℂ) * svd.S k_max 0 * star (svd.V k_max 0)‖ := by
        simp only [norm_mul, norm_star]; ring
      linarith
    rw [inLambda_iff] at hLambda
    rcases hLambda with ⟨x, y, hx, hy, hxy⟩
    have hentry := congrFun (congrFun (hxy 0 0) 0) 0
    rw [unflattenBlockMatrix_apply, show finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)) = 0 from rfl,
      Matrix.smul_apply, vecOuter_apply, smul_eq_mul, vecOuter_apply] at hentry
    have hnorm1 : ‖(2 : ℂ) * (svd.S k_max 0 * star (svd.V k_max 0))‖ = 1 := by
      rw [hentry, norm_mul, (isUnimodular_iff (x 0)).mp (hx 0) 0, norm_star,
        (isUnimodular_iff (y 0)).mp (hy 0) 0, mul_one]
    rw [← mul_assoc] at hnorm1; linarith
  refine ⟨hgamma, huniv, huniv (canonicalSVD (flattenBlockMatrix Y))
    (canonicalSVD_sigma_le_zero (flattenBlockMatrix Y))⟩

/-! ### Section IV.B: Unimodular Sequence Extraction (Theorem 3, Erratum, and Algorithm 1) -/

/-- The sequence extraction objective
$\|\mathbf{x}_{\mathbf{a}} - \sqrt{MN}\mathbf{s}\|_F^2 +
\|\mathbf{y}_{\mathbf{a}} - \sqrt{MN}\mathbf{v}\|_F^2$
for recovering a unimodular sequence $\mathbf{a} \in \mathbb{C}^N$ from the dominant left and right
singular block vectors $\mathbf{s}, \mathbf{v}$. -/
noncomputable def oaSeqObjective {M N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ)
    (s v : Fin M → Fin N → ℂ) : ℝ :=
  ∑ m : Fin M, ∑ k : Fin N,
    (‖oaVecX M a f_delta m k - (Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
      ‖oaVecY M a f_delta m k - (Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2)

/-- Definitional unfolding of `oaSeqObjective`. -/
theorem oaSeqObjective_def {M N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ)
    (s v : Fin M → Fin N → ℂ) :
    oaSeqObjective a f_delta s v =
      ∑ m : Fin M, ∑ k : Fin N,
        (‖oaVecX M a f_delta m k - (Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
          ‖oaVecY M a f_delta m k - (Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2) := by rfl

/-- The complex phase argument
$$\frac{1}{M}\sum_{m=0}^{M-1}\sqrt{MN}\,s_{m,k}/\zeta_N^{m f_\delta k} +
\frac{1}{M}\sum_{m=0}^{M-1}\sqrt{MN}\,v_{m,k}\cdot \zeta_N^{m f_\delta k}$$
at sequence entry $k \in \mathrm{Fin}\,N$ in the closed-form sequence update. -/
noncomputable def oaPhaseArg {M N : ℕ} (f_delta : ℝ) (s v : Fin M → Fin N → ℂ)
    (k : Fin N) : ℂ :=
  (1 / (M : ℂ)) *
      (∑ m : Fin M,
        (Real.sqrt (M * N) : ℂ) * s m k / zetaPow N ((m : ℝ) * f_delta * (k : ℝ))) +
    (1 / (M : ℂ)) *
      (∑ m : Fin M,
        (Real.sqrt (M * N) : ℂ) * v m k * zetaPow N ((m : ℝ) * f_delta * (k : ℝ)))

/-- Definitional unfolding of `oaPhaseArg`. -/
theorem oaPhaseArg_def {M N : ℕ} (f_delta : ℝ) (s v : Fin M → Fin N → ℂ) (k : Fin N) :
    oaPhaseArg f_delta s v k =
      (1 / (M : ℂ)) *
          (∑ m : Fin M,
            (Real.sqrt (M * N) : ℂ) * s m k / zetaPow N ((m : ℝ) * f_delta * (k : ℝ))) +
        (1 / (M : ℂ)) *
          (∑ m : Fin M,
            (Real.sqrt (M * N) : ℂ) * v m k * zetaPow N ((m : ℝ) * f_delta * (k : ℝ))) := by rfl

/-- Closed-form unimodular sequence update
$a[k] = \exp(i\,\varphi(\mathrm{oaPhaseArg}(f_\delta, \mathbf{s}, \mathbf{v}, k)))$
for $k \in \mathrm{Fin}\,N$. -/
noncomputable def oaItroxSeqUpdate {M N : ℕ} (f_delta : ℝ) (s v : Fin M → Fin N → ℂ) :
    Fin N → ℂ :=
  fun k ↦ unitPhase (oaPhaseArg f_delta s v k)

/-- Definitional unfolding of `oaItroxSeqUpdate`. -/
theorem oaItroxSeqUpdate_def {M N : ℕ} (f_delta : ℝ) (s v : Fin M → Fin N → ℂ) :
    oaItroxSeqUpdate f_delta s v = fun k : Fin N ↦ unitPhase (oaPhaseArg f_delta s v k) := by rfl

/-- Componentwise evaluation of `oaItroxSeqUpdate`. -/
@[simp, grind =]
theorem oaItroxSeqUpdate_apply {M N : ℕ} (f_delta : ℝ) (s v : Fin M → Fin N → ℂ) (k : Fin N) :
    oaItroxSeqUpdate f_delta s v k = unitPhase (oaPhaseArg f_delta s v k) := by rfl

/-- The closed-form sequence update `oaItroxSeqUpdate f_delta s v` is always unimodular. -/
theorem isUnimodular_oaItroxSeqUpdate {M N : ℕ} (f_delta : ℝ) (s v : Fin M → Fin N → ℂ) :
    IsUnimodular (oaItroxSeqUpdate f_delta s v) := by
  rw [isUnimodular_iff]; intro k; simp

/-- For any complex number $z \in \mathbb{C}$, $\mathrm{Re}(\mathrm{unitPhase}(z)^*\,z) = \|z\|$. -/
private theorem re_star_unitPhase_mul_self (z : ℂ) :
    (star (unitPhase z) * z).re = ‖z‖ := by
  have hpolar : (‖z‖ : ℂ) * unitPhase z = z := by
    rw [unitPhase_def, mul_comm Complex.I (Complex.arg z : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hunit : star (unitPhase z) * unitPhase z = 1 := by
    rw [mul_comm]
    change (unitPhase z) * (starRingEnd ℂ) (unitPhase z) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitPhase]; norm_num
  have hprod : star (unitPhase z) * z = (‖z‖ : ℂ) := by
    calc star (unitPhase z) * z
        = star (unitPhase z) * ((‖z‖ : ℂ) * unitPhase z) := by rw [hpolar]
      _ = (‖z‖ : ℂ) * (star (unitPhase z) * unitPhase z) := by ring
      _ = (‖z‖ : ℂ) := by rw [hunit, mul_one]
  rw [hprod, Complex.ofReal_re]

/-- Pointwise expansion of `oaSeqObjective` for any unimodular sequence $\mathbf{a}$. -/
private theorem oaSeqObjective_eq_of_isUnimodular {M N : ℕ} [NeZero M] {a : Fin N → ℂ}
    (ha : IsUnimodular a) (f_delta : ℝ) (s v : Fin M → Fin N → ℂ) :
    oaSeqObjective a f_delta s v =
      (∑ k : Fin N, ∑ m : Fin M,
        (2 + ‖(Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
          ‖(Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2)) -
        2 * (M : ℝ) * ∑ k : Fin N, (star (a k) * oaPhaseArg f_delta s v k).re := by
  rw [oaSeqObjective_def, Finset.sum_comm]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hk_eq :
      ∀ k : Fin N,
        (∑ m : Fin M,
          (‖oaVecX M a f_delta m k - (Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
            ‖oaVecY M a f_delta m k - (Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2)) =
        (∑ m : Fin M,
          (2 + ‖(Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
            ‖(Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2)) -
          2 * (M : ℝ) * (star (a k) * oaPhaseArg f_delta s v k).re := by
    intro k
    have hnorm_a : ‖a k‖ = 1 := (isUnimodular_iff a).mp ha k
    have hm_eq :
        ∀ m : Fin M,
          ‖oaVecX M a f_delta m k - (Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
              ‖oaVecY M a f_delta m k - (Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2 =
            (2 + ‖(Real.sqrt (M * N) : ℂ) * s m k‖ ^ 2 +
              ‖(Real.sqrt (M * N) : ℂ) * v m k‖ ^ 2) -
              2 * (star (a k) *
                ((Real.sqrt (M * N) : ℂ) * s m k / zetaPow N ((m : ℝ) * f_delta * (k : ℝ)) +
                  (Real.sqrt (M * N) : ℂ) * v m k *
                    zetaPow N ((m : ℝ) * f_delta * (k : ℝ)))).re := by
      intro m
      rw [norm_sub_sq_complex, norm_sub_sq_complex]
      have hnormX : ‖oaVecX M a f_delta m k‖ = 1 := by
        rw [oaVecX_apply, norm_mul, hnorm_a, norm_zetaPow, mul_one]
      have hnormY : ‖oaVecY M a f_delta m k‖ = 1 := by
        rw [oaVecY_apply, norm_div, hnorm_a, norm_zetaPow, div_one]
      rw [hnormX, hnormY]
      set ζ := zetaPow N ((m : ℝ) * f_delta * (k : ℝ))
      have hstar_zeta : star ζ = ζ⁻¹ := by rw [star_zetaPow, zetaPow_neg]
      have hstar_inv_zeta : star (ζ⁻¹) = ζ := by rw [star_inv₀, hstar_zeta, inv_inv]
      have htermX : star (oaVecX M a f_delta m k) * ((Real.sqrt (M * N) : ℂ) * s m k) =
          star (a k) * ((Real.sqrt (M * N) : ℂ) * s m k / ζ) := by
        rw [oaVecX_apply, star_mul, hstar_zeta, div_eq_mul_inv]; ring
      have htermY : star (oaVecY M a f_delta m k) * ((Real.sqrt (M * N) : ℂ) * v m k) =
          star (a k) * ((Real.sqrt (M * N) : ℂ) * v m k * ζ) := by
        rw [oaVecY_apply, div_eq_mul_inv, star_mul, hstar_inv_zeta]; ring
      rw [htermX, htermY, mul_add, Complex.add_re]; linarith
    simp_rw [hm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    have hsum_arg :
        (∑ m : Fin M,
          ((Real.sqrt (M * N) : ℂ) * s m k / zetaPow N ((m : ℝ) * f_delta * (k : ℝ)) +
            (Real.sqrt (M * N) : ℂ) * v m k * zetaPow N ((m : ℝ) * f_delta * (k : ℝ)))) =
          ((M : ℝ) : ℂ) * oaPhaseArg f_delta s v k := by
      rw [Finset.sum_add_distrib, oaPhaseArg_def, mul_add]; push_cast
      rw [← mul_assoc, mul_one_div_cancel hM, one_mul, ← mul_assoc, mul_one_div_cancel hM, one_mul]
    have hre_pull :
        (∑ m : Fin M,
          (star (a k) *
            ((Real.sqrt (M * N) : ℂ) * s m k / zetaPow N ((m : ℝ) * f_delta * (k : ℝ)) +
              (Real.sqrt (M * N) : ℂ) * v m k *
                zetaPow N ((m : ℝ) * f_delta * (k : ℝ)))).re) =
          (M : ℝ) * (star (a k) * oaPhaseArg f_delta s v k).re := by
      rw [← Complex.re_sum, ← Finset.mul_sum, hsum_arg,
        show star (a k) * (((M : ℝ) : ℂ) * oaPhaseArg f_delta s v k) =
          ((M : ℝ) : ℂ) * (star (a k) * oaPhaseArg f_delta s v k) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_pull]; ring
  simp_rw [hk_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Closed-form optimality of the unimodular sequence update (Theorem 3): for any $M > 0$ and any
target block vectors $\mathbf{s}, \mathbf{v}$, the closed-form sequence
$\mathbf{a} = \mathrm{oaItroxSeqUpdate}(f_\delta, \mathbf{s}, \mathbf{v})$ minimizes
`oaSeqObjective a' f_delta s v` over all unimodular sequences $\mathbf{a}' \in \mathbb{C}^N$. -/
theorem theorem_ITROX_3 {M N : ℕ} [NeZero M] (f_delta : ℝ) (s v : Fin M → Fin N → ℂ)
    {a' : Fin N → ℂ} (ha' : IsUnimodular a') :
    oaSeqObjective (oaItroxSeqUpdate f_delta s v) f_delta s v ≤
      oaSeqObjective a' f_delta s v := by
  rw [oaSeqObjective_eq_of_isUnimodular (isUnimodular_oaItroxSeqUpdate f_delta s v),
    oaSeqObjective_eq_of_isUnimodular ha']
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsum_le :
      (∑ k : Fin N, (star (a' k) * oaPhaseArg f_delta s v k).re) ≤
        ∑ k : Fin N,
          (star (oaItroxSeqUpdate f_delta s v k) * oaPhaseArg f_delta s v k).re := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [oaItroxSeqUpdate_apply, re_star_unitPhase_mul_self]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star, (isUnimodular_iff a').mp ha' k, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]

/-- For any unit complex number $u$ ($|u| = 1$) and nonzero $z \in \mathbb{C}$, equality
$\mathrm{Re}(u^* z) = \|z\|$ holds if and only if $u = \mathrm{unitPhase}(z)$. -/
private theorem re_star_mul_eq_norm_iff {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ≠ 0) :
    (star u * z).re = ‖z‖ ↔ u = unitPhase z := by
  have hpolar : (‖z‖ : ℂ) * unitPhase z = z := by
    rw [unitPhase_def, mul_comm Complex.I (Complex.arg z : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : (star u * z).re = ‖z‖ * (star u * unitPhase z).re := by
    calc (star u * z).re
        = (star u * ((‖z‖ : ℂ) * unitPhase z)).re := by rw [hpolar]
      _ = (((‖z‖ : ℝ) : ℂ) * (star u * unitPhase z)).re := by ring_nf
      _ = ‖z‖ * (star u * unitPhase z).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdist : ‖u - unitPhase z‖ ^ 2 = 2 - 2 * (star u * unitPhase z).re := by
    rw [norm_sub_sq_complex, hu, norm_unitPhase]; ring
  constructor
  · intro heq
    rw [hre] at heq
    have h1 : (star u * unitPhase z).re = 1 := by nlinarith
    have h0 : ‖u - unitPhase z‖ ^ 2 = 0 := by linarith
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  · rintro rfl
    exact re_star_unitPhase_mul_self z

/-- Uniqueness of the closed-form minimizer in Theorem 3 when every phase argument is nonzero:
if `oaPhaseArg f_delta s v k ≠ 0` for all $k$, then `oaItroxSeqUpdate f_delta s v` is the unique
unimodular minimizer of `oaSeqObjective`. -/
theorem theorem_ITROX_3_eq_iff {M N : ℕ} [NeZero M] (f_delta : ℝ) (s v : Fin M → Fin N → ℂ)
    (hne : ∀ k : Fin N, oaPhaseArg f_delta s v k ≠ 0)
    {a' : Fin N → ℂ} (ha' : IsUnimodular a') :
    oaSeqObjective a' f_delta s v = oaSeqObjective (oaItroxSeqUpdate f_delta s v) f_delta s v ↔
      a' = oaItroxSeqUpdate f_delta s v := by
  constructor
  · intro heq
    rw [oaSeqObjective_eq_of_isUnimodular ha',
      oaSeqObjective_eq_of_isUnimodular (isUnimodular_oaItroxSeqUpdate f_delta s v)] at heq
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero M)
    have hsum_eq :
        (∑ k : Fin N, (star (a' k) * oaPhaseArg f_delta s v k).re) =
          ∑ k : Fin N, ‖oaPhaseArg f_delta s v k‖ := by
      have hupd :
          (∑ k : Fin N,
              (star (oaItroxSeqUpdate f_delta s v k) * oaPhaseArg f_delta s v k).re) =
            ∑ k : Fin N, ‖oaPhaseArg f_delta s v k‖ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [oaItroxSeqUpdate_apply, re_star_unitPhase_mul_self]
      rw [hupd] at heq
      nlinarith
    have hterm_le :
        ∀ k : Fin N,
          (star (a' k) * oaPhaseArg f_delta s v k).re ≤ ‖oaPhaseArg f_delta s v k‖ := by
      intro k
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star, (isUnimodular_iff a').mp ha' k, one_mul]
    have hdiff0 :
        ∑ k : Fin N,
          (‖oaPhaseArg f_delta s v k‖ - (star (a' k) * oaPhaseArg f_delta s v k).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hterm_le k)).mp hdiff0
    ext k
    have hk := sub_eq_zero.mp (hall k (Finset.mem_univ k))
    rw [oaItroxSeqUpdate_apply]
    exact (re_star_mul_eq_norm_iff ((isUnimodular_iff a').mp ha' k) (hne k)).mp hk.symm
  · rintro rfl; rfl

/-- The matrix-level sequence extraction objective from Problem:
$$\|\mathbf{X}_{\mathbf{a}} - MN\,\mathbf{s}\mathbf{v}^\mathrm{H}\|_F^2,$$
where $\mathbf{X}_{\mathbf{a}} = \mathbf{x}_{\mathbf{a}}\mathbf{y}_{\mathbf{a}}^\mathrm{H}$ is
`oaBlockMatrix M a f_delta`. -/
noncomputable def oaMatrixSeqObjective {M N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ)
    (s v : Fin M → Fin N → ℂ) : ℝ :=
  blockFrobNormSq (fun m n ↦
    oaBlockMatrix M a f_delta m n - ((M * N : ℂ) • vecOuter (s m) (v n)))

/-- Definitional unfolding of `oaMatrixSeqObjective`. -/
theorem oaMatrixSeqObjective_def {M N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ)
    (s v : Fin M → Fin N → ℂ) :
    oaMatrixSeqObjective a f_delta s v =
      blockFrobNormSq (fun m n ↦
        oaBlockMatrix M a f_delta m n - ((M * N : ℂ) • vecOuter (s m) (v n))) := by rfl

/-- Flattened $(MN) \times (MN)$ Frobenius norm expression for `oaMatrixSeqObjective`:
`oaMatrixSeqObjective a f_delta s v` equals
$\|\mathrm{flatten}(\mathbf{X}_{\mathbf{a}}) - MN\,\mathrm{flatten}(\mathbf{s})
\mathrm{flatten}(\mathbf{v})^\mathrm{H}\|_F^2$. -/
theorem oaMatrixSeqObjective_eq_flatten {M N : ℕ} (a : Fin N → ℂ) (f_delta : ℝ)
    (s v : Fin M → Fin N → ℂ) :
    oaMatrixSeqObjective a f_delta s v =
      ∑ i : Fin (M * N), ∑ j : Fin (M * N),
        ‖flattenBlockMatrix (oaBlockMatrix M a f_delta) i j -
          ((M * N : ℂ) • vecOuter (flattenBlockVec s) (flattenBlockVec v)) i j‖ ^ 2 := by
  rw [oaMatrixSeqObjective_def, blockFrobNormSq_sub_eq_sum_flattenBlockMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hflat :
      flattenBlockMatrix (fun m n ↦ ((M * N : ℂ) • vecOuter (s m) (v n))) i j =
        ((M * N : ℂ) • vecOuter (flattenBlockVec s) (flattenBlockVec v)) i j := by
    rw [flattenBlockMatrix_apply, Matrix.smul_apply, Matrix.smul_apply, vecOuter_apply,
      vecOuter_apply, flattenBlockVec_apply, flattenBlockVec_apply]
  rw [hflat]

/-- Counterexample showing that the matrix-level Problem and the
decoupled vector Problem are not equivalent: for $M = 1$, $N = 2$,
$f_\delta = 0$, and unit vectors $\mathbf{s} = [4i/5, 3/5]^\mathrm{T}$,
$\mathbf{v} = [3/5, -4i/5]^\mathrm{T}$, the closed-form sequence
$\mathbf{a}_{\mathrm{opt}} = \mathrm{oaItroxSeqUpdate}(0, \mathbf{s}, \mathbf{v}) =
[(3+4i)/5, (3-4i)/5]^\mathrm{T}$ is the unique unimodular minimizer of Problem,
yet the unimodular sequence $\mathbf{a}_{\mathrm{alt}} = [1, -1]^\mathrm{T}$ achieves a strictly
smaller matrix Frobenius error in Problem:
$172/25 < 4804/625$. -/
theorem erratum_eq_almost_opt3_not_equivalent :
    let s : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![(4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)]
    let v : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![(3 / 5 : ℂ), -(4 / 5 : ℂ) * Complex.I]
    let aOpt : Fin 2 → ℂ := oaItroxSeqUpdate 0 s v
    let aAlt : Fin 2 → ℂ := ![1, -1]
    IsUnitVec (flattenBlockVec s) ∧ IsUnitVec (flattenBlockVec v) ∧
      IsUnimodular aOpt ∧ IsUnimodular aAlt ∧
      (∀ a' : Fin 2 → ℂ, IsUnimodular a' →
        oaSeqObjective aOpt 0 s v ≤ oaSeqObjective a' 0 s v ∧
        (oaSeqObjective a' 0 s v = oaSeqObjective aOpt 0 s v ↔ a' = aOpt)) ∧
      oaSeqObjective aOpt 0 s v < oaSeqObjective aAlt 0 s v ∧
      oaMatrixSeqObjective aAlt 0 s v < oaMatrixSeqObjective aOpt 0 s v := by
  dsimp only
  set s : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![(4 / 5 : ℂ) * Complex.I, (3 / 5 : ℂ)]
  set v : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![(3 / 5 : ℂ), -(4 / 5 : ℂ) * Complex.I]
  set aOpt : Fin 2 → ℂ := oaItroxSeqUpdate 0 s v
  set aAlt : Fin 2 → ℂ := ![1, -1]
  have hsUnit : IsUnitVec (flattenBlockVec s) := by
    rw [isUnitVec_iff]
    change ∑ i : Fin 2, ‖flattenBlockVec s i‖ ^ 2 = 1
    rw [Fin.sum_univ_two]
    have h0 : flattenBlockVec s 0 = (4 / 5 : ℂ) * Complex.I :=
      flattenBlockVec_finProdFinEquiv s 0 0
    have h1 : flattenBlockVec s 1 = (3 / 5 : ℂ) :=
      flattenBlockVec_finProdFinEquiv s 0 1
    rw [h0, h1]
    simp only [norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_ofNat]
    norm_num
  have hvUnit : IsUnitVec (flattenBlockVec v) := by
    rw [isUnitVec_iff]
    change ∑ i : Fin 2, ‖flattenBlockVec v i‖ ^ 2 = 1
    rw [Fin.sum_univ_two]
    have h0 : flattenBlockVec v 0 = (3 / 5 : ℂ) :=
      flattenBlockVec_finProdFinEquiv v 0 0
    have h1 : flattenBlockVec v 1 = -(4 / 5 : ℂ) * Complex.I :=
      flattenBlockVec_finProdFinEquiv v 0 1
    rw [h0, h1]
    simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, norm_div, Complex.norm_ofNat]
    norm_num
  have haOpt : IsUnimodular aOpt := isUnimodular_oaItroxSeqUpdate 0 s v
  have haAlt : IsUnimodular aAlt := by
    rw [isUnimodular_iff]; intro k; fin_cases k <;> simp [aAlt]
  set z0 : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  set z1 : ℂ := (3 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I
  have hz0_norm : ‖z0‖ = 1 := by
    have hsq : ‖z0‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [z0]; norm_num
    nlinarith [norm_nonneg z0]
  have hz1_norm : ‖z1‖ = 1 := by
    have hsq : ‖z1‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [z1]; norm_num
    nlinarith [norm_nonneg z1]
  have harg0 : oaPhaseArg 0 s v 0 = (Real.sqrt 2 : ℂ) * z0 := by
    rw [oaPhaseArg_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zetaPow_zero, div_one, mul_one,
      Nat.cast_one, one_mul, s, v, z0, Matrix.cons_val_zero]
    ring
  have harg1 : oaPhaseArg 0 s v 1 = (Real.sqrt 2 : ℂ) * z1 := by
    rw [oaPhaseArg_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, mul_zero, zetaPow_zero,
      div_one, mul_one, Nat.cast_one, one_mul, s, v, z1, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have harg_ne : ∀ k : Fin 2, oaPhaseArg 0 s v k ≠ 0 := by
    intro k
    fin_cases k
    · change oaPhaseArg 0 s v 0 ≠ 0
      rw [harg0]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne')
        (norm_ne_zero_iff.mp (by rw [hz0_norm]; norm_num))
    · change oaPhaseArg 0 s v 1 ≠ 0
      rw [harg1]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne')
        (norm_ne_zero_iff.mp (by rw [hz1_norm]; norm_num))
  have hunit_scale : ∀ z : ℂ, ‖z‖ = 1 → unitPhase ((Real.sqrt 2 : ℂ) * z) = z := by
    intro z hz
    have hpolar : (‖(Real.sqrt 2 : ℂ) * z‖ : ℂ) * unitPhase ((Real.sqrt 2 : ℂ) * z) =
        (Real.sqrt 2 : ℂ) * z := by
      rw [unitPhase_def, mul_comm Complex.I (Complex.arg _ : ℂ)]
      exact Complex.norm_mul_exp_arg_mul_I _
    have hnorm : ‖(Real.sqrt 2 : ℂ) * z‖ = Real.sqrt 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le, hz, mul_one]
    rw [hnorm] at hpolar
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne') hpolar
  have haOpt0 : aOpt 0 = z0 := by
    rw [show aOpt 0 = unitPhase (oaPhaseArg 0 s v 0) from rfl, harg0]
    exact hunit_scale z0 hz0_norm
  have haOpt1 : aOpt 1 = z1 := by
    rw [show aOpt 1 = unitPhase (oaPhaseArg 0 s v 1) from rfl, harg1]
    exact hunit_scale z1 hz1_norm
  have hunique :
      ∀ a' : Fin 2 → ℂ, IsUnimodular a' →
        oaSeqObjective aOpt 0 s v ≤ oaSeqObjective a' 0 s v ∧
        (oaSeqObjective a' 0 s v = oaSeqObjective aOpt 0 s v ↔ a' = aOpt) :=
    fun a' ha' ↦ ⟨theorem_ITROX_3 0 s v ha', theorem_ITROX_3_eq_iff 0 s v harg_ne ha'⟩
  have haAlt_ne : aAlt ≠ aOpt := by
    intro heq
    have h0 := congrFun heq 0
    rw [haOpt0] at h0
    have him := congrArg Complex.im h0
    simp [aAlt, z0] at him
    norm_num at him
  have hopt_lt_alt : oaSeqObjective aOpt 0 s v < oaSeqObjective aAlt 0 s v := by
    have hle := (hunique aAlt haAlt).1
    have hne : oaSeqObjective aAlt 0 s v ≠ oaSeqObjective aOpt 0 s v :=
      fun heq ↦ haAlt_ne ((hunique aAlt haAlt).2.mp heq)
    exact lt_of_le_of_ne hle hne.symm
  have hmat_eval :
      ∀ a : Fin 2 → ℂ,
        oaMatrixSeqObjective a 0 s v =
          ‖a 0 * star (a 0) - 2 * ((4 / 5 : ℂ) * Complex.I * star (3 / 5 : ℂ))‖ ^ 2 +
          ‖a 0 * star (a 1) - 2 * ((4 / 5 : ℂ) * Complex.I * star (-(4 / 5 : ℂ) * Complex.I))‖ ^ 2 +
          ‖a 1 * star (a 0) - 2 * ((3 / 5 : ℂ) * star (3 / 5 : ℂ))‖ ^ 2 +
          ‖a 1 * star (a 1) - 2 * ((3 / 5 : ℂ) * star (-(4 / 5 : ℂ) * Complex.I))‖ ^ 2 := by
    intro a
    rw [oaMatrixSeqObjective_def, blockFrobNormSq_def, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      oaBlockMatrix_apply, oaSubmatrix_apply, hadamardVec_apply, elemDivVec_apply,
      dopplerVec_apply, vecOuter_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul,
      zetaPow_zero, mul_one, div_one, Nat.cast_one, Nat.cast_ofNat, one_mul, s, v,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hmat_alt : oaMatrixSeqObjective aAlt 0 s v = 172 / 25 := by
    rw [hmat_eval aAlt]
    simp only [aAlt, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
    norm_num
  have hmat_opt : oaMatrixSeqObjective aOpt 0 s v = 4804 / 625 := by
    rw [hmat_eval aOpt, haOpt0, haOpt1]
    simp only [z0, z1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    norm_num
  refine ⟨hsUnit, hvUnit, haOpt, haAlt, hunique, hopt_lt_alt, ?_⟩
  rw [hmat_alt, hmat_opt]
  norm_num

/-- Out-of-bounds counterexample for the paper's $k + m M$ stride in Theorem 3 when $M > N$:
at $M = 3$, $N = 2$, $m = 2$, $k = 1$, $k + m M = 7 \ge 6 = MN$. -/
theorem erratum_theorem3_stride_oob :
    let M : ℕ := 3
    let N : ℕ := 2
    let m : Fin M := 2
    let k : Fin N := 1
    (k : ℕ) + (m : ℕ) * M = 7 ∧ M * N = 6 ∧ M * N ≤ (k : ℕ) + (m : ℕ) * M := by
  decide

/-- Counterexample showing that Theorem 3's literal $k + m M$ stride fails to minimize
`oaSeqObjective` when $M \neq N$: at $M = 2$, $N = 3$, $f_\delta = 0$, and the unit vectors
$\mathbf{s} = \mathbf{v} = [1/\sqrt{10}, 0, 0, -3/\sqrt{10}, 0, 0]^\mathrm{T}$, the $k + m M$
stride produces $a_{\mathrm{lit}}[0] = 1$ rather than $-1$, yielding strictly larger
`oaSeqObjective` than `oaItroxSeqUpdate`. -/
theorem erratum_theorem3_stride_counterexample :
    let sFlat : Fin (2 * 3) → ℂ :=
      ![((1 / Real.sqrt 10 : ℝ) : ℂ), 0, 0, ((-3 / Real.sqrt 10 : ℝ) : ℂ), 0, 0]
    let vFlat : Fin (2 * 3) → ℂ := sFlat
    let s : Fin 2 → Fin 3 → ℂ := unflattenBlockVec sFlat
    let v : Fin 2 → Fin 3 → ℂ := unflattenBlockVec vFlat
    let aLit : Fin 3 → ℂ := fun k ↦
      unitPhase
        ((1 / (2 : ℂ)) * (∑ m : Fin 2,
          (Real.sqrt (2 * 3) : ℂ) * sFlat ⟨(k : ℕ) + (m : ℕ) * 2, by omega⟩ /
            zetaPow 3 ((m : ℝ) * 0 * (k : ℝ))) +
        (1 / (2 : ℂ)) * (∑ m : Fin 2,
          (Real.sqrt (2 * 3) : ℂ) * vFlat ⟨(k : ℕ) + (m : ℕ) * 2, by omega⟩ *
            zetaPow 3 ((m : ℝ) * 0 * (k : ℝ))))
    IsUnitVec sFlat ∧ IsUnitVec vFlat ∧ IsUnimodular aLit ∧
      oaSeqObjective (oaItroxSeqUpdate 0 s v) 0 s v < oaSeqObjective aLit 0 s v := by
  dsimp only
  set sFlat : Fin (2 * 3) → ℂ :=
    ![((1 / Real.sqrt 10 : ℝ) : ℂ), 0, 0, ((-3 / Real.sqrt 10 : ℝ) : ℂ), 0, 0]
  set s : Fin 2 → Fin 3 → ℂ := unflattenBlockVec sFlat
  set aLit : Fin 3 → ℂ := fun k ↦
    unitPhase
      ((1 / (2 : ℂ)) * (∑ m : Fin 2,
        (Real.sqrt (2 * 3) : ℂ) * sFlat ⟨(k : ℕ) + (m : ℕ) * 2, by omega⟩ /
          zetaPow 3 ((m : ℝ) * 0 * (k : ℝ))) +
      (1 / (2 : ℂ)) * (∑ m : Fin 2,
        (Real.sqrt (2 * 3) : ℂ) * sFlat ⟨(k : ℕ) + (m : ℕ) * 2, by omega⟩ *
          zetaPow 3 ((m : ℝ) * 0 * (k : ℝ))))
  have hsUnit : IsUnitVec sFlat := by
    rw [isUnitVec_iff]
    change ∑ i : Fin 6, ‖sFlat i‖ ^ 2 = 1
    rw [Fin.sum_univ_six]
    have h10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    simp [sFlat, div_pow, h10]; norm_num
  have haLit : IsUnimodular aLit := by rw [isUnimodular_iff]; intro k; exact norm_unitPhase _
  have hs_val : ∀ (m : Fin 2) (k : Fin 3),
      s m k = sFlat ⟨(k : ℕ) + 3 * (m : ℕ), by omega⟩ :=
    fun m k ↦ unflattenBlockVec_apply_val sFlat m k (by omega)
  set r : ℝ := 2 * Real.sqrt (2 * 3) / Real.sqrt 10
  have hr_pos : 0 < r := by positivity
  have harg0 : oaPhaseArg 0 s s 0 = ((-r : ℝ) : ℂ) := by
    rw [oaPhaseArg_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [mul_zero, zero_mul, zetaPow_zero, div_one, mul_one, hs_val]
    have h0 : sFlat ⟨0 + 3 * 0, by omega⟩ = ((1 / Real.sqrt 10 : ℝ) : ℂ) := rfl
    have h3 : sFlat ⟨0 + 3 * 1, by omega⟩ = ((-3 / Real.sqrt 10 : ℝ) : ℂ) := rfl
    simp only [Fin.val_zero, Fin.val_one] at h0 h3 ⊢
    rw [h0, h3]; push_cast [r]; ring
  have harg1 : oaPhaseArg 0 s s 1 = 0 := by
    rw [oaPhaseArg_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hs_val, sFlat]
  have harg2 : oaPhaseArg 0 s s 2 = 0 := by
    rw [oaPhaseArg_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hs_val, sFlat]
  have hupd0 : oaItroxSeqUpdate 0 s s 0 = -1 := by
    rw [oaItroxSeqUpdate_apply, harg0, unitPhase_def,
      Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr_pos), mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
  have hlit0 : aLit 0 = 1 := by
    have hlit_arg0 :
        ((1 / (2 : ℂ)) * (∑ m : Fin 2,
          (Real.sqrt (2 * 3) : ℂ) * sFlat ⟨(0 : ℕ) + (m : ℕ) * 2, by omega⟩ /
            zetaPow 3 ((m : ℝ) * 0 * (0 : ℝ))) +
        (1 / (2 : ℂ)) * (∑ m : Fin 2,
          (Real.sqrt (2 * 3) : ℂ) * sFlat ⟨(0 : ℕ) + (m : ℕ) * 2, by omega⟩ *
            zetaPow 3 ((m : ℝ) * 0 * (0 : ℝ)))) =
          ((Real.sqrt (2 * 3) / Real.sqrt 10 : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.one_mul, mul_zero,
        zero_mul, zetaPow_zero, div_one, mul_one]
      have hs0 : sFlat ⟨0, by omega⟩ = ((1 / Real.sqrt 10 : ℝ) : ℂ) := rfl
      have hs2 : sFlat ⟨2, by omega⟩ = 0 := rfl
      rw [hs0, hs2]; push_cast; ring
    dsimp [aLit]
    simp only [Nat.cast_zero]
    rw [hlit_arg0, unitPhase_def,
      Complex.arg_ofReal_of_nonneg (by positivity : 0 ≤ Real.sqrt (2 * 3) / Real.sqrt 10)]
    simp
  refine ⟨hsUnit, hsUnit, haLit, ?_⟩
  rw [oaSeqObjective_eq_of_isUnimodular (isUnimodular_oaItroxSeqUpdate 0 s s),
    oaSeqObjective_eq_of_isUnimodular haLit]
  have hsum_upd :
      (∑ k : Fin 3, (star (oaItroxSeqUpdate 0 s s k) * oaPhaseArg 0 s s k).re) = r := by
    rw [Fin.sum_univ_three, hupd0, harg0, harg1, harg2]; simp [r]
  have hsum_lit :
      (∑ k : Fin 3, (star (aLit k) * oaPhaseArg 0 s s k).re) = -r := by
    rw [Fin.sum_univ_three, hlit0, harg0, harg1, harg2]; simp [r]
  rw [hsum_upd, hsum_lit]
  norm_num; linarith

/-- One complete callback-free iteration of the OA-ITROX algorithm (Algorithm 1, Steps 1--3):
project $\mathbf{X}_{\mathbf{a}^{t-1}}$ onto $\Gamma_Z$, compute the canonical SVD of the
flattened matrix `flattenBlockMatrix Y`, extract the dominant left and right singular vectors at
index $0$, and return the closed-form unimodular sequence update `oaItroxSeqUpdate`. -/
noncomputable def oaItroxStep {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (a_prev : Fin N → ℂ) : Fin N → ℂ :=
  let Y := projGammaZ Z (oaBlockMatrix M a_prev f_delta)
  let svd := canonicalSVD (flattenBlockMatrix Y)
  let s := unflattenBlockVec (svd.S 0)
  let v := unflattenBlockVec (svd.V 0)
  oaItroxSeqUpdate f_delta s v

/-- Definitional unfolding of `oaItroxStep`. -/
theorem oaItroxStep_def {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (a_prev : Fin N → ℂ) :
    oaItroxStep (M := M) Z f_delta a_prev =
      let Y := projGammaZ Z (oaBlockMatrix M a_prev f_delta)
      let svd := canonicalSVD (flattenBlockMatrix Y)
      oaItroxSeqUpdate f_delta (unflattenBlockVec (svd.S 0)) (unflattenBlockVec (svd.V 0)) := by
  rfl

/-- Every single-step OA-ITROX output sequence `oaItroxStep Z f_delta a_prev` is unimodular. -/
theorem isUnimodular_oaItroxStep {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (a_prev : Fin N → ℂ) :
    IsUnimodular (oaItroxStep (M := M) Z f_delta a_prev) := by
  rw [oaItroxStep_def]; exact isUnimodular_oaItroxSeqUpdate f_delta _ _

/-- Multi-step OA-ITROX iteration operator producing the $t$-th iterate $\mathbf{a}^t$ from an
initial sequence $\mathbf{a}^0$. -/
noncomputable def oaItroxIter {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ) :
    ℕ → (Fin N → ℂ) → (Fin N → ℂ)
  | 0, a₀ => a₀
  | t + 1, a₀ =>
      oaItroxStep (M := M) (N := N) Z f_delta (oaItroxIter (M := M) (N := N) Z f_delta t a₀)

/-- At $t = 0$, `oaItroxIter` returns the initial sequence $\mathbf{a}^0$. -/
@[simp, grind =]
theorem oaItroxIter_zero {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (a₀ : Fin N → ℂ) :
    oaItroxIter (M := M) Z f_delta 0 a₀ = a₀ := by rfl

/-- At step $t + 1$, `oaItroxIter` applies `oaItroxStep` to the $t$-th iterate. -/
@[simp, grind =]
theorem oaItroxIter_succ {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (t : ℕ) (a₀ : Fin N → ℂ) :
    oaItroxIter (M := M) Z f_delta (t + 1) a₀ =
      oaItroxStep (M := M) Z f_delta (oaItroxIter (M := M) Z f_delta t a₀) := by rfl

/-- For every positive iteration count $t \ge 1$ and any initial sequence $\mathbf{a}^0$, the
$t$-th OA-ITROX iterate $\mathbf{a}^t$ is unimodular. -/
theorem isUnimodular_oaItroxIter_of_pos {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    {t : ℕ} (ht : 1 ≤ t) (a₀ : Fin N → ℂ) :
    IsUnimodular (oaItroxIter (M := M) Z f_delta t a₀) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
  rw [oaItroxIter_succ]; exact isUnimodular_oaItroxStep (M := M) Z f_delta _

/-- If the initial sequence $\mathbf{a}^0$ is unimodular, then every OA-ITROX iterate
$\mathbf{a}^t$ ($t \in \mathbb{N}$) is unimodular. -/
theorem isUnimodular_oaItroxIter {M N : ℕ} [NeZero M] [NeZero N] (Z : ℕ) (f_delta : ℝ)
    (t : ℕ) {a₀ : Fin N → ℂ} (ha₀ : IsUnimodular a₀) :
    IsUnimodular (oaItroxIter (M := M) Z f_delta t a₀) := by
  cases t with
  | zero => rw [oaItroxIter_zero]; exact ha₀
  | succ k => rw [oaItroxIter_succ]; exact isUnimodular_oaItroxStep (M := M) Z f_delta _

/-- Concrete non-degenerate joint witness for the OA-ITROX pipeline ($M = 2$, $N = 2$, $Z = 1$,
$f_\delta = 1/4$, $\mathbf{a} = [1, i]^\mathrm{T}$): `oaBlockMatrix` lies in $\Lambda$, its
projection `projGammaZ` lies in $\Gamma_Z$ and uniquely minimizes Frobenius distance (Theorem 1),
the dominant singular vectors of `canonicalSVD` give a lower bound over $\Lambda$ (Theorem 2), and
`oaItroxStep` produces a unimodular updated sequence. -/
theorem oaItrox_nondegenerate_witness :
    let a : Fin 2 → ℂ := ![1, Complex.I]
    let X := oaBlockMatrix 2 a (1 / 4 : ℝ)
    let Y := projGammaZ 1 X
    IsUnimodular a ∧ InLambda X ∧ InGammaZ 1 (1 / 4 : ℝ) Y ∧
      IsUnimodular (oaItroxStep (M := 2) 1 (1 / 4 : ℝ) a) := by
  dsimp only
  set a : Fin 2 → ℂ := ![1, Complex.I]
  have ha : IsUnimodular a := by
    rw [isUnimodular_iff]
    intro k
    fin_cases k <;> simp [a]
  exact ⟨ha, ha.oaBlockMatrix_inLambda 2 (1 / 4),
    projGammaZ_oaBlockMatrix_mem_gammaZ (by decide) ha (1 / 4),
    isUnimodular_oaItroxStep (M := 2) 1 (1 / 4) a⟩

end Papers.arxiv_2409_17707
