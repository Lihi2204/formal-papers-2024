module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Waqas Bin Hamed, Hans De
   Sterck, "Sum-of-norms regularized Nonnegative Matrix Factorization", arXiv:2407.00706 (v2),
   https://arxiv.org/abs/2407.00706v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for Sum-of-Norms Regularized Nonnegative Matrix Factorization

Foundational definitions and basic APIs for exact nonnegative matrix factorization (`NMF`),
nonnegative rank $\mathrm{rank}_+(\mathbf{M})$, matrix $\ell_{p,q}$ and Frobenius norms,
sum-of-norms ($\mathrm{SON}_{2,1}$, $\mathrm{SON}_{2,0}$, $\mathrm{SON}_{2,2}$) regularizers,
the unit sub-simplex $\Delta^r$, Euclidean simplex projection, and the $\mathrm{SON}$-NMF
objective functional.

## Main declarations

- `IsExactNMF`, `HasNonnegRankLe`, `nonnegRank`: exact nonnegative matrix factorization
  $\mathbf{M} = \mathbf{W}\mathbf{H}$ ($\mathbf{W} \ge 0, \mathbf{H} \ge 0$) and nonnegative rank.
- `colVec`, `rowVec`, `outerProd`, `mul_eq_sum_colVec_mul_rowVec`: Euclidean column/row
  extraction and the rank-one outer-product decomposition
  $\mathbf{W}\mathbf{H} = \sum_{\ell} \mathbf{w}_\ell \mathbf{h}^\ell$.
- `frobeniusNormSq`, `frobeniusNorm`, `matrixLpqNorm`, `matrixL21Norm`, `matrixL20Norm`:
  Frobenius and column-wise $\ell_{p,q}$ matrix norms.
- `son21`, `son21Graph`, `son20`, `son20Unordered`, `son22Sq`: sum-of-norms regularizers and
  graph-theoretic edge-sum identities over $K_r$.
- `subSimplex`, `HasSimplexCols`, `projSubSimplex`: unit sub-simplex
  $\Delta^r = \{\mathbf{x} \in \mathbb{R}^r_+ : \sum_i x_i \le 1\}$, compactness/convexity, and
  Hilbert projection.
- `sonNmfObj`, `sonNmfObjEReal`: real and extended-real $\mathrm{SON}$-NMF objective functions.

## Source correspondence

- `main.tex` (`arXiv:2407.00706v2`):
  - Section 1, Eq. (NMF($\mathbf{M}, r$)): `IsExactNMF`, `nonnegRank`,
    `mul_eq_sum_colVec_mul_rowVec`.
  - Section 1: matrix $\ell_{p,q}$ norm, $\mathrm{SON}_{2,1}$,
    $\mathrm{SON}_{2,0}$, $\mathrm{SON}_{2,2}$, Eq. (SON-NMF) (`sonNmfObj`,
    `sonNmfObjEReal`), and equality-simplex scaling uniqueness (`eq_one_of_eqSimplex_diag_mul`).
  - Section 2.1: complete-graph formulation `son21Graph` and
    `son21_eq_two_mul_son21Graph`.
  - Section 3: sub-simplex $\Delta^r$ (`subSimplex`) and `projSubSimplex`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2407_00706

/-! ### Exact NMF and Nonnegative Rank -/

/-- Exact nonnegative matrix factorization $\mathbf{M} = \mathbf{W}\mathbf{H}$ of inner dimension
$r$ with entrywise nonnegative factors $\mathbf{W} \ge 0$ and $\mathbf{H} \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def IsExactNMF {m n : Type*}
    (M : Matrix m n ℝ) (r : ℕ) (W : Matrix m (Fin r) ℝ) (H : Matrix (Fin r) n ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ H i j) ∧ M = W * H

theorem isExactNMF_def {m n : Type*}
    (M : Matrix m n ℝ) (r : ℕ) (W : Matrix m (Fin r) ℝ) (H : Matrix (Fin r) n ℝ) :
    IsExactNMF M r W H = ((∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ H i j) ∧ M = W * H) := by
  unfold IsExactNMF; rfl

@[grind =]
theorem isExactNMF_iff {m n : Type*}
    {M : Matrix m n ℝ} {r : ℕ} {W : Matrix m (Fin r) ℝ} {H : Matrix (Fin r) n ℝ} :
    IsExactNMF M r W H ↔ (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ H i j) ∧ M = W * H := by
  unfold IsExactNMF; exact Iff.rfl

/-- Predicate asserting that $\mathbf{M}$ admits an exact nonnegative factorization of inner
dimension at most $r$. -/
@[expose, nolint defsWithUnderscore]
def HasNonnegRankLe {m n : Type*} (M : Matrix m n ℝ) (r : ℕ) : Prop :=
  ∃ (W : Matrix m (Fin r) ℝ) (H : Matrix (Fin r) n ℝ), IsExactNMF M r W H

theorem hasNonnegRankLe_def {m n : Type*} (M : Matrix m n ℝ) (r : ℕ) :
    HasNonnegRankLe M r = ∃ (W : Matrix m (Fin r) ℝ) (H : Matrix (Fin r) n ℝ),
      IsExactNMF M r W H := by
  unfold HasNonnegRankLe; rfl

@[grind =]
theorem hasNonnegRankLe_iff {m n : Type*}
    {M : Matrix m n ℝ} {r : ℕ} :
    HasNonnegRankLe M r ↔
      ∃ (W : Matrix m (Fin r) ℝ) (H : Matrix (Fin r) n ℝ), IsExactNMF M r W H := by
  unfold HasNonnegRankLe; exact Iff.rfl

/-- Any entrywise nonnegative matrix $\mathbf{M} \in \mathbb{R}^{m \times n}_+$ admits an exact
NMF of size $n$ via $\mathbf{M} = \mathbf{M} \mathbf{I}_n$. -/
theorem hasNonnegRankLe_card_cols {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    HasNonnegRankLe M (Fintype.card n) := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine ⟨Matrix.of fun i k ↦ M i (e.symm k),
    Matrix.of fun k j ↦ if e.symm k = j then 1 else 0, ?_, ?_, ?_⟩
  · intro i k; exact hM i (e.symm k)
  · intro k j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    have hsum : ∑ k : Fin (Fintype.card n), (if e.symm k = j then M i (e.symm k) else 0) =
        ∑ k : Fin (Fintype.card n), (if k = e j then M i j else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = e j
      · subst hk; simp
      · have hne : e.symm k ≠ j := fun h ↦ hk (e.symm_apply_eq.mp h)
        simp [hk, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp

/-- Nonnegative rank $\mathrm{rank}_+(\mathbf{M})$: the minimal inner dimension $r \in \mathbb{N}$
of an exact nonnegative factorization $\mathbf{M} = \mathbf{W}\mathbf{H}$ when $\mathbf{M} \ge 0$,
and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def nonnegRank {m n : Type*} [Fintype n] (M : Matrix m n ℝ) : ℕ := by
  classical
  exact if h : ∀ i j, 0 ≤ M i j then
    Nat.find ⟨Fintype.card n, hasNonnegRankLe_card_cols h⟩
  else 0

theorem nonnegRank_spec {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    HasNonnegRankLe M (nonnegRank M) := by
  classical
  unfold nonnegRank
  rw [dite_eq_left hM]
  exact Nat.find_spec ⟨Fintype.card n, hasNonnegRankLe_card_cols hM⟩

theorem nonnegRank_le_of_isExactNMF {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} {r : ℕ} {W : Matrix m (Fin r) ℝ} {H : Matrix (Fin r) n ℝ}
    (h : IsExactNMF M r W H) :
    nonnegRank M ≤ r := by
  classical
  have hM : ∀ i j, 0 ≤ M i j := by
    intro i j
    rw [h.2.2, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.1 i k) (h.2.1 k j)
  unfold nonnegRank
  rw [dite_eq_left hM]
  exact Nat.find_min' ⟨Fintype.card n, hasNonnegRankLe_card_cols hM⟩ ⟨W, H, h⟩

theorem le_nonnegRank_of_forall_not_hasNonnegRankLe {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hk : ∀ r < k, ¬ HasNonnegRankLe M r) :
    k ≤ nonnegRank M := by
  by_contra hlt
  push Not at hlt
  exact hk (nonnegRank M) hlt (nonnegRank_spec hM)

/-! ### Column and Row Extraction & Rank-One Expansion -/

/-- The $j$-th column of a matrix $\mathbf{W} \in \mathbb{R}^{m \times r}$ as a vector in
`EuclideanSpace ℝ m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def colVec {m r : Type*} (W : Matrix m r ℝ) (j : r) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ W i j)

theorem colVec_def {m r : Type*} (W : Matrix m r ℝ) (j : r) :
    colVec W j = WithLp.toLp 2 (fun i ↦ W i j) := rfl

@[simp, grind =]
theorem colVec_apply {m r : Type*} (W : Matrix m r ℝ) (j : r) (i : m) :
    colVec W j i = W i j := rfl

/-- The $\ell$-th row of a matrix $\mathbf{H} \in \mathbb{R}^{r \times n}$ as a vector in
`EuclideanSpace ℝ n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rowVec {r n : Type*} (H : Matrix r n ℝ) (ℓ : r) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun j ↦ H ℓ j)

theorem rowVec_def {r n : Type*} (H : Matrix r n ℝ) (ℓ : r) :
    rowVec H ℓ = WithLp.toLp 2 (fun j ↦ H ℓ j) := by unfold rowVec; rfl

@[simp, grind =]
theorem rowVec_apply {r n : Type*} (H : Matrix r n ℝ) (ℓ : r) (j : n) :
    rowVec H ℓ j = H ℓ j := by unfold rowVec; rfl

/-- Outer product $\mathbf{w}\mathbf{h}^\top \in \mathbb{R}^{m \times n}$ of two vectors
$\mathbf{w} \in \mathbb{R}^m$ and $\mathbf{h} \in \mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
def outerProd {m n : Type*} (w : EuclideanSpace ℝ m) (h : EuclideanSpace ℝ n) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ w i * h j

theorem outerProd_def {m n : Type*} (w : EuclideanSpace ℝ m) (h : EuclideanSpace ℝ n) :
    outerProd w h = Matrix.of fun i j ↦ w i * h j := by unfold outerProd; rfl

@[simp, grind =]
theorem outerProd_apply {m n : Type*} (w : EuclideanSpace ℝ m) (h : EuclideanSpace ℝ n)
    (i : m) (j : n) :
    outerProd w h i j = w i * h j := by unfold outerProd; rfl

/-- Rank-one decomposition $\mathbf{W}\mathbf{H} = \sum_{\ell} \mathbf{w}_\ell \mathbf{h}^\ell$
(Eq. (NMF($\mathbf{M}, r$))). -/
theorem mul_eq_sum_colVec_mul_rowVec {m r n : Type*} [Fintype r]
    (W : Matrix m r ℝ) (H : Matrix r n ℝ) :
    W * H = ∑ ℓ : r, outerProd (colVec W ℓ) (rowVec H ℓ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply]

/-! ### Matrix Norms and Sum-of-Norms Regularizers -/

/-- Squared Frobenius norm $\|\mathbf{M}\|_F^2 = \sum_{i,j} M_{ij}^2$. -/
@[nolint defsWithUnderscore]
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq M = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by unfold frobeniusNormSq; rfl

theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_sum_colVec_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    frobeniusNormSq M = ∑ j : n, ‖colVec M j‖ ^ 2 := by
  unfold frobeniusNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Frobenius norm $\|\mathbf{M}\|_F = \sqrt{\sum_{i,j} M_{ij}^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq M)

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = Real.sqrt (frobeniusNormSq M) := by unfold frobeniusNorm; rfl

theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

@[simp]
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M ^ 2 = frobeniusNormSq M :=
  Real.sq_sqrt (frobeniusNormSq_nonneg M)

/-- Matrix $\ell_{p,q}$ norm
$\|\mathbf{X}\|_{p,q} = \left(\sum_j \left(\sum_i |X_{ij}|^p\right)^{q/p}\right)^{1/q}$ for
$p, q > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def matrixLpqNorm {m n : Type*} [Fintype m] [Fintype n]
    (p q : ℝ) (X : Matrix m n ℝ) : ℝ :=
  (∑ j : n, ((∑ i : m, |X i j| ^ p) ^ (1 / p)) ^ q) ^ (1 / q)

theorem matrixLpqNorm_def {m n : Type*} [Fintype m] [Fintype n]
    (p q : ℝ) (X : Matrix m n ℝ) :
    matrixLpqNorm p q X = (∑ j : n, ((∑ i : m, |X i j| ^ p) ^ (1 / p)) ^ q) ^ (1 / q) := by
  unfold matrixLpqNorm; rfl

/-- Matrix $\ell_{2,1}$ norm $\|\mathbf{X}\|_{2,1} = \sum_j \|\mathbf{x}_j\|_2$. -/
@[nolint defsWithUnderscore]
noncomputable def matrixL21Norm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  ∑ j : n, ‖colVec X j‖

theorem matrixL21Norm_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    matrixL21Norm X = ∑ j : n, ‖colVec X j‖ := by unfold matrixL21Norm; rfl

theorem matrixL21Norm_eq_matrixLpqNorm {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) :
    matrixL21Norm X = matrixLpqNorm 2 1 X := by
  unfold matrixL21Norm matrixLpqNorm
  norm_num
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, colVec_apply, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sq_abs (X i j)

/-- Matrix $\ell_{2,0}$ column-sparsity functional counting the nonzero columns of $\mathbf{X}$. -/
@[nolint defsWithUnderscore]
noncomputable def matrixL20Norm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : n ↦ colVec X j ≠ 0).card

theorem matrixL20Norm_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    matrixL20Norm X = @Finset.card n
      (@Finset.filter n (fun j ↦ colVec X j ≠ 0) (Classical.decPred _) Finset.univ) := by
  classical
  unfold matrixL20Norm
  congr

/-- Sum-of-norms $\mathrm{SON}_{2,1}(\mathbf{W}) = \sum_{i \ne j} \|\mathbf{w}_i - \mathbf{w}_j\|_2$
(summed over all ordered pairs $(i,j)$, as the diagonal terms $i = j$ vanish). -/
@[nolint defsWithUnderscore]
noncomputable def son21 {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) : ℝ :=
  ∑ i : r, ∑ j : r, ‖colVec W i - colVec W j‖

theorem son21_def {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) :
    son21 W = ∑ i : r, ∑ j : r, ‖colVec W i - colVec W j‖ := by unfold son21; rfl

theorem son21_nonneg {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) :
    0 ≤ son21 W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem son21_eq_sum_ne {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) :
    son21 W = ∑ i : r, ∑ j ∈ Finset.univ.erase i, ‖colVec W i - colVec W j‖ := by
  unfold son21
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, zero_add]

/-- Undirected edge-sum $\sum_{\{i,j\} \in E(K_r)} \|\mathbf{w}_i - \mathbf{w}_j\|_2$ over the
complete graph $K_r$. -/
@[nolint defsWithUnderscore]
noncomputable def son21Graph {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) : ℝ :=
  ∑ e ∈ (⊤ : SimpleGraph r).edgeFinset,
    Sym2.lift ⟨fun i j ↦ ‖colVec W i - colVec W j‖, fun _ _ ↦ norm_sub_rev _ _⟩ e

theorem son21Graph_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) :
    son21Graph W = ∑ e ∈ (⊤ : SimpleGraph r).edgeFinset,
      Sym2.lift ⟨fun i j ↦ ‖colVec W i - colVec W j‖, fun _ _ ↦ norm_sub_rev _ _⟩ e := by
  unfold son21Graph; rfl

/-- Ordered pairwise sum-of-norms equals twice the complete-graph edge sum:
$\mathrm{SON}_{2,1}(\mathbf{W}) = 2 \sum_{\{i,j\} \in E(K_r)} \|\mathbf{w}_i - \mathbf{w}_j\|_2$. -/
theorem son21_eq_two_mul_son21Graph {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) :
    son21 W = 2 * son21Graph W := by
  unfold son21 son21Graph
  have hdart : (∑ d : (⊤ : SimpleGraph r).Dart, ‖colVec W d.fst - colVec W d.snd‖) =
      2 * ∑ e ∈ (⊤ : SimpleGraph r).edgeFinset,
        Sym2.lift ⟨fun i j ↦ ‖colVec W i - colVec W j‖, fun _ _ ↦ norm_sub_rev _ _⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun d : (⊤ : SimpleGraph r).Dart ↦ d.edge)
      (t := (⊤ : SimpleGraph r).edgeFinset)
      (fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.adj)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := SimpleGraph.mem_edgeFinset.mp he
      have hfib : (Finset.univ.filter fun d : (⊤ : SimpleGraph r).Dart ↦ d.edge = s(i, j)) =
          {⟨(i, j), hij⟩, ⟨(j, i), hij.symm⟩} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff, SimpleGraph.Dart.ext_iff,
          Prod.ext_iff]
      rw [hfib, Finset.sum_pair (by intro h; injection h with h'; exact hij (Prod.mk.inj h').1)]
      simp [norm_sub_rev, two_mul]
  have hsum : (∑ d : (⊤ : SimpleGraph r).Dart, ‖colVec W d.fst - colVec W d.snd‖) =
      ∑ i : r, ∑ j : r, ‖colVec W i - colVec W j‖ := by
    let emb : (⊤ : SimpleGraph r).Dart ↪ r × r :=
      ⟨fun d ↦ d.toProd, fun d₁ d₂ h ↦ SimpleGraph.Dart.ext _ _ h⟩
    have hmap_sum : (∑ p ∈ Finset.univ.map emb, ‖colVec W p.1 - colVec W p.2‖) =
        ∑ d : (⊤ : SimpleGraph r).Dart, ‖colVec W d.fst - colVec W d.snd‖ :=
      Finset.sum_map Finset.univ emb (fun p : r × r ↦ ‖colVec W p.1 - colVec W p.2‖)
    rw [← hmap_sum]
    have hmap : Finset.univ.map emb =
        (Finset.univ ×ˢ Finset.univ).filter fun p : r × r ↦ p.1 ≠ p.2 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb,
        Finset.mem_filter, Finset.mem_product]
      refine ⟨?_, fun h ↦ ⟨⟨(i, j), h⟩, rfl⟩⟩
      rintro ⟨d, hd⟩
      have h1 : d.fst = i := congrArg Prod.fst hd
      have h2 : d.snd = j := congrArg Prod.snd hd
      rw [← h1, ← h2]
      exact d.adj
    rw [hmap, Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  linarith

/-- Ordered $\mathrm{SON}_{2,0}(\mathbf{W})$ counting all ordered pairs $(i,j)$ with
$\mathbf{w}_i \ne \mathbf{w}_j$. -/
@[nolint defsWithUnderscore]
noncomputable def son20 {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : r × r ↦ colVec W p.1 ≠ colVec W p.2).card

theorem son20_def {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) :
    son20 W = @Finset.card (r × r) (@Finset.filter (r × r)
      (fun p ↦ colVec W p.1 ≠ colVec W p.2) (Classical.decPred _)
      (Finset.univ ×ˢ Finset.univ)) := by
  classical
  unfold son20
  congr

/-- Unordered $\mathrm{SON}_{2,0}$ counting unordered pairs $\{i,j\} \in E(K_r)$ with
$\mathbf{w}_i \ne \mathbf{w}_j$. -/
@[nolint defsWithUnderscore]
noncomputable def son20Unordered {m r : Type*} [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) : ℕ := by
  classical
  exact ((⊤ : SimpleGraph r).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun i j ↦ colVec W i ≠ colVec W j, fun _ _ ↦ propext ne_comm⟩ e).card

theorem son20Unordered_def {m r : Type*} [Fintype r] [DecidableEq r]
    (W : Matrix m r ℝ) :
    son20Unordered W = @Finset.card (Sym2 r) (@Finset.filter (Sym2 r)
      (fun e ↦ Sym2.lift ⟨fun i j ↦ colVec W i ≠ colVec W j, fun _ _ ↦ propext ne_comm⟩ e)
      (Classical.decPred _) (⊤ : SimpleGraph r).edgeFinset) := by
  classical
  unfold son20Unordered
  congr

/-- Squared $\mathrm{SON}_{2,2}(\mathbf{W})$ functional
$\sum_{i,j} \|\mathbf{w}_i - \mathbf{w}_j\|_2^2$. -/
@[nolint defsWithUnderscore]
noncomputable def son22Sq {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) : ℝ :=
  ∑ i : r, ∑ j : r, ‖colVec W i - colVec W j‖ ^ 2

theorem son22Sq_def {m r : Type*} [Fintype m] [Fintype r] (W : Matrix m r ℝ) :
    son22Sq W = ∑ i : r, ∑ j : r, ‖colVec W i - colVec W j‖ ^ 2 := by unfold son22Sq; rfl

/-! ### Unit Sub-Simplex $\Delta^r$ and SON-NMF Objective -/

/-- Unit sub-simplex $\Delta^r = \{\mathbf{x} \in \mathbb{R}^r_+ : \sum_{i=1}^r x_i \le 1\}$
(Section 1 & Eq. (2)). -/
@[expose, nolint defsWithUnderscore]
def subSimplex (r : Type*) [Fintype r] : Set (EuclideanSpace ℝ r) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem subSimplex_def (r : Type*) [Fintype r] :
    subSimplex r = {x : EuclideanSpace ℝ r | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  unfold subSimplex; rfl

@[grind =]
theorem mem_subSimplex_iff {r : Type*} [Fintype r] {x : EuclideanSpace ℝ r} :
    x ∈ subSimplex r ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  unfold subSimplex; exact Iff.rfl

theorem zero_mem_subSimplex (r : Type*) [Fintype r] : (0 : EuclideanSpace ℝ r) ∈ subSimplex r := by
  simp [subSimplex]

theorem subSimplex_nonempty (r : Type*) [Fintype r] : (subSimplex r).Nonempty :=
  ⟨0, zero_mem_subSimplex r⟩

theorem convex_subSimplex (r : Type*) [Fintype r] : Convex ℝ (subSimplex r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  calc ∑ i : r, (a * x i + b * y i)
      = a * ∑ i : r, x i + b * ∑ i : r, y i := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

theorem isClosed_subSimplex (r : Type*) [Fintype r] : IsClosed (subSimplex r) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ r | ∀ i, 0 ≤ x i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((EuclideanSpace.proj i).continuous)
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ r ↦ ∑ i : r, x i) := by
    induction (Finset.univ : Finset r) using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (EuclideanSpace.proj a).continuous.add ih
  have h2 : IsClosed {x : EuclideanSpace ℝ r | ∑ i, x i ≤ 1} :=
    isClosed_le hsum_cont continuous_const
  exact h1.inter h2

theorem isCompact_subSimplex (r : Type*) [Fintype r] : IsCompact (subSimplex r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_subSimplex r) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ r)]
  refine ⟨Real.sqrt (Fintype.card r), fun x hx ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : r, ‖x i‖ ^ 2
      ≤ ∑ _i : r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi0 : 0 ≤ x i := hx.1 i
        have hxi1 : x i ≤ 1 := le_trans
          (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)) hx.2
        rw [Real.norm_of_nonneg hxi0]
        nlinarith
    _ = Fintype.card r := by simp

theorem isComplete_subSimplex (r : Type*) [Fintype r] : IsComplete (subSimplex r) :=
  (isCompact_subSimplex r).isComplete

/-- Euclidean metric projection $\mathrm{proj}_{\Delta^r}$ onto the unit sub-simplex $\Delta^r$. -/
@[nolint defsWithUnderscore]
noncomputable def projSubSimplex {r : Type*} [Fintype r] (x : EuclideanSpace ℝ r) :
    EuclideanSpace ℝ r :=
  GameTheory.hilbertProjection (subSimplex r) (subSimplex_nonempty r)
    (isComplete_subSimplex r) (convex_subSimplex r) x

theorem projSubSimplex_def {r : Type*} [Fintype r] (x : EuclideanSpace ℝ r) :
    projSubSimplex x = GameTheory.hilbertProjection (subSimplex r) (subSimplex_nonempty r)
      (isComplete_subSimplex r) (convex_subSimplex r) x := by unfold projSubSimplex; rfl

theorem projSubSimplex_mem {r : Type*} [Fintype r] (x : EuclideanSpace ℝ r) :
    projSubSimplex x ∈ subSimplex r :=
  GameTheory.hilbertProjection_mem _ _ _ _ x

theorem projSubSimplex_eq_self {r : Type*} [Fintype r] {x : EuclideanSpace ℝ r}
    (hx : x ∈ subSimplex r) :
    projSubSimplex x = x :=
  GameTheory.hilbertProjection_eq_self _ _ _ hx

theorem lipschitzWith_one_projSubSimplex (r : Type*) [Fintype r] :
    LipschitzWith 1 (projSubSimplex (r := r)) :=
  GameTheory.lipschitzWith_one_hilbertProjection
    (subSimplex r) (subSimplex_nonempty r) (isComplete_subSimplex r) (convex_subSimplex r)

/-- Predicate asserting that every column of $\mathbf{H} \in \mathbb{R}^{r \times n}$ belongs to
the unit sub-simplex $\Delta^r$. -/
@[expose, nolint defsWithUnderscore]
def HasSimplexCols {r n : Type*} [Fintype r] (H : Matrix r n ℝ) : Prop :=
  ∀ j : n, colVec H j ∈ subSimplex r

theorem hasSimplexCols_def {r n : Type*} [Fintype r] (H : Matrix r n ℝ) :
    HasSimplexCols H = ∀ j : n, colVec H j ∈ subSimplex r := by unfold HasSimplexCols; rfl

@[grind =]
theorem hasSimplexCols_iff {r n : Type*} [Fintype r] {H : Matrix r n ℝ} :
    HasSimplexCols H ↔ ∀ j : n, colVec H j ∈ subSimplex r := by
  unfold HasSimplexCols; exact Iff.rfl

/-- Equality-simplex scaling rigidity (Section 1 Remark, line 364): if $\mathbf{H}$ has linearly
independent rows (full row rank $r$) and both $\mathbf{H}$ and $\mathbf{D}^{-1}\mathbf{H}$ have
columns summing to $1$, then $\mathbf{D} = \mathbf{I}_r$ ($d_i = 1$ for all $i$). -/
theorem eq_one_of_eqSimplex_diag_mul {r n : Type*} [Fintype r] [DecidableEq r]
    (H : Matrix r n ℝ) (d : r → ℝ)
    (hH_lin : LinearIndependent ℝ (fun i : r ↦ H i))
    (hH_sum : ∀ j, ∑ i : r, H i j = 1)
    (hDH_sum : ∀ j, ∑ i : r, (Matrix.diagonal (fun i ↦ (d i)⁻¹) * H) i j = 1)
    (i₀ : r) :
    d i₀ = 1 := by
  have hcomb : ∑ i : r, (1 - (d i)⁻¹) • H i = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 := hH_sum j
    have h2 := hDH_sum j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h2
    have hsplit : ∑ i : r, (1 - (d i)⁻¹) * H i j =
        (∑ i : r, H i j) - ∑ i : r, (d i)⁻¹ * H i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hcoeff : 1 - (d i₀)⁻¹ = 0 := Fintype.linearIndependent_iff.mp hH_lin _ hcomb i₀
  have hinv : (d i₀)⁻¹ = 1 := by linarith
  exact inv_eq_one.mp hinv

/-- Elementwise negative-part $\ell_1$ norm $\|\max\{-\mathbf{w}, \mathbf{0}\}\|_1$ of a vector
$\mathbf{w} \in \mathbb{R}^m$. -/
@[nolint defsWithUnderscore]
def negPartL1 {m : Type*} [Fintype m] (w : EuclideanSpace ℝ m) : ℝ :=
  ∑ i : m, max (-w i) 0

theorem negPartL1_def {m : Type*} [Fintype m] (w : EuclideanSpace ℝ m) :
    negPartL1 w = ∑ i : m, max (-w i) 0 := by unfold negPartL1; rfl

theorem negPartL1_nonneg {m : Type*} [Fintype m] (w : EuclideanSpace ℝ m) :
    0 ≤ negPartL1 w :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

theorem negPartL1_eq_zero_iff {m : Type*} [Fintype m] {w : EuclideanSpace ℝ m} :
    negPartL1 w = 0 ↔ ∀ i, 0 ≤ w i := by
  unfold negPartL1
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ max_eq_right (neg_nonpos.mpr (h i))⟩
  have hi := h i (Finset.mem_univ i)
  have : -w i ≤ 0 := le_trans (le_max_left _ _) hi.le
  linarith

/-- Finite-valued $\mathrm{SON}$-NMF objective on $\Delta^r$-feasible $\mathbf{H}$
(Eq. (SON-NMF)):
$$F(\mathbf{W}, \mathbf{H}) = \frac{1}{2}\|\mathbf{W}\mathbf{H} - \mathbf{M}\|_F^2
  + \lambda\,\mathrm{SON}_{2,1}(\mathbf{W})
  + \gamma \sum_{j=1}^r \|\max\{-\mathbf{w}_j, \mathbf{0}\}\|_1.$$ -/
@[nolint defsWithUnderscore]
noncomputable def sonNmfObj {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (M : Matrix m n ℝ) (lam gamma : ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobeniusNormSq (W * H - M) +
    lam * son21 W +
    gamma * ∑ j : r, negPartL1 (colVec W j)

theorem sonNmfObj_def {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (M : Matrix m n ℝ) (lam gamma : ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) :
    sonNmfObj M lam gamma W H =
      (1 / 2 : ℝ) * frobeniusNormSq (W * H - M) +
        lam * son21 W +
        gamma * ∑ j : r, negPartL1 (colVec W j) := by unfold sonNmfObj; rfl

theorem sonNmfObj_nonneg {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (M : Matrix m n ℝ) {lam gamma : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma)
    (W : Matrix m r ℝ) (H : Matrix r n ℝ) :
    0 ≤ sonNmfObj M lam gamma W H := by
  unfold sonNmfObj
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (by norm_num) (frobeniusNormSq_nonneg _)
  · exact mul_nonneg hlam (son21_nonneg W)
  · exact mul_nonneg hgamma (Finset.sum_nonneg fun _ _ ↦ negPartL1_nonneg _)

/-- Extended-real $\mathrm{SON}$-NMF objective incorporating the simplex indicator
$\iota_{\Delta^r}(\mathbf{H})$ (Eq. (SON-NMF)). -/
@[nolint defsWithUnderscore]
noncomputable def sonNmfObjEReal {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (M : Matrix m n ℝ) (lam gamma : ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) : EReal := by
  classical
  exact if HasSimplexCols H then ((sonNmfObj M lam gamma W H : ℝ) : EReal) else ⊤

theorem sonNmfObjEReal_of_hasSimplexCols {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (M : Matrix m n ℝ) (lam gamma : ℝ) (W : Matrix m r ℝ) {H : Matrix r n ℝ}
    (hH : HasSimplexCols H) :
    sonNmfObjEReal M lam gamma W H = ((sonNmfObj M lam gamma W H : ℝ) : EReal) := by
  classical
  unfold sonNmfObjEReal
  exact ite_eq_left hH

theorem sonNmfObjEReal_of_not_hasSimplexCols {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (M : Matrix m n ℝ) (lam gamma : ℝ) (W : Matrix m r ℝ) {H : Matrix r n ℝ}
    (hH : ¬ HasSimplexCols H) :
    sonNmfObjEReal M lam gamma W H = ⊤ := by
  classical
  unfold sonNmfObjEReal
  exact ite_eq_right hH

end Papers.arxiv_2407_00706
