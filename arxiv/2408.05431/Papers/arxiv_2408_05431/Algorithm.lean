module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Gomez-Leos, Oscar López, "Simple
   and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan", arXiv:2408.05431
   (v1), https://arxiv.org/abs/2408.05431v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05431.LowerBound
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

/-!
# Gauss-Jordan Tensor Completion Algorithm and Main Results

Formalizes Algorithm 1 (`pdcode:exactrank1tc`), `claim:correctness`, the operation-count bound
`O(qN + m(dN)^2)`, `theorem:main-result`, `theorem:main-informal`, a non-degenerate `N = 2, d = 2`
witness, and the `d = 1` upper-bound counterexample of `arXiv:2408.05431v1`.

## Main declarations

* `Papers.arxiv_2408_05431.augmentedMatrix`, `Papers.arxiv_2408_05431.linearSolve`,
  `Papers.arxiv_2408_05431.mulVec_linearSolve_of_consistent`: computable Gauss-Jordan linear
  system solver backed by `TauCeti.rowReduce` and `TauCeti.kernelVector`.
* `Papers.arxiv_2408_05431.gaussJordanParams`, `Papers.arxiv_2408_05431.queryTensor`,
  `Papers.arxiv_2408_05431.gaussJordanSolver`: Algorithm 1 (`pdcode:exactrank1tc`) taking only
  observed entries `obs : S → ℝ` and returning `O(N)`-queryable predictions on `Fin N → Fin d`.
* `Papers.arxiv_2408_05431.claim_correctness`: exact reconstruction `gaussJordanSolver S
  (fun x ↦ U x.1) = U` whenever `D_S A` matches the row space of `A` over both `ZMod 2` and `ℝ`.
* `Papers.arxiv_2408_05431.rowReduceSolveOps`, `Papers.arxiv_2408_05431.gaussJordanOps`,
  `Papers.arxiv_2408_05431.gaussJordanOps_le`: operation count bounded by `46 * (qN + m(dN)^2)`.
* `Papers.arxiv_2408_05431.main_result`, `Papers.arxiv_2408_05431.main_informal`: combined
  sample, runtime, and lower-bound guarantees (`theorem:main-result` and `theorem:main-informal`,
  repaired to `2 ≤ d`).
* `Papers.arxiv_2408_05431.nonvacuous_witness_rank1_completion`,
  `Papers.arxiv_2408_05431.erratum_upper_bound_d_one_counterexample`: non-vacuity witness for
  `N = 2, d = 2` and impossibility counterexample at `d = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05431

open MeasureTheory
open scoped Matrix

/-! ### 1. Computable Gauss-Jordan Linear System Solver -/

section LinearSolver

/-- Augmented matrix `[M ∣ b]` appending right-hand side `b` as the last column of `M`. -/
def augmentedMatrix {F : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) : Matrix (Fin m) (Fin (n + 1)) F :=
  Matrix.of fun i ↦ Fin.snoc (M i) (b i)

/-- Definitional expansion of `augmentedMatrix`. -/
theorem augmentedMatrix_def {F : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) :
    augmentedMatrix M b = Matrix.of fun i ↦ Fin.snoc (M i) (b i) := rfl

@[simp, grind =] theorem augmentedMatrix_apply_castSucc {F : Type*} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (i : Fin m) (j : Fin n) :
    augmentedMatrix M b i j.castSucc = M i j := by
  simp [augmentedMatrix_def]

@[simp, grind =] theorem augmentedMatrix_apply_last {F : Type*} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (i : Fin m) :
    augmentedMatrix M b i (Fin.last n) = b i := by
  simp [augmentedMatrix_def]

/-- Computable Gauss-Jordan linear solver: extracts a candidate solution `x` to `M *ᵥ x = b` from
the augmented kernel vector
`TauCeti.kernelVector (List.ofFn (augmentedMatrix M b)) (Fin.last n)`. -/
def linearSolve {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : Fin n → F :=
  fun j ↦ -TauCeti.kernelVector (List.ofFn (augmentedMatrix M b)) (Fin.last n) j.castSucc

/-- Definitional expansion of `linearSolve`. -/
theorem linearSolve_def {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    linearSolve M b =
      fun j ↦ -TauCeti.kernelVector (List.ofFn (augmentedMatrix M b)) (Fin.last n) j.castSucc :=
  rfl

/-- Correctness of `linearSolve`: whenever `M *ᵥ z = b` is consistent over `[Field F]`,
`M *ᵥ linearSolve M b = b`. -/
theorem mulVec_linearSolve_of_consistent {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (hcons : ∃ z : Fin n → F, M *ᵥ z = b) :
    M *ᵥ linearSolve M b = b := by
  obtain ⟨z, hz⟩ := hcons
  let aug := augmentedMatrix M b
  let v : Fin (n + 1) → F := Fin.snoc z (-1)
  have haug_v : aug *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply]
    have hi : (∑ j : Fin n, M i j * z j) = b i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hz i
    simp [aug, v, hi]
  have hfree : TauCeti.IsFreeColumn (List.ofFn aug) (Fin.last n) := by
    by_contra hnot
    obtain ⟨i, hpiv⟩ := (TauCeti.not_isFreeColumn_iff (List.ofFn aug)).mp hnot
    have hdot : TauCeti.rowReduceMatrix (List.ofFn aug) i ⬝ᵥ v = 0 :=
      (TauCeti.mulVec_eq_zero_iff_rowReduceMatrix aug v).mp haug_v i
    rw [dotProduct, Fin.sum_univ_castSucc] at hdot
    have hzero_left :
        (∑ j : Fin n, TauCeti.rowReduceMatrix (List.ofFn aug) i j.castSucc * v j.castSucc) =
          0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hlt : j.castSucc < ((TauCeti.rowReduce (List.ofFn aug)).get i).1 := by
        have hp : ((TauCeti.rowReduce (List.ofFn aug)).get i).1 = Fin.last n := by
          simpa [TauCeti.pivotColumn_apply] using hpiv
        rw [hp]
        exact Fin.castSucc_lt_last j
      have hr0 : TauCeti.rowReduceMatrix (List.ofFn aug) i j.castSucc = 0 := by
        rw [TauCeti.rowReduceMatrix_apply]
        exact TauCeti.rowReduce_eq_zero_of_lt (List.ofFn aug) (List.get_mem _ _) hlt
      rw [hr0, zero_mul]
    have hlast : TauCeti.rowReduceMatrix (List.ofFn aug) i (Fin.last n) = 1 := by
      rw [← hpiv, TauCeti.rowReduceMatrix_pivotColumn, ite_eq_left_iff]
      exact fun h ↦ absurd rfl h
    rw [hzero_left, zero_add, hlast, one_mul] at hdot
    have hv_last : v (Fin.last n) = -1 := by simp [v]
    rw [hv_last] at hdot
    exact (neg_ne_zero.mpr one_ne_zero) hdot
  let w := TauCeti.kernelVector (List.ofFn aug) (Fin.last n)
  have hw_last : w (Fin.last n) = 1 := by
    simpa [w] using TauCeti.kernelVector_apply_of_isFreeColumn hfree (Fin.last n)
  have haug_w : aug *ᵥ w = 0 := by
    simp [w]
  ext i
  have hi : (aug *ᵥ w) i = 0 := congrFun haug_w i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
  simp only [Matrix.mulVec, dotProduct, linearSolve_def, aug, augmentedMatrix_apply_castSucc,
    augmentedMatrix_apply_last, hw_last, mul_one] at hi ⊢
  have hneg :
      (∑ j : Fin n, M i j * -w j.castSucc) = -∑ j : Fin n, M i j * w j.castSucc := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hneg]
  exact neg_eq_iff_add_eq_zero.mpr hi

end LinearSolver

/-! ### 2. `pdcode:exactrank1tc` and Correctness (`claim:correctness`) -/

section AlgorithmOne

/-- Row-selected submatrix `D_S A` reindexed on `Fin S.card × Fin (N * d)` for
`TauCeti.rowReduce`. -/
noncomputable def encodedMat (K : Type*) [Zero K] [One K] {N d : ℕ}
    (S : Finset (Fin N → Fin d)) : Matrix (Fin (Fintype.card S)) (Fin (N * d)) K :=
  Matrix.of fun r c ↦
    coeffMatrix K N d ((Fintype.equivFin S).symm r).1 (finProdFinEquiv.symm c)

/-- Definitional expansion of `encodedMat`. -/
theorem encodedMat_def (K : Type*) [Zero K] [One K] {N d : ℕ}
    (S : Finset (Fin N → Fin d)) :
    encodedMat K S = Matrix.of fun r c ↦
      coeffMatrix K N d ((Fintype.equivFin S).symm r).1 (finProdFinEquiv.symm c) := rfl

/-- Binary right-hand side `D_S f(U)` reindexed on `Fin S.card`. -/
noncomputable def rhsF2 {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    Fin (Fintype.card S) → ZMod 2 :=
  fun r ↦ signBit (obs ((Fintype.equivFin S).symm r))

/-- Definitional expansion of `rhsF2`. -/
theorem rhsF2_def {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    rhsF2 S obs = fun r ↦ signBit (obs ((Fintype.equivFin S).symm r)) := rfl

/-- Real right-hand side `D_S f̃(U)` reindexed on `Fin S.card`. -/
noncomputable def rhsR {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    Fin (Fintype.card S) → ℝ :=
  fun r ↦ logAbs (obs ((Fintype.equivFin S).symm r))

/-- Definitional expansion of `rhsR`. -/
theorem rhsR_def {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    rhsR S obs = fun r ↦ logAbs (obs ((Fintype.equivFin S).symm r)) := rfl

/-- `Algorithm` (`pdcode:exactrank1tc`, preprocessing): computes solution vectors `(y₁, y₂)` over
`ZMod 2` and `ℝ` from the sampled entries `obs : S → ℝ` using Gauss-Jordan elimination. -/
noncomputable def gaussJordanParams {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    (Fin N × Fin d → ZMod 2) × (Fin N × Fin d → ℝ) :=
  let y₁Fin := linearSolve (encodedMat (ZMod 2) S) (rhsF2 S obs)
  let y₂Fin := @linearSolve ℝ _ (Classical.decEq ℝ) _ _ (encodedMat ℝ S) (rhsR S obs)
  (fun p ↦ y₁Fin (finProdFinEquiv p), fun p ↦ y₂Fin (finProdFinEquiv p))

/-- Definitional expansion of `gaussJordanParams`. -/
theorem gaussJordanParams_def {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    gaussJordanParams S obs =
      (fun p ↦ linearSolve (encodedMat (ZMod 2) S) (rhsF2 S obs) (finProdFinEquiv p),
        fun p ↦ @linearSolve ℝ _ (Classical.decEq ℝ) _ _
          (encodedMat ℝ S) (rhsR S obs) (finProdFinEquiv p)) := rfl

/-- `Algorithm` (`pdcode:exactrank1tc`, query step): evaluates the reconstructed tensor at a query
index `idx : Fin N → Fin d` in `O(N)` arithmetic operations via
`bitSign (∑ k, y₁ (k, idx k)) * exp (∑ k, y₂ (k, idx k))`. -/
noncomputable def queryTensor {N d : ℕ} (y₁ : Fin N × Fin d → ZMod 2)
    (y₂ : Fin N × Fin d → ℝ) (idx : Fin N → Fin d) : ℝ :=
  bitSign (∑ k : Fin N, y₁ (k, idx k)) * Real.exp (∑ k : Fin N, y₂ (k, idx k))

/-- Definitional expansion of `queryTensor`. -/
theorem queryTensor_def {N d : ℕ} (y₁ : Fin N × Fin d → ZMod 2)
    (y₂ : Fin N × Fin d → ℝ) (idx : Fin N → Fin d) :
    queryTensor y₁ y₂ idx =
      bitSign (∑ k : Fin N, y₁ (k, idx k)) * Real.exp (∑ k : Fin N, y₂ (k, idx k)) := rfl

@[simp, grind =] theorem queryTensor_apply {N d : ℕ} (y₁ : Fin N × Fin d → ZMod 2)
    (y₂ : Fin N × Fin d → ℝ) (idx : Fin N → Fin d) :
    queryTensor y₁ y₂ idx =
      bitSign (∑ k : Fin N, y₁ (k, idx k)) * Real.exp (∑ k : Fin N, y₂ (k, idx k)) := rfl

/-- `Algorithm` (`pdcode:exactrank1tc`): takes only `S : Finset (Fin N → Fin d)` and observed
entries `obs : S → ℝ`, solves the binary and real Gauss-Jordan systems, and outputs the query
oracle `Fin N → Fin d → ℝ`. -/
noncomputable def gaussJordanSolver {N d : ℕ} (S : Finset (Fin N → Fin d))
    (obs : S → ℝ) : (Fin N → Fin d) → ℝ :=
  let params := gaussJordanParams S obs
  queryTensor params.1 params.2

/-- Definitional expansion of `gaussJordanSolver`. -/
theorem gaussJordanSolver_def {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) :
    gaussJordanSolver S obs =
      queryTensor (gaussJordanParams S obs).1 (gaussJordanParams S obs).2 := rfl

private lemma mulVec_coeffMatrix_eq_sum {K : Type*} [Semiring K] {N d : ℕ}
    (y : Fin N × Fin d → K) (idx : Fin N → Fin d) :
    (coeffMatrix K N d *ᵥ y) idx = ∑ k : Fin N, y (k, idx k) := by
  simp only [Matrix.mulVec, dotProduct, coeffMatrix_apply, coeffRow_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (idx k)]
  · simp
  · intro j _ hj; simp [hj.symm]
  · simp

private lemma rowSpace_fromRows_eq_left {K : Type*} [Ring K] {m₁ m₂ n : Type*}
    (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) (h : rowSpace K A₁ = rowSpace K A₂) :
    rowSpace K A₁ = rowSpace K (Matrix.fromRows A₁ A₂) := by
  refine le_antisymm ?_ ?_
  · rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : A₁.row i = (Matrix.fromRows A₁ A₂).row (Sum.inl i) := by
      ext j; simp
    rw [hrow]
    exact row_mem_rowSpace K (Matrix.fromRows A₁ A₂) (Sum.inl i)
  · rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with i | i
    · have hrow : (Matrix.fromRows A₁ A₂).row (Sum.inl i) = A₁.row i := by
        ext j; simp
      rw [hrow]
      exact row_mem_rowSpace K A₁ i
    · have hrow : (Matrix.fromRows A₁ A₂).row (Sum.inr i) = A₂.row i := by
        ext j; simp
      rw [hrow, h]
      exact row_mem_rowSpace K A₂ i

private lemma mulVec_encodedMat_iff {K : Type*} [Semiring K] {N d : ℕ}
    (S : Finset (Fin N → Fin d)) (b : S → K) (yFin : Fin (N * d) → K) :
    encodedMat K S *ᵥ yFin = (fun r ↦ b ((Fintype.equivFin S).symm r)) ↔
      subMatrixRows (coeffMatrix K N d) S *ᵥ (fun p ↦ yFin (finProdFinEquiv p)) = b := by
  constructor
  · intro h
    ext x
    have hr := congrFun h (Fintype.equivFin S x)
    simp only [Matrix.mulVec, dotProduct, encodedMat_def, Matrix.of_apply,
      Equiv.symm_apply_apply, coeffMatrix_apply] at hr
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p ↦ coeffRow K x.1 p * yFin (finProdFinEquiv p))
      (fun c ↦ by simp only [Equiv.apply_symm_apply])] at hr
    simpa [Matrix.mulVec, dotProduct, subMatrixRows_apply, coeffMatrix_apply] using hr
  · intro h
    ext r
    have hx := congrFun h ((Fintype.equivFin S).symm r)
    simp only [Matrix.mulVec, dotProduct, encodedMat_def, Matrix.of_apply, coeffMatrix_apply]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p ↦ coeffRow K ((Fintype.equivFin S).symm r).1 p * yFin (finProdFinEquiv p))
      (fun c ↦ by simp only [Equiv.apply_symm_apply])]
    simpa [Matrix.mulVec, dotProduct, subMatrixRows_apply, coeffMatrix_apply] using hx

/-- `Claim` (`claim:correctness`): if `U` is rank-1 with nonzero entries and `D_S A` recovers the
row spaces of `A` over both `ZMod 2` and `ℝ`, then `gaussJordanSolver` reconstructs `U` exactly
from `U|_S`. -/
theorem claim_correctness {N d : ℕ} {U : (Fin N → Fin d) → ℝ}
    (h1 : IsRankOne U) (h0 : HasNonzeroEntries U) {S : Finset (Fin N → Fin d)}
    (hF2 : rowSpace (ZMod 2) (subMatrixRows (coeffMatrix (ZMod 2) N d) S) =
      rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d))
    (hR : rowSpace ℝ (subMatrixRows (coeffMatrix ℝ N d) S) =
      rowSpace ℝ (coeffMatrix ℝ N d)) :
    gaussJordanSolver S (fun x ↦ U x.1) = U := by
  obtain ⟨⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩, _⟩ := observation_decomposition_lemma h1 h0
  let obs : S → ℝ := fun x ↦ U x.1
  have hz₁_sub : subMatrixRows (coeffMatrix (ZMod 2) N d) S *ᵥ z₁ = fun x : S ↦ signBit (obs x) :=
    ((observation_isometry S h0 z₁ z₂).mpr fun idx _ ↦
      ⟨congrFun hz₁ idx, congrFun hz₂ idx, bitSign_mul_exp_logAbs (h0 idx)⟩).1
  have hz₂_sub : subMatrixRows (coeffMatrix ℝ N d) S *ᵥ z₂ = fun x : S ↦ logAbs (obs x) :=
    ((observation_isometry S h0 z₁ z₂).mpr fun idx _ ↦
      ⟨congrFun hz₁ idx, congrFun hz₂ idx, bitSign_mul_exp_logAbs (h0 idx)⟩).2
  have hcons₁ : ∃ w₁ : Fin (N * d) → ZMod 2,
      encodedMat (ZMod 2) S *ᵥ w₁ = rhsF2 S obs := by
    refine ⟨fun c ↦ z₁ (finProdFinEquiv.symm c), ?_⟩
    exact (mulVec_encodedMat_iff S (fun x ↦ signBit (obs x)) _).mpr
      (by simpa [Function.comp] using hz₁_sub)
  have hcons₂ : ∃ w₂ : Fin (N * d) → ℝ, encodedMat ℝ S *ᵥ w₂ = rhsR S obs := by
    refine ⟨fun c ↦ z₂ (finProdFinEquiv.symm c), ?_⟩
    exact (mulVec_encodedMat_iff S (fun x ↦ logAbs (obs x)) _).mpr
      (by simpa [Function.comp] using hz₂_sub)
  have hy₁_sub :
      subMatrixRows (coeffMatrix (ZMod 2) N d) S *ᵥ (gaussJordanParams S obs).1 =
        fun x : S ↦ signBit (obs x) := by
    rw [gaussJordanParams_def]
    exact (mulVec_encodedMat_iff S (fun x ↦ signBit (obs x)) _).mp
      (mulVec_linearSolve_of_consistent _ _ hcons₁)
  have hy₂_sub :
      subMatrixRows (coeffMatrix ℝ N d) S *ᵥ (gaussJordanParams S obs).2 =
        fun x : S ↦ logAbs (obs x) := by
    rw [gaussJordanParams_def]
    exact (mulVec_encodedMat_iff S (fun x ↦ logAbs (obs x)) _).mp
      (@mulVec_linearSolve_of_consistent ℝ _ (Classical.decEq ℝ) _ _
        (encodedMat ℝ S) (rhsR S obs) hcons₂)
  have hfull₁ : coeffMatrix (ZMod 2) N d *ᵥ (gaussJordanParams S obs).1 =
      fun idx ↦ signBit (U idx) := by
    have hfrom_cons : ∃ z,
        Matrix.fromRows (subMatrixRows (coeffMatrix (ZMod 2) N d) S)
          (coeffMatrix (ZMod 2) N d) *ᵥ z =
          Sum.elim (fun x : S ↦ signBit (obs x)) (fun idx ↦ signBit (U idx)) := by
      refine ⟨z₁, funext fun i ↦ ?_⟩
      rcases i with x | idx
      · simpa [Matrix.mulVec] using congrFun hz₁_sub x
      · simpa [Matrix.mulVec] using congrFun hz₁ idx
    exact (lemma_partial_sys_consistency (subMatrixRows (coeffMatrix (ZMod 2) N d) S)
      (coeffMatrix (ZMod 2) N d) (fun x : S ↦ signBit (obs x)) (fun idx ↦ signBit (U idx))
      hfrom_cons (rowSpace_fromRows_eq_left _ _ hF2) hy₁_sub).1
  have hfull₂ : coeffMatrix ℝ N d *ᵥ (gaussJordanParams S obs).2 =
      fun idx ↦ logAbs (U idx) := by
    have hfrom_cons : ∃ z,
        Matrix.fromRows (subMatrixRows (coeffMatrix ℝ N d) S)
          (coeffMatrix ℝ N d) *ᵥ z =
          Sum.elim (fun x : S ↦ logAbs (obs x)) (fun idx ↦ logAbs (U idx)) := by
      refine ⟨z₂, funext fun i ↦ ?_⟩
      rcases i with x | idx
      · simpa [Matrix.mulVec] using congrFun hz₂_sub x
      · simpa [Matrix.mulVec] using congrFun hz₂ idx
    exact (lemma_partial_sys_consistency (subMatrixRows (coeffMatrix ℝ N d) S)
      (coeffMatrix ℝ N d) (fun x : S ↦ logAbs (obs x)) (fun idx ↦ logAbs (U idx))
      hfrom_cons (rowSpace_fromRows_eq_left _ _ hR) hy₂_sub).1
  ext idx
  rw [gaussJordanSolver_def, queryTensor_apply,
    ← mulVec_coeffMatrix_eq_sum (gaussJordanParams S obs).1 idx,
    ← mulVec_coeffMatrix_eq_sum (gaussJordanParams S obs).2 idx,
    congrFun hfull₁ idx, congrFun hfull₂ idx, bitSign_mul_exp_logAbs (h0 idx)]

end AlgorithmOne

/-! ### 3. Operation-Count Complexity and Main Theorems (`theorem:main-result`, `main-informal`) -/

section MainResults

/-- Field/comparison operation count of `TauCeti.rowReduce` + `TauCeti.kernelVector` on an
`m × (n + 1)` augmented matrix yielding `r` pivot rows. -/
def rowReduceSolveOps (m n r : ℕ) : ℕ :=
  (n + 1) * m + 2 * r * (m + r) * (n + 1) + r * (n + 1) + n

/-- Definitional expansion of `rowReduceSolveOps`. -/
theorem rowReduceSolveOps_def (m n r : ℕ) :
    rowReduceSolveOps m n r = (n + 1) * m + 2 * r * (m + r) * (n + 1) + r * (n + 1) + n := rfl

/-- Total operation count of `gaussJordanSolver` on `S` followed by `q` calls to `queryTensor`,
tracking the actual pivot counts `(TauCeti.rowReduce ...).length` of both systems. -/
noncomputable def gaussJordanOps {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ)
    (q : ℕ) : ℕ :=
  let r₁ := (TauCeti.rowReduce
    (List.ofFn (augmentedMatrix (encodedMat (ZMod 2) S) (rhsF2 S obs)))).length
  let r₂ := (@TauCeti.rowReduce ℝ _ (Classical.decEq ℝ) _
    (List.ofFn (augmentedMatrix (encodedMat ℝ S) (rhsR S obs)))).length
  rowReduceSolveOps S.card (N * d) r₁ + rowReduceSolveOps S.card (N * d) r₂ + q * (2 * N + 3)

/-- Definitional expansion of `gaussJordanOps`. -/
theorem gaussJordanOps_def {N d : ℕ} (S : Finset (Fin N → Fin d)) (obs : S → ℝ) (q : ℕ) :
    gaussJordanOps S obs q =
      rowReduceSolveOps S.card (N * d)
          (TauCeti.rowReduce
            (List.ofFn (augmentedMatrix (encodedMat (ZMod 2) S) (rhsF2 S obs)))).length +
        rowReduceSolveOps S.card (N * d)
          (@TauCeti.rowReduce ℝ _ (Classical.decEq ℝ) _
            (List.ofFn (augmentedMatrix (encodedMat ℝ S) (rhsR S obs)))).length +
        q * (2 * N + 3) := rfl

private lemma rowReduceSolveOps_le {c m n r : ℕ} (hc : c ≤ m) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hrc : r ≤ c) (hrn : r ≤ n + 1) :
    rowReduceSolveOps c n r ≤ 23 * m * n ^ 2 := by
  rw [rowReduceSolveOps_def]
  have hnn : n + 1 ≤ 2 * n := by omega
  have hrn2 : r ≤ 2 * n := by omega
  have hnm : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
  have h1 : (n + 1) * c ≤ 2 * m * n ^ 2 := by
    calc
      (n + 1) * c ≤ (2 * n) * m := by gcongr
      _ ≤ (2 * n ^ 2) * m := by gcongr
      _ = 2 * m * n ^ 2 := by ring
  have h2 : 2 * r * (c + r) * (n + 1) ≤ 16 * m * n ^ 2 := by
    have hcr : c + r ≤ 2 * m := by omega
    calc
      2 * r * (c + r) * (n + 1) ≤ 2 * (2 * n) * (2 * m) * (2 * n) := by gcongr
      _ = 16 * m * n ^ 2 := by ring
  have h3 : r * (n + 1) ≤ 4 * m * n ^ 2 := by
    calc
      r * (n + 1) ≤ (2 * n) * (2 * n) := by gcongr
      _ = 4 * 1 * n ^ 2 := by ring
      _ ≤ 4 * m * n ^ 2 := by gcongr
  have h4 : n ≤ m * n ^ 2 := by
    calc
      n ≤ 1 * n ^ 2 := by linarith
      _ ≤ m * n ^ 2 := by gcongr
  linarith

/-- Verified runtime bound: `gaussJordanOps S obs q ≤ 46 * (q * N + m * (d * N)^2)` whenever
`1 ≤ N`, `1 ≤ d`, `1 ≤ m`, and `S.card ≤ m`. -/
theorem gaussJordanOps_le {N d m : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hm : 1 ≤ m)
    {S : Finset (Fin N → Fin d)} (hSm : S.card ≤ m) (obs : S → ℝ) (q : ℕ) :
    gaussJordanOps S obs q ≤ 46 * (q * N + m * (d * N) ^ 2) := by
  rw [gaussJordanOps_def]
  let A₁ := augmentedMatrix (encodedMat (ZMod 2) S) (rhsF2 S obs)
  let A₂ := augmentedMatrix (encodedMat ℝ S) (rhsR S obs)
  have hr₁_c : (TauCeti.rowReduce (List.ofFn A₁)).length ≤ S.card := by
    rw [TauCeti.length_rowReduce_ofFn]
    exact (Matrix.rank_le_height A₁).trans_eq (Fintype.card_coe S)
  have hr₁_n : (TauCeti.rowReduce (List.ofFn A₁)).length ≤ N * d + 1 := by
    rw [TauCeti.length_rowReduce_ofFn]
    exact Matrix.rank_le_width A₁
  have hr₂_c :
      (@TauCeti.rowReduce ℝ _ (Classical.decEq ℝ) _ (List.ofFn A₂)).length ≤ S.card := by
    rw [@TauCeti.length_rowReduce_ofFn ℝ _ (Classical.decEq ℝ) _ _ A₂]
    exact (Matrix.rank_le_height A₂).trans_eq (Fintype.card_coe S)
  have hr₂_n :
      (@TauCeti.rowReduce ℝ _ (Classical.decEq ℝ) _ (List.ofFn A₂)).length ≤ N * d + 1 := by
    rw [@TauCeti.length_rowReduce_ofFn ℝ _ (Classical.decEq ℝ) _ _ A₂]
    exact Matrix.rank_le_width A₂
  have hnd : 1 ≤ N * d := Nat.mul_pos hN hd
  have h1 := rowReduceSolveOps_le hSm hm hnd hr₁_c hr₁_n
  have h2 := rowReduceSolveOps_le hSm hm hnd hr₂_c hr₂_n
  have hq : q * (2 * N + 3) ≤ 46 * (q * N) := by
    have h2n3 : 2 * N + 3 ≤ 46 * N := by omega
    calc
      q * (2 * N + 3) ≤ q * (46 * N) := Nat.mul_le_mul_left q h2n3
      _ = 46 * (q * N) := by ring
  have hsq : (N * d) ^ 2 = (d * N) ^ 2 := by ring
  rw [hsq] at h1 h2
  linarith

/-- `Theorem` (`theorem:main-result`, repaired to `2 ≤ d`):
1. (Upper bound) `gaussJordanSolver` takes only `S : Finset (Fin N → Fin d)` and observed values
`obs : S → ℝ`, draws `m ≤ 3 * (d * N)^2 * log d` uniform entries, recovers every rank-1
nonzero-entry tensor `U` with probability at least `2 / 3` (no `‖U‖_∞ ≤ ρ` bound is needed for
exact recovery), and executes in at most `46 * (qN + m(dN)^2)` operations (`gaussJordanOps`) on
`q` queries.
2. (Lower bound) There exist absolute constants `n₀ : ℕ` and `C_lb > 0` (`n₀ = 78`, `C_lb = 1 / 8`)
such that for `n₀ ≤ d * N`, any randomized estimator drawing fewer than `C_lb * d * log (d * N)`
samples suffers Frobenius error at least `ρ * √(d^(N - 1))` with probability at least `1 / 3`. -/
theorem main_result :
    ∃ (C_ub : ℝ) (C_time n₀ : ℕ) (C_lb : ℝ),
      0 < C_ub ∧ 0 < C_lb ∧
      (∀ {N d : ℕ}, 1 ≤ N → 2 ≤ d →
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C_ub * ((d : ℝ) * N) ^ 2 * Real.log d ∧
          (∀ {U : (Fin N → Fin d) → ℝ}, IsRankOne U → HasNonzeroEntries U →
            (2 : ℝ) / 3 ≤
              (rowSampleMeasure m N d).real
                {y | gaussJordanSolver (sampledRowSet y) (fun x ↦ U x.1) = U}) ∧
          (∀ (y : Fin m → Fin N → Fin d) (obs : sampledRowSet y → ℝ) (q : ℕ),
            gaussJordanOps (sampledRowSet y) obs q ≤ C_time * (q * N + m * (d * N) ^ 2))) ∧
      (∀ {N d m : ℕ} {ρ : ℝ} {R : Type*} [MeasurableSpace R] (ν : Measure R)
          [IsProbabilityMeasure ν]
          (est : R → (Fin m → (Fin N → Fin d) × ℝ) → (Fin N → Fin d) → ℝ),
          (∀ (y : Fin m → Fin N → Fin d) (v : Fin m → ℝ) (idx : Fin N → Fin d),
            Measurable fun r ↦ est r (fun t ↦ (y t, v t)) idx) →
          1 ≤ N → 2 ≤ d → n₀ ≤ d * N → 0 < ρ →
          (m : ℝ) < C_lb * d * Real.log (d * N) →
          ∃ U : (Fin N → Fin d) → ℝ,
            IsRankOne U ∧ HasNonzeroEntries U ∧ (∀ idx, |U idx| ≤ ρ) ∧
              (1 : ℝ) / 3 ≤
                ((rowSampleMeasure m N d).prod ν).real
                  {p : (Fin m → Fin N → Fin d) × R |
                    ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
                      Matrix.frobeniusNorm
                        (est p.2 (fun t ↦ (p.1 t, U (p.1 t))) - U)}) := by
  obtain ⟨n₀, C_lb, hC_lb, hminimax⟩ := lower_bound_minimax
  refine ⟨3, 46, n₀, C_lb, by norm_num, hC_lb, ?_, ?_⟩
  · intro N d hN hd
    have : IsProbabilityMeasure (rowSampleMeasure (rowCollectorSamples N d) N d) :=
      isProbabilityMeasure_rowSampleMeasure (rowCollectorSamples N d) N d (by omega)
    obtain ⟨hm_le, hprob⟩ := lemma_rowcollector hN hd
    refine ⟨rowCollectorSamples N d, ?_, hm_le, ?_, ?_⟩
    · rw [rowCollectorSamples_def]
      have hdn : 2 * N ≤ d * N := Nat.mul_le_mul_right N hd
      have : 1 ≤ d * N - (N - 1) := by omega
      exact Nat.mul_pos (by omega) this
    · intro U h1 h0
      refine hprob.trans (measureReal_mono fun y ⟨hF2, hR⟩ ↦ ?_)
      exact claim_correctness h1 h0 hF2 hR
    · intro y obs q
      have hm1 : 1 ≤ rowCollectorSamples N d := by
        rw [rowCollectorSamples_def]
        have hdn : 2 * N ≤ d * N := Nat.mul_le_mul_right N hd
        have : 1 ≤ d * N - (N - 1) := by omega
        exact Nat.mul_pos (by omega) this
      have hSm : (sampledRowSet y).card ≤ rowCollectorSamples N d := by
        rw [sampledRowSet_def]
        exact (Finset.card_image_le).trans (by simp)
      exact gaussJordanOps_le hN (by omega) hm1 hSm obs q
  · intro N d m ρ R _ ν _ est hest hN hd hdn hρ hm
    exact hminimax ν est hest hN hd hdn hρ hm

/-- `Theorem` (`theorem:main-informal`, repaired to `2 ≤ d`): for any fixed tensor order `N ≥ 1`,
there exist `N`-dependent constants `C_ub > 0`, `C_time : ℕ`, `d₀ : ℕ`, `C_lb > 0` such that
`gaussJordanSolver` solves Rank-1 Completion using `m ≤ C_ub * d^2 * log d` samples in
`≤ C_time * m * d^2` preprocessing operations (`≤ C_time * (q + m * d^2)` with `q` queries, via
`gaussJordanOps`), while for `d ≥ d₀`, any randomized estimator drawing fewer than
`C_lb * d * log d` samples suffers Frobenius error `≥ ρ * √(d^(N - 1))` with probability at least
`1 / 3`. -/
theorem main_informal {N : ℕ} (hN : 1 ≤ N) :
    ∃ (C_ub : ℝ) (C_time d₀ : ℕ) (C_lb : ℝ),
      0 < C_ub ∧ 0 < C_lb ∧
      (∀ {d : ℕ}, 2 ≤ d →
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C_ub * (d : ℝ) ^ 2 * Real.log d ∧
          (∀ {U : (Fin N → Fin d) → ℝ}, IsRankOne U → HasNonzeroEntries U →
            (2 : ℝ) / 3 ≤
              (rowSampleMeasure m N d).real
                {y | gaussJordanSolver (sampledRowSet y) (fun x ↦ U x.1) = U}) ∧
          (∀ (y : Fin m → Fin N → Fin d) (obs : sampledRowSet y → ℝ) (q : ℕ),
            gaussJordanOps (sampledRowSet y) obs 0 ≤ C_time * (m * d ^ 2) ∧
              gaussJordanOps (sampledRowSet y) obs q ≤ C_time * (q + m * d ^ 2))) ∧
      (∀ {d m : ℕ} {ρ : ℝ} {R : Type*} [MeasurableSpace R] (ν : Measure R)
          [IsProbabilityMeasure ν]
          (est : R → (Fin m → (Fin N → Fin d) × ℝ) → (Fin N → Fin d) → ℝ),
          (∀ (y : Fin m → Fin N → Fin d) (v : Fin m → ℝ) (idx : Fin N → Fin d),
            Measurable fun r ↦ est r (fun t ↦ (y t, v t)) idx) →
          2 ≤ d → d₀ ≤ d → 0 < ρ →
          (m : ℝ) < C_lb * d * Real.log d →
          ∃ U : (Fin N → Fin d) → ℝ,
            IsRankOne U ∧ HasNonzeroEntries U ∧ (∀ idx, |U idx| ≤ ρ) ∧
              (1 : ℝ) / 3 ≤
                ((rowSampleMeasure m N d).prod ν).real
                  {p : (Fin m → Fin N → Fin d) × R |
                    ρ * Real.sqrt ((d : ℝ) ^ (N - 1)) ≤
                      Matrix.frobeniusNorm
                        (est p.2 (fun t ↦ (p.1 t, U (p.1 t))) - U)}) := by
  obtain ⟨C_ub, C_time, n₀, C_lb, hC_ub, hC_lb, hub, hlb⟩ := main_result
  refine ⟨C_ub * (N : ℝ) ^ 2, C_time * N ^ 2, max n₀ 2, C_lb,
    mul_pos hC_ub (by positivity), hC_lb, ?_, ?_⟩
  · intro d hd
    obtain ⟨m, hm1, hm_le, hrec, hops⟩ := hub hN hd
    refine ⟨m, hm1, ?_, hrec, fun y obs q ↦ ?_⟩
    · calc
        (m : ℝ) ≤ C_ub * ((d : ℝ) * N) ^ 2 * Real.log d := hm_le
        _ = (C_ub * (N : ℝ) ^ 2) * (d : ℝ) ^ 2 * Real.log d := by ring
    · have h0 := hops y obs 0
      have hq := hops y obs q
      refine ⟨?_, ?_⟩
      · calc
          gaussJordanOps (sampledRowSet y) obs 0 ≤ C_time * (0 * N + m * (d * N) ^ 2) := h0
          _ = C_time * N ^ 2 * (m * d ^ 2) := by ring
      · have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
        have hqn : q * N ≤ N ^ 2 * q := by
          calc
            q * N ≤ q * N ^ 2 := by gcongr
            _ = N ^ 2 * q := by ring
        calc
          gaussJordanOps (sampledRowSet y) obs q ≤ C_time * (q * N + m * (d * N) ^ 2) := hq
          _ = C_time * (q * N + N ^ 2 * (m * d ^ 2)) := by ring
          _ ≤ C_time * (N ^ 2 * q + N ^ 2 * (m * d ^ 2)) := by gcongr
          _ = C_time * N ^ 2 * (q + m * d ^ 2) := by ring
  · intro d m ρ R _ ν _ est hest hd hd0 hρ hm
    have hdn : n₀ ≤ d * N := by
      have h1 : n₀ ≤ d := (le_max_left n₀ 2).trans hd0
      exact h1.trans (Nat.le_mul_of_pos_right d hN)
    have hlog : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) * N) := by
      apply Real.log_le_log (by positivity)
      have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hm_dn : (m : ℝ) < C_lb * d * Real.log (d * N) := by
      have hmul : C_lb * d * Real.log d ≤ C_lb * d * Real.log (d * N) := by gcongr
      exact lt_of_lt_of_le hm hmul
    exact hlb ν est hest hN hd hdn hρ hm_dn

end MainResults

/-! ### 4. Intended-Domain Non-Vacuity Witness and `d = 1` Upper-Bound Counterexample -/

section WitnessesAndCounterexamples

/-- Concrete non-degenerate `N = 2, d = 2` intended-domain witness: for the rank-1 tensor
`U = ![1, -2] ⊗ ![3, 4]` (mixed signs and distinct non-unit magnitudes) and the `3`-element subset
`S = {![0, 0], ![0, 1], ![1, 0]}` of size `dN - (N - 1) = 3`, `D_S A` spans `row_K(A)` over
both `ZMod 2` and `ℝ`, and `gaussJordanSolver S (fun x ↦ U x.1) = U`. -/
theorem nonvacuous_witness_rank1_completion :
    let u : Fin 2 → Fin 2 → ℝ := ![ ![1, -2], ![3, 4] ]
    let U : (Fin 2 → Fin 2) → ℝ := Matrix.outerProd u
    let S : Finset (Fin 2 → Fin 2) := { ![0, 0], ![0, 1], ![1, 0] }
    IsRankOne U ∧ HasNonzeroEntries U ∧ S.card = 3 ∧
      rowSpace (ZMod 2) (subMatrixRows (coeffMatrix (ZMod 2) 2 2) S) =
        rowSpace (ZMod 2) (coeffMatrix (ZMod 2) 2 2) ∧
      rowSpace ℝ (subMatrixRows (coeffMatrix ℝ 2 2) S) =
        rowSpace ℝ (coeffMatrix ℝ 2 2) ∧
      gaussJordanSolver S (fun x ↦ U x.1) = U := by
  intro u U S
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have h1 : IsRankOne U := ⟨u, rfl⟩
  have h0 : HasNonzeroEntries U := by
    intro idx
    dsimp [U]
    rw [Matrix.outerProd_apply, Fin.prod_univ_two]
    have hi0 := h2 (idx 0)
    have hi1 := h2 (idx 1)
    rcases hi0 with h | h <;> rcases hi1 with g | g <;> simp [u, h, g]
  have hcard : S.card = 3 := by decide
  have hrowSpace : ∀ (K : Type) [Ring K],
      rowSpace K (subMatrixRows (coeffMatrix K 2 2) S) = rowSpace K (coeffMatrix K 2 2) := by
    intro K _
    refine le_antisymm ?_ ?_
    · rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨⟨idx, _⟩, rfl⟩
      have hrow : (subMatrixRows (coeffMatrix K 2 2) S).row ⟨idx, ‹_›⟩ =
          (coeffMatrix K 2 2).row idx := by
        ext p; simp [subMatrixRows_apply]
      rw [hrow]
      exact row_mem_rowSpace K (coeffMatrix K 2 2) idx
    · rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      have hmem_S : ∀ r ∈ S, (coeffMatrix K 2 2).row r ∈
          rowSpace K (subMatrixRows (coeffMatrix K 2 2) S) := fun r hr ↦ by
        have hrow : (coeffMatrix K 2 2).row r =
            (subMatrixRows (coeffMatrix K 2 2) S).row ⟨r, hr⟩ := by
          ext p; simp [subMatrixRows_apply]
        rw [hrow]
        exact row_mem_rowSpace K (subMatrixRows (coeffMatrix K 2 2) S) ⟨r, hr⟩
      have hi0 := h2 (idx 0)
      have hi1 := h2 (idx 1)
      rcases hi0 with h | h <;> rcases hi1 with g | g
      · have hidx : idx = ![0, 0] := by ext i; fin_cases i <;> simp [h, g]
        rw [hidx]; exact hmem_S ![0, 0] (by decide)
      · have hidx : idx = ![0, 1] := by ext i; fin_cases i <;> simp [h, g]
        rw [hidx]; exact hmem_S ![0, 1] (by decide)
      · have hidx : idx = ![1, 0] := by ext i; fin_cases i <;> simp [h, g]
        rw [hidx]; exact hmem_S ![1, 0] (by decide)
      · have hidx : idx = ![1, 1] := by ext i; fin_cases i <;> simp [h, g]
        have hcomb : (coeffMatrix K 2 2).row ![1, 1] =
            (coeffMatrix K 2 2).row ![0, 1] + (coeffMatrix K 2 2).row ![1, 0] -
              (coeffMatrix K 2 2).row ![0, 0] := by
          ext ⟨k, j⟩
          fin_cases k <;> fin_cases j <;> simp [coeffMatrix_row, coeffRow_apply]
        rw [hidx, hcomb]
        exact Submodule.sub_mem _
          (Submodule.add_mem _ (hmem_S ![0, 1] (by decide)) (hmem_S ![1, 0] (by decide)))
          (hmem_S ![0, 0] (by decide))
  have hF2 := hrowSpace (ZMod 2)
  have hR := hrowSpace ℝ
  exact ⟨h1, h0, hcard, hF2, hR, claim_correctness h1 h0 hF2 hR⟩

/-- Counterexample for the `d = 1` omission in the upper bound of `theorem:main-result` and
`lemma:rowcollector` (`arXiv:2408.05431v1`, lines 268 and 444): at `d = 1`, for any `N ≥ 1` and
`C > 0`, `C * (1 * N)^2 * log 1 = 0`, forcing `m = 0` samples. With `m = 0` observations, no
randomized estimator `(R, ν, est)` can achieve exact-recovery probability `≥ 2 / 3` on both
rank-1 nonzero tensors `U₁ ≡ 1` and `U₂ ≡ 2`. -/
theorem erratum_upper_bound_d_one_counterexample {N : ℕ} (hN : 1 ≤ N) (C : ℝ) :
    C * ((1 : ℝ) * N) ^ 2 * Real.log 1 = 0 ∧
      ∀ {R : Type*} [MeasurableSpace R] (ν : Measure R)
        [MeasureTheory.IsProbabilityMeasure ν]
        (est : R → (Fin 0 → (Fin N → Fin 1) × ℝ) → (Fin N → Fin 1) → ℝ),
        (∀ (y : Fin 0 → Fin N → Fin 1) (v : Fin 0 → ℝ) (idx : Fin N → Fin 1),
          Measurable fun r ↦ est r (fun t ↦ (y t, v t)) idx) →
        let U₁ : (Fin N → Fin 1) → ℝ := fun _ ↦ 1
        let U₂ : (Fin N → Fin 1) → ℝ := fun _ ↦ 2
        IsRankOne U₁ ∧ HasNonzeroEntries U₁ ∧ (∀ idx, |U₁ idx| ≤ 2) ∧
          IsRankOne U₂ ∧ HasNonzeroEntries U₂ ∧ (∀ idx, |U₂ idx| ≤ 2) ∧
          ¬ ((2 : ℝ) / 3 ≤
                ((rowSampleMeasure 0 N 1).prod ν).real
                  {p : (Fin 0 → Fin N → Fin 1) × R |
                    est p.2 (fun t ↦ (p.1 t, U₁ (p.1 t))) = U₁} ∧
              (2 : ℝ) / 3 ≤
                ((rowSampleMeasure 0 N 1).prod ν).real
                  {p : (Fin 0 → Fin N → Fin 1) × R |
                    est p.2 (fun t ↦ (p.1 t, U₂ (p.1 t))) = U₂}) := by
  refine ⟨by simp, fun {R} _ ν _ est hest ↦ ?_⟩
  intro U₁ U₂
  have h1₁ : IsRankOne U₁ := ⟨fun _ _ ↦ 1, by ext idx; simp [U₁, Matrix.outerProd_apply]⟩
  have h1₂ : IsRankOne U₂ := by
    let k₀ : Fin N := ⟨0, hN⟩
    refine ⟨fun k _ ↦ if k = k₀ then 2 else 1, ?_⟩
    ext idx
    rw [Matrix.outerProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    simp only [↓reduceIte]
    have hrest :
        (∏ k ∈ Finset.univ.erase k₀, if k = k₀ then (2 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [hrest, mul_one]
  refine ⟨h1₁, fun _ ↦ by norm_num [U₁], fun _ ↦ by norm_num [U₁],
    h1₂, fun _ ↦ by norm_num [U₂], fun _ ↦ by norm_num [U₂], ?_⟩
  rintro ⟨hp1, hp2⟩
  have : MeasureTheory.IsProbabilityMeasure (rowSampleMeasure 0 N 1) :=
    isProbabilityMeasure_rowSampleMeasure 0 N 1 Nat.one_pos
  let S₁ : Set ((Fin 0 → Fin N → Fin 1) × R) :=
    {p | est p.2 (fun t ↦ (p.1 t, U₁ (p.1 t))) = U₁}
  let S₂ : Set ((Fin 0 → Fin N → Fin 1) × R) :=
    {p | est p.2 (fun t ↦ (p.1 t, U₂ (p.1 t))) = U₂}
  have hm1 : MeasurableSet S₁ := by
    let y₀ : Fin 0 → Fin N → Fin 1 := Fin.elim0
    let v₀ : Fin 0 → ℝ := Fin.elim0
    have hS₁_eq :
        S₁ = Set.univ ×ˢ ⋂ idx : Fin N → Fin 1,
          (fun r : R ↦ est r (fun t ↦ (y₀ t, v₀ t)) idx) ⁻¹' {U₁ idx} := by
      ext ⟨y, r⟩
      have hv : (fun t : Fin 0 ↦ (y t, U₁ (y t))) = fun t ↦ (y₀ t, v₀ t) := by
        funext t; exact Fin.elim0 t
      simp only [S₁, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff, hv]
      exact ⟨fun h idx ↦ congrFun h idx, fun h ↦ funext h⟩
    rw [hS₁_eq]
    refine MeasurableSet.univ.prod (MeasurableSet.iInter fun idx ↦ ?_)
    exact (hest y₀ v₀ idx) (measurableSet_singleton (U₁ idx))
  have hsub : S₂ ⊆ S₁ᶜ := by
    intro ⟨y, r⟩ hmem2 hmem1
    change est r (fun t ↦ (y t, U₁ (y t))) = U₁ at hmem1
    change est r (fun t ↦ (y t, U₂ (y t))) = U₂ at hmem2
    have harg : (fun t : Fin 0 ↦ (y t, U₁ (y t))) = fun t : Fin 0 ↦ (y t, U₂ (y t)) := by
      funext t; exact Fin.elim0 t
    rw [harg, hmem2] at hmem1
    have := congrFun hmem1 (fun _ ↦ 0)
    norm_num [U₁, U₂] at this
  have hle_compl : ((rowSampleMeasure 0 N 1).prod ν).real S₂ ≤
      ((rowSampleMeasure 0 N 1).prod ν).real S₁ᶜ :=
    MeasureTheory.measureReal_mono hsub
  have hcompl_eq : ((rowSampleMeasure 0 N 1).prod ν).real S₁ᶜ =
      1 - ((rowSampleMeasure 0 N 1).prod ν).real S₁ := by
    rw [MeasureTheory.measureReal_compl hm1, MeasureTheory.probReal_univ]
  linarith

end WitnessesAndCounterexamples

end Papers.arxiv_2408_05431
