module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Macedo, "Advanced Algebraic
   Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized
   Capacity Constraints", arXiv:2411.07257 (v1), https://arxiv.org/abs/2411.07257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07257/README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2411_07257.Defs

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Vectorization, Constraint Matrix Rank/Nullity, and Simplified QP Optimality

Matrix formulation of the equality-constrained simplified membership subproblem for Roger Macêdo,
*Advanced Algebraic Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with
Generalized Capacity Constraints* (`arXiv:2411.07257v1`).

## Main declarations

- `vecRow`, `vecRowFin`: row-major vectorization linear equivalences
  `Matrix (Fin g) (Fin n) ℝ ≃ₗ[ℝ] (Fin g × Fin n → ℝ)` and `≃ₗ[ℝ] (Fin (g * n) → ℝ)`.
- `membershipSumBlock`, `capacityWeightBlock`, `constraintMat`, `rhsVec`: block constraint matrix
  `H` and right-hand side `h`, Kronecker product identities, and equivalence
  `constraintMat_mulVec_vecRow_eq_rhsVec_iff` with `IsSimplifiedFeasible`.
- `redundantRowVec`, `ker_transpose_constraintMat_eq_span`, `finrank_ker_transpose_constraintMat`,
  `rank_constraintMat`, `finrank_ker_constraintMat`: exact one-dimensional left kernel, rank
  `g + n - 1`, and nullity `(n - 1) * (g - 1)` of `H`.
- `reducedCapacityBlock`, `reducedConstraintMat`, `reducedRhsVec`,
  `hasFullRowRank_reducedConstraintMat`, `rank_reducedConstraintMat`,
  `reducedConstraintMat_mulVec_eq_iff`: full-row-rank reduced constraint matrix obtained by
  dropping the redundant last capacity equation.
- `existsUnique_isMinOn_quadObj_simplifiedFeasibleSet`,
  `existsUnique_isMinOn_quadObj_simplifiedFeasibleSet_of_nonempty`,
  `isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_kkt_vec`,
  `isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers`,
  `isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_reduced_kkt`: existence, uniqueness, and
  necessary and sufficient KKT conditions for the simplified quadratic subproblem.

## Source correspondence

Anchored to `algebric_fuzzy__5_.tex` (`arXiv:2411.07257v1`):
- Section 3.4.1, eqs. (30)–(31): `vecRow`, `vecRowFin`,
  `membershipSumBlock`, `capacityWeightBlock`, `constraintMat`, `rhsVec`,
  `constraintMat_mulVec_vecRow_eq_rhsVec_iff`. (Under row-major vectorization,
  `membershipSumBlock` uses `e_gᵀ ⊗ I_n` and `capacityWeightBlock` makes `I_g ⊗ zᵀ` explicit;
  see `README.md#formalization-notes` and `Errata.lean`.)
- Section 3.4.2, Lemma 3.3 (Dimension of the Feasible Set): `ker_transpose_constraintMat_eq_span`,
  `rank_constraintMat`, `finrank_ker_constraintMat`, `hasFullRowRank_reducedConstraintMat`.
- Section 3.4.3, Theorem 3.2 (Existence and Uniqueness):
  `existsUnique_isMinOn_quadObj_simplifiedFeasibleSet`,
  `isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers`,
  `isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_kkt_vec`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2411_07257

/-! ### Row-Major Vectorization -/

section Vectorization

variable {g n : ℕ}

/-- Row-major vectorization linear equivalence `U ↦ (fun (i, j) ↦ U i j)`. -/
def vecRow : Matrix (Fin g) (Fin n) ℝ ≃ₗ[ℝ] (Fin g × Fin n → ℝ) where
  toFun U p := U p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma vecRow_apply (U : Matrix (Fin g) (Fin n) ℝ) (p : Fin g × Fin n) :
    vecRow U p = U p.1 p.2 := by rfl

@[simp]
lemma vecRow_symm_apply (v : Fin g × Fin n → ℝ) (i : Fin g) (j : Fin n) :
    vecRow.symm v i j = v (i, j) := by rfl

/-- Row-major vectorization into `Fin (g * n) → ℝ` via `finProdFinEquiv`. -/
def vecRowFin : Matrix (Fin g) (Fin n) ℝ ≃ₗ[ℝ] (Fin (g * n) → ℝ) :=
  vecRow.trans (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)

@[simp]
lemma vecRowFin_apply (U : Matrix (Fin g) (Fin n) ℝ) (t : Fin (g * n)) :
    vecRowFin U t = U (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by rfl

@[simp]
lemma vecRowFin_symm_apply (v : Fin (g * n) → ℝ) (i : Fin g) (j : Fin n) :
    vecRowFin.symm v i j = v (finProdFinEquiv (i, j)) := by
  simp [vecRowFin]

/-- On the row-major flat index `finProdFinEquiv (i, j)`, `vecRowFin U` recovers `U i j`. -/
theorem vecRowFin_finProdFinEquiv (U : Matrix (Fin g) (Fin n) ℝ) (i : Fin g) (j : Fin n) :
    vecRowFin U (finProdFinEquiv (i, j)) = U i j := by
  simp

end Vectorization

/-! ### Constraint Matrix and Right-Hand Side Vector -/

section ConstraintMatrix

variable {g n : ℕ}

/-- Membership-sum constraint block `e_gᵀ ⊗ I_n`, summing each data point's memberships across
clusters. -/
def membershipSumBlock (g n : ℕ) : Matrix (Fin n) (Fin g × Fin n) ℝ :=
  Matrix.of fun j p ↦ if j = p.2 then 1 else 0

lemma membershipSumBlock_def (g n : ℕ) :
    membershipSumBlock g n = Matrix.of fun j p ↦ if j = p.2 then 1 else 0 := by rfl

@[simp]
lemma membershipSumBlock_apply (g n : ℕ) (j : Fin n) (p : Fin g × Fin n) :
    membershipSumBlock g n j p = if j = p.2 then 1 else 0 := by rfl

/-- `membershipSumBlock g n` coincides with the Kronecker product `e_gᵀ ⊗ I_n` after dropping
the singleton `Unit` row index. -/
theorem membershipSumBlock_eq_kronecker (g n : ℕ) :
    membershipSumBlock g n =
      (Matrix.kronecker (Matrix.of fun (_ : Unit) (_ : Fin g) ↦ (1 : ℝ))
        (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix (fun j ↦ ((), j)) id := by
  ext j p
  simp [Matrix.one_apply]

/-- Weighted capacity constraint block `I_g ⊗ zᵀ`, computing each cluster's weighted sum. -/
def capacityWeightBlock (g : ℕ) (z : Fin n → ℝ) : Matrix (Fin g) (Fin g × Fin n) ℝ :=
  Matrix.of fun i p ↦ if i = p.1 then z p.2 else 0

lemma capacityWeightBlock_def (g : ℕ) (z : Fin n → ℝ) :
    capacityWeightBlock g z = Matrix.of fun i p ↦ if i = p.1 then z p.2 else 0 := by rfl

@[simp]
lemma capacityWeightBlock_apply (g : ℕ) (z : Fin n → ℝ) (i : Fin g) (p : Fin g × Fin n) :
    capacityWeightBlock g z i p = if i = p.1 then z p.2 else 0 := by rfl

/-- `capacityWeightBlock g z` coincides with the Kronecker product `I_g ⊗ zᵀ` after dropping
the singleton `Unit` row index. -/
theorem capacityWeightBlock_eq_kronecker (g : ℕ) (z : Fin n → ℝ) :
    capacityWeightBlock g z =
      (Matrix.kronecker (1 : Matrix (Fin g) (Fin g) ℝ)
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ z j)).submatrix (fun i ↦ (i, ())) id := by
  ext i p
  simp [Matrix.one_apply]

/-- Full equality constraint matrix `H` stacking the membership-sum and capacity blocks. -/
def constraintMat (g : ℕ) (z : Fin n → ℝ) : Matrix (Fin n ⊕ Fin g) (Fin g × Fin n) ℝ :=
  Matrix.fromRows (membershipSumBlock g n) (capacityWeightBlock g z)

lemma constraintMat_def (g : ℕ) (z : Fin n → ℝ) :
    constraintMat g z = Matrix.fromRows (membershipSumBlock g n) (capacityWeightBlock g z) := by
  rfl

@[simp]
lemma constraintMat_apply_inl (g : ℕ) (z : Fin n → ℝ) (j : Fin n) (p : Fin g × Fin n) :
    constraintMat g z (Sum.inl j) p = if j = p.2 then 1 else 0 := by rfl

@[simp]
lemma constraintMat_apply_inr (g : ℕ) (z : Fin n → ℝ) (i : Fin g) (p : Fin g × Fin n) :
    constraintMat g z (Sum.inr i) p = if i = p.1 then z p.2 else 0 := by rfl

/-- Right-hand side vector `h = [e_n; μ]` for the linear equality constraints. -/
def rhsVec (n : ℕ) (μ : Fin g → ℝ) : Fin n ⊕ Fin g → ℝ :=
  Sum.elim (fun _ ↦ 1) μ

lemma rhsVec_def (n : ℕ) (μ : Fin g → ℝ) :
    rhsVec n μ = Sum.elim (fun _ ↦ 1) μ := by rfl

@[simp]
lemma rhsVec_inl (n : ℕ) (μ : Fin g → ℝ) (j : Fin n) :
    rhsVec n μ (Sum.inl j) = 1 := by rfl

@[simp]
lemma rhsVec_inr (n : ℕ) (μ : Fin g → ℝ) (i : Fin g) :
    rhsVec n μ (Sum.inr i) = μ i := by rfl

/-- Multiplying `membershipSumBlock g n` by `vecRow U` produces the column sums of `U`. -/
theorem membershipSumBlock_mulVec_vecRow (U : Matrix (Fin g) (Fin n) ℝ) (j : Fin n) :
    (membershipSumBlock g n *ᵥ vecRow U) j = ∑ i : Fin g, U i j := by
  simp only [Matrix.mulVec, dotProduct, membershipSumBlock_apply, vecRow_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Multiplying `capacityWeightBlock g z` by `vecRow U` produces the `z`-weighted row sums
of `U`. -/
theorem capacityWeightBlock_mulVec_vecRow (z : Fin n → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (i : Fin g) :
    (capacityWeightBlock g z *ᵥ vecRow U) i = ∑ j : Fin n, U i j * z j := by
  simp only [Matrix.mulVec, dotProduct, capacityWeightBlock_apply, vecRow_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Left-block entries of `constraintMat g z *ᵥ vecRow U` are the column sums of `U`. -/
theorem constraintMat_mulVec_vecRow_inl (z : Fin n → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (j : Fin n) :
    (constraintMat g z *ᵥ vecRow U) (Sum.inl j) = ∑ i : Fin g, U i j := by
  rw [constraintMat_def, Matrix.fromRows_mulVec]
  exact membershipSumBlock_mulVec_vecRow U j

/-- Right-block entries of `constraintMat g z *ᵥ vecRow U` are the weighted row sums of `U`. -/
theorem constraintMat_mulVec_vecRow_inr (z : Fin n → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (i : Fin g) :
    (constraintMat g z *ᵥ vecRow U) (Sum.inr i) = ∑ j : Fin n, U i j * z j := by
  rw [constraintMat_def, Matrix.fromRows_mulVec]
  exact capacityWeightBlock_mulVec_vecRow z U i

/-- The linear system `H v = h` on `v = vecRow U` is equivalent to `IsSimplifiedFeasible z μ U`. -/
theorem constraintMat_mulVec_vecRow_eq_rhsVec_iff (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) :
    constraintMat g z *ᵥ vecRow U = rhsVec n μ ↔ IsSimplifiedFeasible z μ U := by
  rw [isSimplifiedFeasible_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := congr_fun h (Sum.inl j)
      rwa [constraintMat_mulVec_vecRow_inl, rhsVec_inl] at hj
    · have hi := congr_fun h (Sum.inr i)
      rwa [constraintMat_mulVec_vecRow_inr, rhsVec_inr] at hi
  · rintro ⟨hcol, hrow⟩
    funext r
    cases r with
    | inl j => rw [constraintMat_mulVec_vecRow_inl, rhsVec_inl, hcol j]
    | inr i => rw [constraintMat_mulVec_vecRow_inr, rhsVec_inr, hrow i]

/-- Entrywise formula for `(constraintMat g z)ᵀ *ᵥ v`. -/
theorem transpose_constraintMat_mulVec_apply (g : ℕ) (z : Fin n → ℝ)
    (v : Fin n ⊕ Fin g → ℝ) (p : Fin g × Fin n) :
    ((constraintMat g z)ᵀ *ᵥ v) p = v (Sum.inl p.2) + v (Sum.inr p.1) * z p.2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    constraintMat_apply_inl, constraintMat_apply_inr]
  simp [mul_comm]

end ConstraintMatrix

/-! ### Left Kernel, Rank, and Nullity -/

section RankAndNullity

variable {g n : ℕ}

/-- Linear dependence vector `[-z; e_g]` generating the left kernel of `constraintMat g z`. -/
def redundantRowVec (g : ℕ) (z : Fin n → ℝ) : Fin n ⊕ Fin g → ℝ :=
  Sum.elim (-z) (fun _ ↦ 1)

lemma redundantRowVec_def (g : ℕ) (z : Fin n → ℝ) :
    redundantRowVec g z = Sum.elim (-z) (fun _ ↦ 1) := by rfl

@[simp]
lemma redundantRowVec_inl (g : ℕ) (z : Fin n → ℝ) (j : Fin n) :
    redundantRowVec g z (Sum.inl j) = -z j := by rfl

@[simp]
lemma redundantRowVec_inr (g : ℕ) (z : Fin n → ℝ) (i : Fin g) :
    redundantRowVec g z (Sum.inr i) = 1 := by rfl

/-- When `g ≠ 0`, `redundantRowVec g z` is nonzero. -/
theorem redundantRowVec_ne_zero [NeZero g] (z : Fin n → ℝ) :
    redundantRowVec g z ≠ 0 := by
  intro h
  have h0 := congr_fun h (Sum.inr 0)
  simp at h0

/-- The vector `redundantRowVec g z` always lies in the left kernel of `constraintMat g z`. -/
theorem transpose_constraintMat_mulVec_redundantRowVec (g : ℕ) (z : Fin n → ℝ) :
    (constraintMat g z)ᵀ *ᵥ redundantRowVec g z = 0 := by
  funext p
  rw [transpose_constraintMat_mulVec_apply]
  simp

/-- Pairing `redundantRowVec g z` with `rhsVec n μ` yields the capacity balance defect
`∑ i, μ i - ∑ j, z j`. -/
theorem redundantRowVec_dotProduct_rhsVec (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    redundantRowVec g z ⬝ᵥ rhsVec n μ = ∑ i : Fin g, μ i - ∑ j : Fin n, z j := by
  simp only [dotProduct, Fintype.sum_sum_type, redundantRowVec_inl, redundantRowVec_inr,
    rhsVec_inl, rhsVec_inr, mul_one, one_mul, Finset.sum_neg_distrib]
  ring

/-- Positive cluster capacities together with the total capacity balance force at least one
nonzero data-point weight. -/
theorem exists_weight_ne_zero [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    ∃ j₀ : Fin n, z j₀ ≠ 0 := by
  have hpos : 0 < ∑ j : Fin n, z j := by
    rw [← hbal]
    exact Finset.sum_pos (fun i _ ↦ hμ i) Finset.univ_nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  exact ⟨j₀, hj₀⟩

/-- Whenever `g ≠ 0` and some weight `z j₀` is nonzero, the left kernel of `constraintMat g z`
is spanned by `redundantRowVec g z`. -/
theorem ker_transpose_constraintMat_eq_span [NeZero g] {z : Fin n → ℝ}
    (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    LinearMap.ker (constraintMat g z)ᵀ.mulVecLin = Submodule.span ℝ {redundantRowVec g z} := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hentry : ∀ i j, v (Sum.inl j) + v (Sum.inr i) * z j = 0 := fun i j ↦ by
      have hp := congr_fun hv (i, j)
      simpa [transpose_constraintMat_mulVec_apply] using hp
    obtain ⟨j₀, hj₀⟩ := hz
    set c : ℝ := v (Sum.inr 0)
    have hconst : ∀ i : Fin g, v (Sum.inr i) = c := fun i ↦ by
      have h1 := hentry i j₀
      have h0 := hentry 0 j₀
      have hsub : (v (Sum.inr i) - c) * z j₀ = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hj₀)
    have hleft : ∀ j : Fin n, v (Sum.inl j) = -(c * z j) := fun j ↦ by
      have h0 := hentry 0 j
      linarith
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    funext r
    cases r with
    | inl j => simp [hleft j]
    | inr i => simp [hconst i]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact transpose_constraintMat_mulVec_redundantRowVec g z

/-- Whenever `g ≠ 0` and some weight `z j₀` is nonzero, the left kernel of `constraintMat g z`
has dimension `1`. -/
theorem finrank_ker_transpose_constraintMat [NeZero g] {z : Fin n → ℝ}
    (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (constraintMat g z)ᵀ.mulVecLin) = 1 := by
  rw [ker_transpose_constraintMat_eq_span hz, finrank_span_singleton (redundantRowVec_ne_zero z)]

/-- Whenever `g ≠ 0` and some weight `z j₀` is nonzero, `constraintMat g z` has rank `g + n - 1`. -/
theorem rank_constraintMat [NeZero g] {z : Fin n → ℝ} (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    (constraintMat g z).rank = g + n - 1 := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (constraintMat g z)ᵀ.mulVecLin
  have hker := finrank_ker_transpose_constraintMat (g := g) hz
  have hdom : Module.finrank ℝ (Fin n ⊕ Fin g → ℝ) = n + g := by
    simp
  have hrk : (constraintMat g z)ᵀ.rank = (constraintMat g z).rank :=
    Matrix.rank_transpose (constraintMat g z)
  have hrange : Module.finrank ℝ (LinearMap.range (constraintMat g z)ᵀ.mulVecLin) =
      (constraintMat g z).rank := by
    rw [← hrk, Matrix.rank]
  rw [hrange, hker, hdom] at hnull
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
  omega

/-- Whenever `g ≠ 0` and some weight `z j₀` is nonzero, the nullspace of `constraintMat g z`
has dimension `(n - 1) * (g - 1)`. -/
theorem finrank_ker_constraintMat [NeZero g] {z : Fin n → ℝ} (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (constraintMat g z).mulVecLin) = (n - 1) * (g - 1) := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (constraintMat g z).mulVecLin
  have hrk := rank_constraintMat (g := g) hz
  have hdom : Module.finrank ℝ (Fin g × Fin n → ℝ) = g * n := by
    simp
  have hrange : Module.finrank ℝ (LinearMap.range (constraintMat g z).mulVecLin) =
      g + n - 1 := by
    rw [← Matrix.rank, hrk]
  rw [hrange, hdom] at hnull
  obtain ⟨j₀, _⟩ := hz
  have hn_ne : n ≠ 0 := Nat.ne_of_gt (Fin.pos j₀)
  obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne g)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hnull ⊢
  have hmul : (g' + 1) * (n' + 1) = (g' + 1 + n') + n' * g' := by ring
  omega

/-- Rank of `constraintMat g z` under positive capacities and total capacity balance. -/
theorem rank_constraintMat_of_pos [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    (constraintMat g z).rank = g + n - 1 :=
  rank_constraintMat (exists_weight_ne_zero hμ hbal)

/-- Nullity of `constraintMat g z` under positive capacities and total capacity balance. -/
theorem finrank_ker_constraintMat_of_pos [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    Module.finrank ℝ (LinearMap.ker (constraintMat g z).mulVecLin) = (n - 1) * (g - 1) :=
  finrank_ker_constraintMat (exists_weight_ne_zero hμ hbal)

end RankAndNullity

/-! ### Full-Row-Rank Reduced Constraint Matrix -/

section ReducedConstraintMatrix

variable {g n : ℕ}

/-- Reduced capacity block obtained by dropping the last cluster capacity row `g - 1`. -/
def reducedCapacityBlock (g : ℕ) (z : Fin n → ℝ) :
    Matrix (Fin (g - 1)) (Fin g × Fin n) ℝ :=
  Matrix.of fun i p ↦ if Fin.castLE (Nat.sub_le g 1) i = p.1 then z p.2 else 0

lemma reducedCapacityBlock_def (g : ℕ) (z : Fin n → ℝ) :
    reducedCapacityBlock g z =
      Matrix.of fun i p ↦ if Fin.castLE (Nat.sub_le g 1) i = p.1 then z p.2 else 0 := by rfl

@[simp]
lemma reducedCapacityBlock_apply (g : ℕ) (z : Fin n → ℝ) (i : Fin (g - 1)) (p : Fin g × Fin n) :
    reducedCapacityBlock g z i p = if Fin.castLE (Nat.sub_le g 1) i = p.1 then z p.2 else 0 := by
  rfl

/-- Reduced constraint matrix stacking `membershipSumBlock g n` and `reducedCapacityBlock g z`. -/
def reducedConstraintMat (g : ℕ) (z : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin (g - 1)) (Fin g × Fin n) ℝ :=
  Matrix.fromRows (membershipSumBlock g n) (reducedCapacityBlock g z)

lemma reducedConstraintMat_def (g : ℕ) (z : Fin n → ℝ) :
    reducedConstraintMat g z =
      Matrix.fromRows (membershipSumBlock g n) (reducedCapacityBlock g z) := by rfl

@[simp]
lemma reducedConstraintMat_apply_inl (g : ℕ) (z : Fin n → ℝ) (j : Fin n) (p : Fin g × Fin n) :
    reducedConstraintMat g z (Sum.inl j) p = if j = p.2 then 1 else 0 := by rfl

@[simp]
lemma reducedConstraintMat_apply_inr (g : ℕ) (z : Fin n → ℝ) (i : Fin (g - 1))
    (p : Fin g × Fin n) :
    reducedConstraintMat g z (Sum.inr i) p =
      if Fin.castLE (Nat.sub_le g 1) i = p.1 then z p.2 else 0 := by rfl

/-- Reduced right-hand side vector obtained by dropping the last cluster capacity entry. -/
def reducedRhsVec (n : ℕ) (μ : Fin g → ℝ) : Fin n ⊕ Fin (g - 1) → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun i ↦ μ (Fin.castLE (Nat.sub_le g 1) i))

lemma reducedRhsVec_def (n : ℕ) (μ : Fin g → ℝ) :
    reducedRhsVec n μ = Sum.elim (fun _ ↦ 1) (fun i ↦ μ (Fin.castLE (Nat.sub_le g 1) i)) := by rfl

@[simp]
lemma reducedRhsVec_inl (n : ℕ) (μ : Fin g → ℝ) (j : Fin n) :
    reducedRhsVec n μ (Sum.inl j) = 1 := by rfl

@[simp]
lemma reducedRhsVec_inr (n : ℕ) (μ : Fin g → ℝ) (i : Fin (g - 1)) :
    reducedRhsVec n μ (Sum.inr i) = μ (Fin.castLE (Nat.sub_le g 1) i) := by rfl

/-- Multiplying `reducedCapacityBlock g z` by `vecRow U` yields the first `g - 1` weighted row
sums of `U`. -/
theorem reducedCapacityBlock_mulVec_vecRow (z : Fin n → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (i : Fin (g - 1)) :
    (reducedCapacityBlock g z *ᵥ vecRow U) i =
      ∑ j : Fin n, U (Fin.castLE (Nat.sub_le g 1) i) j * z j := by
  simp only [Matrix.mulVec, dotProduct, reducedCapacityBlock_apply, vecRow_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Left-block entries of `reducedConstraintMat g z *ᵥ vecRow U` are the column sums of `U`. -/
theorem reducedConstraintMat_mulVec_vecRow_inl (z : Fin n → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (j : Fin n) :
    (reducedConstraintMat g z *ᵥ vecRow U) (Sum.inl j) = ∑ i : Fin g, U i j := by
  rw [reducedConstraintMat_def, Matrix.fromRows_mulVec]
  exact membershipSumBlock_mulVec_vecRow U j

/-- Right-block entries of `reducedConstraintMat g z *ᵥ vecRow U` are the first `g - 1` weighted
row sums of `U`. -/
theorem reducedConstraintMat_mulVec_vecRow_inr (z : Fin n → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (i : Fin (g - 1)) :
    (reducedConstraintMat g z *ᵥ vecRow U) (Sum.inr i) =
      ∑ j : Fin n, U (Fin.castLE (Nat.sub_le g 1) i) j * z j := by
  rw [reducedConstraintMat_def, Matrix.fromRows_mulVec]
  exact reducedCapacityBlock_mulVec_vecRow z U i

/-- Entrywise formula for `(reducedConstraintMat g z)ᵀ *ᵥ v`. -/
theorem transpose_reducedConstraintMat_mulVec_apply (g : ℕ) (z : Fin n → ℝ)
    (v : Fin n ⊕ Fin (g - 1) → ℝ) (p : Fin g × Fin n) :
    ((reducedConstraintMat g z)ᵀ *ᵥ v) p =
      v (Sum.inl p.2) +
        (if h : p.1.val < g - 1 then v (Sum.inr ⟨p.1.val, h⟩) else 0) * z p.2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    reducedConstraintMat_apply_inl, reducedConstraintMat_apply_inr]
  have h1 : ∑ j : Fin n, (if j = p.2 then (1 : ℝ) else 0) * v (Sum.inl j) = v (Sum.inl p.2) := by
    simp
  rw [h1]
  congr 1
  split_ifs with h
  · let i₀ : Fin (g - 1) := ⟨p.1.val, h⟩
    have hsum : ∑ i : Fin (g - 1),
        (if Fin.castLE (Nat.sub_le g 1) i = p.1 then z p.2 else 0) * v (Sum.inr i) =
        ∑ i : Fin (g - 1), if i = i₀ then z p.2 * v (Sum.inr i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : Fin.castLE (Nat.sub_le g 1) i = p.1 ↔ i = i₀ := by
        simp [Fin.ext_iff, i₀]
      simp only [hiff]
      split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq']
    simp [i₀, mul_comm]
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : Fin.castLE (Nat.sub_le g 1) i ≠ p.1 := by
      intro heq
      have hlt : p.1.val < g - 1 := by
        have := congr_arg Fin.val heq
        simpa using this ▸ i.isLt
      exact h hlt
    simp [hne]

/-- Whenever `g ≠ 0` and some weight `z j₀` is nonzero, the reduced constraint matrix has full
row rank. -/
theorem hasFullRowRank_reducedConstraintMat [NeZero g] {z : Fin n → ℝ}
    (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    (reducedConstraintMat g z).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  change Function.Injective (reducedConstraintMat g z)ᵀ.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [Matrix.mulVecLin_apply] at hv
  let vExt : Fin n ⊕ Fin g → ℝ :=
    Sum.elim (fun j ↦ v (Sum.inl j))
      (fun i ↦ if h : i.val < g - 1 then v (Sum.inr ⟨i.val, h⟩) else 0)
  have hExt : (constraintMat g z)ᵀ *ᵥ vExt = 0 := by
    funext p
    have hp := congr_fun hv p
    rw [transpose_constraintMat_mulVec_apply]
    rw [transpose_reducedConstraintMat_mulVec_apply] at hp
    simpa [vExt] using hp
  have hmem : vExt ∈ Submodule.span ℝ {redundantRowVec g z} := by
    rw [← ker_transpose_constraintMat_eq_span hz, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hExt
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  let iLast : Fin g := ⟨g - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne g)) Nat.zero_lt_one⟩
  have hlast := congr_fun hc (Sum.inr iLast)
  have hc0 : c = 0 := by
    have hnot : ¬ (iLast.val < g - 1) := by simp [iLast]
    simpa [vExt, hnot] using hlast
  subst hc0
  rw [zero_smul] at hc
  funext r
  cases r with
  | inl j =>
    have hj := congr_fun hc (Sum.inl j)
    simpa [vExt] using hj.symm
  | inr i =>
    have hi := congr_fun hc (Sum.inr (Fin.castLE (Nat.sub_le g 1) i))
    have hlt : (Fin.castLE (Nat.sub_le g 1) i).val < g - 1 := i.isLt
    simpa [vExt, hlt] using hi.symm

/-- Full row rank of `reducedConstraintMat g z` under positive capacities and total capacity
balance. -/
theorem hasFullRowRank_reducedConstraintMat_of_pos [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    (reducedConstraintMat g z).HasFullRowRank :=
  hasFullRowRank_reducedConstraintMat (exists_weight_ne_zero hμ hbal)

/-- Whenever `g ≠ 0` and some weight `z j₀` is nonzero, `reducedConstraintMat g z` has rank
`g + n - 1`. -/
theorem rank_reducedConstraintMat [NeZero g] {z : Fin n → ℝ} (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    (reducedConstraintMat g z).rank = g + n - 1 := by
  have hfull := hasFullRowRank_reducedConstraintMat (g := g) hz
  rw [Matrix.hasFullRowRank_def] at hfull
  have hrange : LinearMap.range (reducedConstraintMat g z).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hfull
  rw [Matrix.rank, hrange, finrank_top]
  simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
  omega

/-- Under the total capacity condition `∑ i, μ i = ∑ j, z j`, the reduced linear system
`H_red v = h_red` is equivalent to full simplified feasibility `IsSimplifiedFeasible z μ U`. -/
theorem reducedConstraintMat_mulVec_eq_iff [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) (U : Matrix (Fin g) (Fin n) ℝ) :
    reducedConstraintMat g z *ᵥ vecRow U = reducedRhsVec n μ ↔ IsSimplifiedFeasible z μ U := by
  rw [isSimplifiedFeasible_iff]
  constructor
  · intro h
    have hcol : ∀ j : Fin n, ∑ i : Fin g, U i j = 1 := fun j ↦ by
      have hj := congr_fun h (Sum.inl j)
      rwa [reducedConstraintMat_mulVec_vecRow_inl, reducedRhsVec_inl] at hj
    have hrow_lt : ∀ i : Fin g, i.val < g - 1 → ∑ j : Fin n, U i j * z j = μ i := fun i hi ↦ by
      have hri := congr_fun h (Sum.inr ⟨i.val, hi⟩)
      rw [reducedConstraintMat_mulVec_vecRow_inr, reducedRhsVec_inr] at hri
      have hcast : Fin.castLE (Nat.sub_le g 1) ⟨i.val, hi⟩ = i := Fin.ext rfl
      simpa [hcast] using hri
    refine ⟨hcol, fun i ↦ ?_⟩
    by_cases hi : i.val < g - 1
    · exact hrow_lt i hi
    · let iLast : Fin g :=
        ⟨g - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne g)) Nat.zero_lt_one⟩
      have hi_eq : i = iLast := by
        apply Fin.ext
        have hlt := i.isLt
        dsimp only [iLast]
        omega
      subst hi_eq
      have htot : ∑ k : Fin g, ∑ j : Fin n, U k j * z j = ∑ k : Fin g, μ k := by
        calc
          ∑ k : Fin g, ∑ j : Fin n, U k j * z j
              = ∑ j : Fin n, ∑ k : Fin g, U k j * z j := Finset.sum_comm
          _ = ∑ j : Fin n, (∑ k : Fin g, U k j) * z j :=
              Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
          _ = ∑ j : Fin n, z j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcol j, one_mul]
          _ = ∑ k : Fin g, μ k := hbal.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast),
        ← Finset.add_sum_erase _ (fun k ↦ μ k) (Finset.mem_univ iLast)] at htot
      have herase : ∑ k ∈ Finset.univ.erase iLast, ∑ j : Fin n, U k j * z j =
          ∑ k ∈ Finset.univ.erase iLast, μ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ iLast := (Finset.mem_erase.mp hk).1
        have hklt : k.val < g - 1 := by
          have hval : k.val ≠ g - 1 := fun hv ↦ hkne (Fin.ext hv)
          have hlt := k.isLt
          omega
        exact hrow_lt k hklt
      linarith
  · rintro ⟨hcol, hrow⟩
    funext r
    cases r with
    | inl j => rw [reducedConstraintMat_mulVec_vecRow_inl, reducedRhsVec_inl, hcol j]
    | inr i =>
      rw [reducedConstraintMat_mulVec_vecRow_inr, reducedRhsVec_inr,
        hrow (Fin.castLE (Nat.sub_le g 1) i)]

end ReducedConstraintMatrix

/-! ### Existence, Uniqueness, and KKT Conditions for the Simplified Subproblem -/

section SimplifiedOptimality

variable {g n : ℕ}

private lemma two_smul_diagonal_eq (d : Matrix (Fin g) (Fin n) ℝ) :
    (2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2) =
      Matrix.diagonal (fun p : Fin g × Fin n ↦ 2 * (d p.1 p.2) ^ 2) := by
  ext p q
  by_cases h : p = q <;> simp [h]

private lemma posSemidef_two_smul_diagonal_sq (d : Matrix (Fin g) (Fin n) ℝ) :
    ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2)).PosSemidef := by
  rw [two_smul_diagonal_eq, Matrix.posSemidef_diagonal_iff]
  intro p
  positivity

private lemma posDef_two_smul_diagonal_sq {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2)).PosDef := by
  rw [two_smul_diagonal_eq, Matrix.posDef_diagonal_iff]
  intro p
  exact mul_pos two_pos (hd p.1 p.2)

private lemma qpObj_eq_quadObj (d : Matrix (Fin g) (Fin n) ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    Optimization.qpObj ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2))
      0 (vecRow U) = quadObj d U := by
  rw [Optimization.qpObj_zero_grad, two_smul_diagonal_eq, quadObj_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, vecRow_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma isQPFeasible_fromRows_neg_iff (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (v : Fin g × Fin n → ℝ) :
    Optimization.IsQPFeasible (Matrix.fromRows (constraintMat g z) (-constraintMat g z))
      (Sum.elim (rhsVec n μ) (-rhsVec n μ)) v ↔ constraintMat g z *ᵥ v = rhsVec n μ := by
  rw [Optimization.isQPFeasible_iff]
  constructor
  · intro h
    funext r
    have hle := h (Sum.inl r)
    have hge := h (Sum.inr r)
    simp only [Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec,
      Pi.neg_apply] at hle hge
    linarith
  · intro h k
    cases k with
    | inl r =>
      simp only [Matrix.fromRows_mulVec, Sum.elim_inl, h]
      exact le_rfl
    | inr r =>
      simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.neg_mulVec, Pi.neg_apply, h]
      exact le_rfl

private lemma isQPPrimalOpt_iff_isMinOn_quadObj (d : Matrix (Fin g) (Fin n) ℝ)
    (z : Fin n → ℝ) (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    Optimization.IsQPPrimalOpt
      ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2)) 0
      (Matrix.fromRows (constraintMat g z) (-constraintMat g z))
      (Sum.elim (rhsVec n μ) (-rhsVec n μ)) (vecRow U) ↔
      U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_fromRows_neg_iff,
    constraintMat_mulVec_vecRow_eq_rhsVec_iff, mem_simplifiedFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin V hV ↦ ?_, fun hmin q hq ↦ ?_⟩
  · have hq : Optimization.IsQPFeasible
        (Matrix.fromRows (constraintMat g z) (-constraintMat g z))
        (Sum.elim (rhsVec n μ) (-rhsVec n μ)) (vecRow V) := by
      rw [isQPFeasible_fromRows_neg_iff, constraintMat_mulVec_vecRow_eq_rhsVec_iff]
      exact mem_simplifiedFeasibleSet_iff.mp hV
    have hle := hmin (vecRow V) hq
    rwa [qpObj_eq_quadObj, qpObj_eq_quadObj] at hle
  · rw [isQPFeasible_fromRows_neg_iff] at hq
    have hV : vecRow.symm q ∈ simplifiedFeasibleSet z μ := by
      rw [mem_simplifiedFeasibleSet_iff, ← constraintMat_mulVec_vecRow_eq_rhsVec_iff]
      simpa using hq
    have hle := hmin hV
    rw [qpObj_eq_quadObj, ← vecRow.apply_symm_apply q, qpObj_eq_quadObj]
    exact hle

private lemma transpose_fromRows_neg_mulVec (H : Matrix (Fin n ⊕ Fin g) (Fin g × Fin n) ℝ)
    (lam : (Fin n ⊕ Fin g) ⊕ (Fin n ⊕ Fin g) → ℝ) :
    (Matrix.fromRows H (-H))ᵀ *ᵥ lam =
      Hᵀ *ᵥ (fun r ↦ lam (Sum.inl r) - lam (Sum.inr r)) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, neg_mul,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- When all squared distances `d_{ij}²` are strictly positive and the simplified feasible set is
non-empty, the simplified quadratic membership subproblem admits a unique global minimizer. -/
theorem existsUnique_isMinOn_quadObj_simplifiedFeasibleSet_of_nonempty
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hne : (simplifiedFeasibleSet z μ).Nonempty) :
    ∃! U, U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U := by
  obtain ⟨U₀, hU₀⟩ := hne
  have hfeas : ∃ v₀, Optimization.IsQPFeasible
      (Matrix.fromRows (constraintMat g z) (-constraintMat g z))
      (Sum.elim (rhsVec n μ) (-rhsVec n μ)) v₀ := by
    refine ⟨vecRow U₀, ?_⟩
    rw [isQPFeasible_fromRows_neg_iff, constraintMat_mulVec_vecRow_eq_rhsVec_iff]
    exact mem_simplifiedFeasibleSet_iff.mp hU₀
  obtain ⟨vStar, hvStar, hvUniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (posDef_two_smul_diagonal_sq hd) 0
    (Matrix.fromRows (constraintMat g z) (-constraintMat g z))
    (Sum.elim (rhsVec n μ) (-rhsVec n μ)) hfeas
  refine ⟨vecRow.symm vStar, ?_, ?_⟩
  · dsimp only
    rw [← isQPPrimalOpt_iff_isMinOn_quadObj]
    simpa using hvStar
  · intro U hU
    rw [← isQPPrimalOpt_iff_isMinOn_quadObj] at hU
    have heq : vecRow U = vStar := hvUniq (vecRow U) hU
    exact vecRow.injective (by simpa using heq)

/-- When `g ≠ 0`, `d_{ij}² > 0`, `μ_i > 0`, and `∑ i, μ i = ∑ j, z j`, the simplified quadratic
membership subproblem admits a unique global minimizer. -/
theorem existsUnique_isMinOn_quadObj_simplifiedFeasibleSet [NeZero g]
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hμ : ∀ i, 0 < μ i)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    ∃! U, U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U :=
  existsUnique_isMinOn_quadObj_simplifiedFeasibleSet_of_nonempty hd
    (simplifiedFeasibleSet_nonempty hμ hbal)

/-- Matrix KKT characterization of global optimality for the simplified quadratic subproblem. -/
theorem isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_kkt_vec
    (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) :
    (U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U) ↔
      ∃ lam : Fin n ⊕ Fin g → ℝ,
        ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2)) *ᵥ vecRow U +
            (constraintMat g z)ᵀ *ᵥ lam = 0 ∧
          constraintMat g z *ᵥ vecRow U = rhsVec n μ := by
  rw [← isQPPrimalOpt_iff_isMinOn_quadObj,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT (posSemidef_two_smul_diagonal_sq d)]
  constructor
  · rintro ⟨lamIneq, hkkt⟩
    rw [Optimization.isQPKKT_iff, isQPFeasible_fromRows_neg_iff] at hkkt
    refine ⟨fun r ↦ lamIneq (Sum.inl r) - lamIneq (Sum.inr r), ?_, hkkt.1⟩
    have hstat := hkkt.2.2.2
    rw [zero_add, transpose_fromRows_neg_mulVec] at hstat
    exact hstat
  · rintro ⟨lam, hstat, hfeas⟩
    refine ⟨Sum.elim (fun r ↦ max (lam r) 0) (fun r ↦ max (-lam r) 0), ?_⟩
    rw [Optimization.isQPKKT_iff, isQPFeasible_fromRows_neg_iff]
    refine ⟨hfeas, ?_, ?_, ?_⟩
    · intro k
      cases k with
      | inl r => exact le_max_right _ _
      | inr r => exact le_max_right _ _
    · intro k
      cases k with
      | inl r =>
        simp [Matrix.fromRows_mulVec, hfeas]
      | inr r =>
        simp [Matrix.fromRows_mulVec, Matrix.neg_mulVec, hfeas]
    · rw [zero_add, transpose_fromRows_neg_mulVec]
      have hdiff : (fun r ↦ max (lam r) 0 - max (-lam r) 0) = lam := by
        funext r
        rcases le_total (lam r) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]
          ring
        · rw [max_eq_left h, max_eq_right (by linarith)]
          ring
      simpa [hdiff] using hstat

/-- Coordinate KKT characterization of global optimality for the simplified quadratic subproblem
with equality multipliers `α : Fin n → ℝ` and `β : Fin g → ℝ`. -/
theorem isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers
    (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) :
    (U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U) ↔
      IsSimplifiedFeasible z μ U ∧
        ∃ (α : Fin n → ℝ) (β : Fin g → ℝ),
          ∀ i j, 2 * U i j * (d i j) ^ 2 + α j + β i * z j = 0 := by
  rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_kkt_vec]
  constructor
  · rintro ⟨lam, hstat, hfeas⟩
    refine ⟨(constraintMat_mulVec_vecRow_eq_rhsVec_iff z μ U).mp hfeas,
      fun j ↦ lam (Sum.inl j), fun i ↦ lam (Sum.inr i), fun i j ↦ ?_⟩
    have hp := congr_fun hstat (i, j)
    simp only [Pi.add_apply, Pi.zero_apply, two_smul_diagonal_eq, Matrix.mulVec_diagonal,
      vecRow_apply, transpose_constraintMat_mulVec_apply] at hp
    linarith
  · rintro ⟨hfeas, α, β, hstat⟩
    refine ⟨Sum.elim α β, ?_, (constraintMat_mulVec_vecRow_eq_rhsVec_iff z μ U).mpr hfeas⟩
    funext p
    simp only [Pi.add_apply, Pi.zero_apply, two_smul_diagonal_eq, Matrix.mulVec_diagonal,
      vecRow_apply, transpose_constraintMat_mulVec_apply, Sum.elim_inl, Sum.elim_inr]
    linarith [hstat p.1 p.2]

/-- Reduced-constraint KKT characterization of global optimality using the full-row-rank matrix
`reducedConstraintMat g z` under the total capacity condition `∑ i, μ i = ∑ j, z j`. -/
theorem isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_reduced_kkt [NeZero g]
    (d : Matrix (Fin g) (Fin n) ℝ) {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) (U : Matrix (Fin g) (Fin n) ℝ) :
    (U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U) ↔
      ∃ lam : Fin n ⊕ Fin (g - 1) → ℝ,
        ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2)) *ᵥ vecRow U +
            (reducedConstraintMat g z)ᵀ *ᵥ lam = 0 ∧
          reducedConstraintMat g z *ᵥ vecRow U = reducedRhsVec n μ := by
  rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_kkt_vec]
  constructor
  · rintro ⟨lam, hstat, hfeas⟩
    let iLast : Fin g := ⟨g - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne g)) Nat.zero_lt_one⟩
    let c : ℝ := lam (Sum.inr iLast)
    let lamRed : Fin n ⊕ Fin (g - 1) → ℝ :=
      Sum.elim (fun j ↦ lam (Sum.inl j) + c * z j)
        (fun i ↦ lam (Sum.inr (Fin.castLE (Nat.sub_le g 1) i)) - c)
    refine ⟨lamRed, ?_, (reducedConstraintMat_mulVec_eq_iff hbal U).mpr
      ((constraintMat_mulVec_vecRow_eq_rhsVec_iff z μ U).mp hfeas)⟩
    have htr : (reducedConstraintMat g z)ᵀ *ᵥ lamRed = (constraintMat g z)ᵀ *ᵥ lam := by
      funext p
      rw [transpose_reducedConstraintMat_mulVec_apply, transpose_constraintMat_mulVec_apply]
      split_ifs with h
      · have hcast : Fin.castLE (Nat.sub_le g 1) ⟨p.1.val, h⟩ = p.1 := Fin.ext rfl
        simp only [lamRed, Sum.elim_inl, Sum.elim_inr, hcast]
        ring
      · have hp : p.1 = iLast := by
          apply Fin.ext
          have hlt := p.1.isLt
          dsimp only [iLast]
          omega
        simp only [lamRed, Sum.elim_inl, zero_mul, add_zero, hp, c]
    rwa [htr]
  · rintro ⟨lamRed, hstat, hfeas⟩
    let lam : Fin n ⊕ Fin g → ℝ :=
      Sum.elim (fun j ↦ lamRed (Sum.inl j))
        (fun i ↦ if h : i.val < g - 1 then lamRed (Sum.inr ⟨i.val, h⟩) else 0)
    refine ⟨lam, ?_, (constraintMat_mulVec_vecRow_eq_rhsVec_iff z μ U).mpr
      ((reducedConstraintMat_mulVec_eq_iff hbal U).mp hfeas)⟩
    have htr : (constraintMat g z)ᵀ *ᵥ lam = (reducedConstraintMat g z)ᵀ *ᵥ lamRed := by
      funext p
      rw [transpose_constraintMat_mulVec_apply, transpose_reducedConstraintMat_mulVec_apply]
      simp [lam]
    rwa [htr]

end SimplifiedOptimality

end Papers.arxiv_2411_07257
