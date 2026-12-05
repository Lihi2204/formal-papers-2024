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

public import Papers.arxiv_2411_07257.Defs
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Full Quadratic Programming Subproblem: Existence, Uniqueness, and KKT Conditions

Formalization of Sections 3.2 and 3.3 of Roger Macêdo, *Advanced Algebraic Manipulation
Techniques in Quadratic Programming for Fuzzy Clustering with Generalized Capacity Constraints*
(`arXiv:2411.07257v1`), proving existence, uniqueness, and Karush–Kuhn–Tucker optimality
conditions for the box- and capacity-constrained fuzzy clustering membership subproblem under
standard Lean axioms.

The membership matrix `U : Matrix (Fin g) (Fin n) ℝ` is flattened to `Fin g × Fin n → ℝ` and
bridged directly to the canonical quadratic program `Optimization.qpObj`,
`Optimization.IsQPFeasible`, `Optimization.IsQPPrimalOpt`, and `Optimization.IsQPKKT` from
`PaperLib.Optimization.NonlinearProgramming.QuadraticProgram`.

## Main declarations

- `flattenMat`, `unflattenMat`, `flattenEquiv`, `flattenHomeomorph`: linear and topological
  isomorphisms between `Matrix (Fin g) (Fin n) ℝ` and `Fin g × Fin n → ℝ`.
- `fullQPHessian`, `posSemidef_fullQPHessian`, `posDef_fullQPHessian`,
  `qpObj_fullQPHessian_eq_quadObj`: diagonal Hessian representation of `quadObj d U`.
- `FullQPConstraintIdx`, `fullQPConstraintMat`, `fullQPConstraintRhs`,
  `isQPFeasible_fullQP_iff`, `isQPPrimalOpt_fullQP_iff`: polyhedral constraint representation
  of `feasibleSet z μ` and primal optimality.
- `continuous_quadObj`, `convexOn_quadObj`, `convex_feasibleSet`, `isClosed_feasibleSet`,
  `isCompact_feasibleSet`, `exists_isMinOn_quadObj_feasibleSet_of_nonempty`,
  `exists_isMinOn_quadObj_feasibleSet`: Lemma 3.1 (convexity, compactness, and global existence).
- `strictConvexOn_quadObj`, `eq_of_isMinOn_quadObj_feasibleSet`,
  `existsUnique_isMinOn_quadObj_feasibleSet_of_nonempty`,
  `existsUnique_isMinOn_quadObj_feasibleSet`: Lemma 3.2 (strict convexity and uniqueness).
- `isFullQPKKT_of_isQPKKT`, `isQPKKT_of_isFullQPKKT`,
  `exists_isQPKKT_fullQP_iff_exists_isFullQPKKT`,
  `isMinOn_quadObj_feasibleSet_iff_exists_isFullQPKKT`, `isJointStationary_iff_blockMin`:
  Theorem 3.1 (necessary and sufficient KKT conditions and block-coordinate stationarity).

## Source correspondence

Anchored to `algebric_fuzzy__5_.tex` (`arXiv:2411.07257v1`):
- Section 3.2, Lemma 3.1 (Quadratic Programming Problem): `convexOn_quadObj`,
  `convex_feasibleSet`, `isCompact_feasibleSet`, `exists_isMinOn_quadObj_feasibleSet`.
- Section 3.2, Lemma 3.2 (Uniqueness of the Solution): `strictConvexOn_quadObj`,
  `eq_of_isMinOn_quadObj_feasibleSet`, `existsUnique_isMinOn_quadObj_feasibleSet`.
- Section 3.3, Theorem 3.1 (Karush-Kuhn-Tucker Conditions):
  `isMinOn_quadObj_feasibleSet_iff_exists_isFullQPKKT`, `isJointStationary_iff_blockMin`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2411_07257

section QPBridge

variable {g n : ℕ}

/-- Vectorization map flattening a membership matrix `U : Matrix (Fin g) (Fin n) ℝ` into
`Fin g × Fin n → ℝ`. -/
def flattenMat (U : Matrix (Fin g) (Fin n) ℝ) : Fin g × Fin n → ℝ :=
  fun p ↦ U p.1 p.2

lemma flattenMat_def (U : Matrix (Fin g) (Fin n) ℝ) :
    flattenMat U = fun p ↦ U p.1 p.2 := by rfl

@[simp]
lemma flattenMat_apply (U : Matrix (Fin g) (Fin n) ℝ) (p : Fin g × Fin n) :
    flattenMat U p = U p.1 p.2 := by rfl

@[simp]
lemma flattenMat_zero : flattenMat (0 : Matrix (Fin g) (Fin n) ℝ) = 0 := by rfl

@[simp]
lemma flattenMat_add (U V : Matrix (Fin g) (Fin n) ℝ) :
    flattenMat (U + V) = flattenMat U + flattenMat V := by rfl

@[simp]
lemma flattenMat_smul (a : ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    flattenMat (a • U) = a • flattenMat U := by rfl

/-- Inverse matrix-reshaping map `Fin g × Fin n → ℝ` back to `Matrix (Fin g) (Fin n) ℝ`. -/
def unflattenMat (v : Fin g × Fin n → ℝ) : Matrix (Fin g) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

lemma unflattenMat_def (v : Fin g × Fin n → ℝ) :
    unflattenMat v = Matrix.of fun i j ↦ v (i, j) := by rfl

@[simp]
lemma unflattenMat_apply (v : Fin g × Fin n → ℝ) (i : Fin g) (j : Fin n) :
    unflattenMat v i j = v (i, j) := by rfl

@[simp]
lemma unflattenMat_flattenMat (U : Matrix (Fin g) (Fin n) ℝ) :
    unflattenMat (flattenMat U) = U := by
  ext i j
  rfl

@[simp]
lemma flattenMat_unflattenMat (v : Fin g × Fin n → ℝ) :
    flattenMat (unflattenMat v) = v := by
  ext ⟨i, j⟩
  rfl

/-- `flattenMat` is injective on `Matrix (Fin g) (Fin n) ℝ`. -/
theorem flattenMat_injective : Function.Injective (flattenMat (g := g) (n := n)) :=
  Function.LeftInverse.injective unflattenMat_flattenMat

/-- Linear equivalence between `Matrix (Fin g) (Fin n) ℝ` and `Fin g × Fin n → ℝ`. -/
def flattenEquiv : Matrix (Fin g) (Fin n) ℝ ≃ₗ[ℝ] (Fin g × Fin n → ℝ) where
  toFun := flattenMat
  map_add' := flattenMat_add
  map_smul' := flattenMat_smul
  invFun := unflattenMat
  left_inv := unflattenMat_flattenMat
  right_inv := flattenMat_unflattenMat

@[simp]
lemma flattenEquiv_apply (U : Matrix (Fin g) (Fin n) ℝ) :
    flattenEquiv U = flattenMat U := by rfl

@[simp]
lemma flattenEquiv_symm_apply (v : Fin g × Fin n → ℝ) :
    flattenEquiv.symm v = unflattenMat v := by rfl

/-- Continuity of matrix flattening `flattenMat : Matrix (Fin g) (Fin n) ℝ → (Fin g × Fin n → ℝ)`.
-/
theorem continuous_flattenMat : Continuous (flattenMat (g := g) (n := n)) :=
  continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

/-- Continuity of matrix reshaping `unflattenMat : (Fin g × Fin n → ℝ) → Matrix (Fin g) (Fin n) ℝ`.
-/
theorem continuous_unflattenMat : Continuous (unflattenMat (g := g) (n := n)) :=
  continuous_matrix fun i j ↦ continuous_apply (i, j)

/-- Homeomorphism between `Matrix (Fin g) (Fin n) ℝ` and `Fin g × Fin n → ℝ`. -/
def flattenHomeomorph : Matrix (Fin g) (Fin n) ℝ ≃ₜ (Fin g × Fin n → ℝ) where
  toFun := flattenMat
  invFun := unflattenMat
  left_inv := unflattenMat_flattenMat
  right_inv := flattenMat_unflattenMat
  continuous_toFun := continuous_flattenMat
  continuous_invFun := continuous_unflattenMat

@[simp]
lemma flattenHomeomorph_apply (U : Matrix (Fin g) (Fin n) ℝ) :
    flattenHomeomorph U = flattenMat U := by rfl

@[simp]
lemma flattenHomeomorph_symm_apply (v : Fin g × Fin n → ℝ) :
    flattenHomeomorph.symm v = unflattenMat v := by rfl

/-- Diagonal Hessian matrix for `quadObj d` in vectorized coordinates `Fin g × Fin n`, with
diagonal entry `2 * d_{ij}^2` so that `(1/2) vᵀ H v = ∑_{i,j} u_{ij}^2 d_{ij}^2`. -/
def fullQPHessian (d : Matrix (Fin g) (Fin n) ℝ) :
    Matrix (Fin g × Fin n) (Fin g × Fin n) ℝ :=
  Matrix.diagonal fun p ↦ 2 * (d p.1 p.2) ^ 2

lemma fullQPHessian_def (d : Matrix (Fin g) (Fin n) ℝ) :
    fullQPHessian d = Matrix.diagonal fun p ↦ 2 * (d p.1 p.2) ^ 2 := by rfl

@[simp]
lemma fullQPHessian_apply (d : Matrix (Fin g) (Fin n) ℝ) (p q : Fin g × Fin n) :
    fullQPHessian d p q = if p = q then 2 * (d p.1 p.2) ^ 2 else 0 := by
  rw [fullQPHessian_def, Matrix.diagonal_apply]

lemma fullQPHessian_mulVec (d : Matrix (Fin g) (Fin n) ℝ) (v : Fin g × Fin n → ℝ)
    (p : Fin g × Fin n) :
    (fullQPHessian d *ᵥ v) p = 2 * (d p.1 p.2) ^ 2 * v p := by
  rw [fullQPHessian_def, Matrix.mulVec_diagonal]

/-- The diagonal Hessian `fullQPHessian d` is always positive semidefinite. -/
theorem posSemidef_fullQPHessian (d : Matrix (Fin g) (Fin n) ℝ) :
    (fullQPHessian d).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext p q
    by_cases h : p = q <;> simp [fullQPHessian_apply, h, eq_comm]
  · simp only [dotProduct, star_trivial, fullQPHessian_mulVec]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [show x p * (2 * (d p.1 p.2) ^ 2 * x p) = (x p) ^ 2 * (2 * (d p.1 p.2) ^ 2) by ring]
    positivity

/-- When `d_{ij}^2 > 0` for all `(i, j)`, `fullQPHessian d` is positive definite. -/
theorem posDef_fullQPHessian {d : Matrix (Fin g) (Fin n) ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (fullQPHessian d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext p q
    by_cases h : p = q <;> simp [fullQPHessian_apply, h, eq_comm]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    simp only [dotProduct, star_trivial, fullQPHessian_mulVec]
    refine Finset.sum_pos' (fun q _ ↦ ?_) ⟨p, Finset.mem_univ p, ?_⟩
    · rw [show x q * (2 * (d q.1 q.2) ^ 2 * x q) = (x q) ^ 2 * (2 * (d q.1 q.2) ^ 2) by ring]
      positivity
    · rw [show x p * (2 * (d p.1 p.2) ^ 2 * x p) = (x p) ^ 2 * (2 * (d p.1 p.2) ^ 2) by ring]
      exact mul_pos (sq_pos_of_ne_zero hp) (mul_pos two_pos (hd p.1 p.2))

/-- Exact identification of `quadObj d U` with
`Optimization.qpObj (fullQPHessian d) 0 (flattenMat U)`. -/
theorem qpObj_fullQPHessian_eq_quadObj (d : Matrix (Fin g) (Fin n) ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) :
    Optimization.qpObj (fullQPHessian d) 0 (flattenMat U) = quadObj d U := by
  rw [Optimization.qpObj_zero_grad, dotProduct]
  simp only [flattenMat_apply, fullQPHessian_mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    quadObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Row index type for the inequality form `A v ≤ b` of the full membership constraints:
column-sum upper/lower bounds (`Fin n ⊕ Fin n`), capacity upper/lower bounds (`Fin g ⊕ Fin g`),
and box lower/upper bounds (`(Fin g × Fin n) ⊕ (Fin g × Fin n)`). -/
abbrev FullQPConstraintIdx (g n : ℕ) : Type :=
  (Fin n ⊕ Fin n) ⊕ (Fin g ⊕ Fin g) ⊕ ((Fin g × Fin n) ⊕ (Fin g × Fin n))

/-- Constraint matrix encoding the linear equality and box inequality constraints of
`feasibleSet z μ` in inequality form `fullQPConstraintMat z *ᵥ flattenMat U ≤ b`. -/
def fullQPConstraintMat (z : Fin n → ℝ) :
    Matrix (FullQPConstraintIdx g n) (Fin g × Fin n) ℝ :=
  Matrix.of fun k p ↦ match k with
    | .inl (.inl j) => if p.2 = j then 1 else 0
    | .inl (.inr j) => if p.2 = j then -1 else 0
    | .inr (.inl (.inl i)) => if p.1 = i then z p.2 else 0
    | .inr (.inl (.inr i)) => if p.1 = i then -z p.2 else 0
    | .inr (.inr (.inl q)) => if p = q then -1 else 0
    | .inr (.inr (.inr q)) => if p = q then 1 else 0

lemma fullQPConstraintMat_def (z : Fin n → ℝ) :
    fullQPConstraintMat (g := g) z = Matrix.of fun k p ↦ match k with
      | .inl (.inl j) => if p.2 = j then 1 else 0
      | .inl (.inr j) => if p.2 = j then -1 else 0
      | .inr (.inl (.inl i)) => if p.1 = i then z p.2 else 0
      | .inr (.inl (.inr i)) => if p.1 = i then -z p.2 else 0
      | .inr (.inr (.inl q)) => if p = q then -1 else 0
      | .inr (.inr (.inr q)) => if p = q then 1 else 0 := by rfl

@[simp]
lemma fullQPConstraintMat_colSumUpper (z : Fin n → ℝ) (j : Fin n) (p : Fin g × Fin n) :
    fullQPConstraintMat (g := g) z (.inl (.inl j)) p = if p.2 = j then 1 else 0 := by rfl

@[simp]
lemma fullQPConstraintMat_colSumLower (z : Fin n → ℝ) (j : Fin n) (p : Fin g × Fin n) :
    fullQPConstraintMat (g := g) z (.inl (.inr j)) p = if p.2 = j then -1 else 0 := by rfl

@[simp]
lemma fullQPConstraintMat_capUpper (z : Fin n → ℝ) (i : Fin g) (p : Fin g × Fin n) :
    fullQPConstraintMat z (.inr (.inl (.inl i))) p = if p.1 = i then z p.2 else 0 := by rfl

@[simp]
lemma fullQPConstraintMat_capLower (z : Fin n → ℝ) (i : Fin g) (p : Fin g × Fin n) :
    fullQPConstraintMat z (.inr (.inl (.inr i))) p = if p.1 = i then -z p.2 else 0 := by rfl

@[simp]
lemma fullQPConstraintMat_boxLower (z : Fin n → ℝ) (q p : Fin g × Fin n) :
    fullQPConstraintMat z (.inr (.inr (.inl q))) p = if p = q then -1 else 0 := by rfl

@[simp]
lemma fullQPConstraintMat_boxUpper (z : Fin n → ℝ) (q p : Fin g × Fin n) :
    fullQPConstraintMat z (.inr (.inr (.inr q))) p = if p = q then 1 else 0 := by rfl

/-- Right-hand side vector for `fullQPConstraintMat z *ᵥ flattenMat U ≤ fullQPConstraintRhs μ`. -/
def fullQPConstraintRhs (μ : Fin g → ℝ) : FullQPConstraintIdx g n → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr (.inl (.inl i)) => μ i
  | .inr (.inl (.inr i)) => -μ i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 1

lemma fullQPConstraintRhs_def (μ : Fin g → ℝ) :
    fullQPConstraintRhs (n := n) μ = fun k ↦ match k with
      | .inl (.inl _) => 1
      | .inl (.inr _) => -1
      | .inr (.inl (.inl i)) => μ i
      | .inr (.inl (.inr i)) => -μ i
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr _)) => 1 := by
  ext k
  rcases k with (j | j) | (i | i) | (q | q) <;> rfl

@[simp]
lemma fullQPConstraintRhs_colSumUpper (μ : Fin g → ℝ) (j : Fin n) :
    fullQPConstraintRhs μ (.inl (.inl j)) = 1 := by rfl

@[simp]
lemma fullQPConstraintRhs_colSumLower (μ : Fin g → ℝ) (j : Fin n) :
    fullQPConstraintRhs μ (.inl (.inr j)) = -1 := by rfl

@[simp]
lemma fullQPConstraintRhs_capUpper (μ : Fin g → ℝ) (i : Fin g) :
    fullQPConstraintRhs (n := n) μ (.inr (.inl (.inl i))) = μ i := by rfl

@[simp]
lemma fullQPConstraintRhs_capLower (μ : Fin g → ℝ) (i : Fin g) :
    fullQPConstraintRhs (n := n) μ (.inr (.inl (.inr i))) = -μ i := by rfl

@[simp]
lemma fullQPConstraintRhs_boxLower (μ : Fin g → ℝ) (q : Fin g × Fin n) :
    fullQPConstraintRhs μ (.inr (.inr (.inl q))) = 0 := by rfl

@[simp]
lemma fullQPConstraintRhs_boxUpper (μ : Fin g → ℝ) (q : Fin g × Fin n) :
    fullQPConstraintRhs μ (.inr (.inr (.inr q))) = 1 := by rfl

@[simp]
lemma fullQPConstraintMat_mulVec_colSumUpper (z : Fin n → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (j : Fin n) :
    (fullQPConstraintMat z *ᵥ flattenMat U) (.inl (.inl j)) = ∑ i : Fin g, U i j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

@[simp]
lemma fullQPConstraintMat_mulVec_colSumLower (z : Fin n → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (j : Fin n) :
    (fullQPConstraintMat z *ᵥ flattenMat U) (.inl (.inr j)) = -(∑ i : Fin g, U i j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, Finset.sum_neg_distrib]

@[simp]
lemma fullQPConstraintMat_mulVec_capUpper (z : Fin n → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (i : Fin g) :
    (fullQPConstraintMat z *ᵥ flattenMat U) (.inr (.inl (.inl i))) =
      ∑ j : Fin n, U i j * z j := by
  simp only [Matrix.mulVec, dotProduct, fullQPConstraintMat_capUpper, flattenMat_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

@[simp]
lemma fullQPConstraintMat_mulVec_capLower (z : Fin n → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (i : Fin g) :
    (fullQPConstraintMat z *ᵥ flattenMat U) (.inr (.inl (.inr i))) =
      -(∑ j : Fin n, U i j * z j) := by
  simp only [Matrix.mulVec, dotProduct, fullQPConstraintMat_capLower, flattenMat_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

@[simp]
lemma fullQPConstraintMat_mulVec_boxLower (z : Fin n → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (q : Fin g × Fin n) :
    (fullQPConstraintMat z *ᵥ flattenMat U) (.inr (.inr (.inl q))) = -U q.1 q.2 := by
  simp [Matrix.mulVec, dotProduct, ite_mul]

@[simp]
lemma fullQPConstraintMat_mulVec_boxUpper (z : Fin n → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (q : Fin g × Fin n) :
    (fullQPConstraintMat z *ᵥ flattenMat U) (.inr (.inr (.inr q))) = U q.1 q.2 := by
  simp [Matrix.mulVec, dotProduct, ite_mul]

/-- Equivalence between `Optimization.IsQPFeasible` for the vectorized inequality system and
`IsFeasible z μ U`. -/
theorem isQPFeasible_fullQP_iff (z : Fin n → ℝ) (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    Optimization.IsQPFeasible (fullQPConstraintMat z) (fullQPConstraintRhs μ)
        (flattenMat U) ↔
      IsFeasible z μ U := by
  rw [Optimization.isQPFeasible_iff, isFeasible_iff, isSimplifiedFeasible_iff,
    isBoxMembership_iff]
  constructor
  · intro h
    refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ⟨?_, ?_⟩⟩
    · have h1 := h (.inl (.inl j))
      have h2 := h (.inl (.inr j))
      simp only [fullQPConstraintMat_mulVec_colSumUpper, fullQPConstraintRhs_colSumUpper,
        fullQPConstraintMat_mulVec_colSumLower, fullQPConstraintRhs_colSumLower] at h1 h2
      linarith
    · have h1 := h (.inr (.inl (.inl i)))
      have h2 := h (.inr (.inl (.inr i)))
      simp only [fullQPConstraintMat_mulVec_capUpper, fullQPConstraintRhs_capUpper,
        fullQPConstraintMat_mulVec_capLower, fullQPConstraintRhs_capLower] at h1 h2
      linarith
    · have h1 := h (.inr (.inr (.inl (i, j))))
      simp only [fullQPConstraintMat_mulVec_boxLower, fullQPConstraintRhs_boxLower] at h1
      linarith
    · have h2 := h (.inr (.inr (.inr (i, j))))
      simp only [fullQPConstraintMat_mulVec_boxUpper, fullQPConstraintRhs_boxUpper] at h2
      exact h2
  · rintro ⟨⟨hcol, hcap⟩, hbox⟩ k
    rcases k with (j | j) | (i | i) | (q | q)
    · simp [hcol j]
    · simp [hcol j]
    · simp [hcap i]
    · simp [hcap i]
    · simp [(hbox q.1 q.2).1]
    · simp [(hbox q.1 q.2).2]

/-- Preimage characterization of `feasibleSet z μ` in terms of `Optimization.qpFeasibleSet`. -/
theorem feasibleSet_eq_preimage_qpFeasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    feasibleSet z μ =
      flattenMat ⁻¹'
        Optimization.qpFeasibleSet (fullQPConstraintMat z) (fullQPConstraintRhs μ) := by
  ext U
  simp only [Set.mem_preimage, Optimization.mem_qpFeasibleSet_iff, mem_feasibleSet_iff,
    isQPFeasible_fullQP_iff]

/-- Equivalence between `Optimization.IsQPPrimalOpt` for the vectorized QP and global optimality
of `U` for `quadObj d` over `feasibleSet z μ`. -/
theorem isQPPrimalOpt_fullQP_iff (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    Optimization.IsQPPrimalOpt (fullQPHessian d) 0 (fullQPConstraintMat z)
        (fullQPConstraintRhs μ) (flattenMat U) ↔
      U ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_fullQP_iff, mem_feasibleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hopt U' hU' ↦ ?_, fun hmin v hv ↦ ?_⟩
  · have hle := hopt (flattenMat U')
      ((isQPFeasible_fullQP_iff z μ U').mpr (mem_feasibleSet_iff.mp hU'))
    change quadObj d U ≤ quadObj d U'
    simpa only [qpObj_fullQPHessian_eq_quadObj] using hle
  · have hv' : unflattenMat v ∈ feasibleSet z μ := by
      rw [mem_feasibleSet_iff, ← isQPFeasible_fullQP_iff, flattenMat_unflattenMat]
      exact hv
    have hle : quadObj d U ≤ quadObj d (unflattenMat v) := hmin hv'
    simpa only [← qpObj_fullQPHessian_eq_quadObj, flattenMat_unflattenMat] using hle

end QPBridge

/-! ### Lemma 3.1: Convexity, Compactness, and Existence of a Global Minimizer -/

section Lemma31

variable {g n : ℕ}

/-- The quadratic membership objective `quadObj d` is continuous on `Matrix (Fin g) (Fin n) ℝ`. -/
theorem continuous_quadObj (d : Matrix (Fin g) (Fin n) ℝ) : Continuous (quadObj d) := by
  have heq : quadObj d =
      fun U ↦ Optimization.qpObj (fullQPHessian d) 0 (flattenMat U) := by
    ext U
    exact (qpObj_fullQPHessian_eq_quadObj d U).symm
  rw [heq]
  exact (Optimization.continuous_qpObj (fullQPHessian d) 0).comp continuous_flattenMat

/-- The quadratic membership objective `quadObj d` is convex on `Set.univ`. -/
theorem convexOn_quadObj (d : Matrix (Fin g) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (quadObj d) := by
  refine ⟨convex_univ, fun U₁ _ U₂ _ a b ha hb hab ↦ ?_⟩
  simp only [← qpObj_fullQPHessian_eq_quadObj]
  simpa only [flattenMat_add, flattenMat_smul, smul_eq_mul] using
    (Optimization.convexOn_qpObj_of_posSemidef (posSemidef_fullQPHessian d) 0).2
      (Set.mem_univ (flattenMat U₁)) (Set.mem_univ (flattenMat U₂)) ha hb hab

/-- The membership feasible polytope `feasibleSet z μ` is convex. -/
theorem convex_feasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    Convex ℝ (feasibleSet z μ) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rw [mem_feasibleSet_iff, ← isQPFeasible_fullQP_iff, flattenMat_add, flattenMat_smul,
    flattenMat_smul]
  exact Optimization.convex_qpFeasibleSet (fullQPConstraintMat z) (fullQPConstraintRhs μ)
    ((isQPFeasible_fullQP_iff z μ U₁).mpr (mem_feasibleSet_iff.mp hU₁))
    ((isQPFeasible_fullQP_iff z μ U₂).mpr (mem_feasibleSet_iff.mp hU₂))
    ha hb hab

/-- `feasibleSet z μ` is closed in `Matrix (Fin g) (Fin n) ℝ`. -/
theorem isClosed_feasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    IsClosed (feasibleSet z μ) := by
  rw [feasibleSet_eq_preimage_qpFeasibleSet]
  exact (Optimization.isClosed_qpFeasibleSet (fullQPConstraintMat z)
    (fullQPConstraintRhs μ)).preimage continuous_flattenMat

/-- `feasibleSet z μ` is compact as a closed subset of the unit cube `[0, 1]^(g × n)`. -/
theorem isCompact_feasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    IsCompact (feasibleSet z μ) := by
  let boxVec : Set (Fin g × Fin n → ℝ) :=
    Set.pi Set.univ fun _ : Fin g × Fin n ↦ Set.Icc (0 : ℝ) 1
  have hbox_compact : IsCompact (unflattenMat '' boxVec) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_unflattenMat
  refine hbox_compact.of_isClosed_subset (isClosed_feasibleSet z μ) fun U hU ↦ ?_
  have hbox := isBoxMembership_iff.mp (isFeasible_iff.mp (mem_feasibleSet_iff.mp hU)).2
  refine ⟨flattenMat U, fun p _ ↦ ?_, unflattenMat_flattenMat U⟩
  exact ⟨(hbox p.1 p.2).1, (hbox p.1 p.2).2⟩

/-- Whenever `feasibleSet z μ` is nonempty, `quadObj d` attains its global minimum on
`feasibleSet z μ`. -/
theorem exists_isMinOn_quadObj_feasibleSet_of_nonempty (d : Matrix (Fin g) (Fin n) ℝ)
    {z : Fin n → ℝ} {μ : Fin g → ℝ} (hne : (feasibleSet z μ).Nonempty) :
    ∃ U ∈ feasibleSet z μ, IsMinOn (quadObj d) (feasibleSet z μ) U :=
  (isCompact_feasibleSet z μ).exists_isMinOn hne (continuous_quadObj d).continuousOn

/-- When `0 < g`, `μ_i > 0`, and `∑_i μ_i = ∑_j z_j`, the full box- and capacity-constrained
quadratic program has a global minimizer. -/
theorem exists_isMinOn_quadObj_feasibleSet (d : Matrix (Fin g) (Fin n) ℝ)
    {z : Fin n → ℝ} {μ : Fin g → ℝ} [NeZero g] (hμ : ∀ i, 0 < μ i)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    ∃ U ∈ feasibleSet z μ, IsMinOn (quadObj d) (feasibleSet z μ) U :=
  exists_isMinOn_quadObj_feasibleSet_of_nonempty d (feasibleSet_nonempty hμ hbal)

end Lemma31

/-! ### Lemma 3.2: Strict Convexity and Uniqueness of the Solution -/

section Lemma32

variable {g n : ℕ}

/-- If `d_{ij}^2 > 0` for all `(i, j)`, then `quadObj d` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_quadObj {d : Matrix (Fin g) (Fin n) ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) :
    StrictConvexOn ℝ Set.univ (quadObj d) := by
  refine ⟨convex_univ, fun U₁ _ U₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [← qpObj_fullQPHessian_eq_quadObj]
  simpa only [flattenMat_add, flattenMat_smul, smul_eq_mul] using
    (Optimization.strictConvexOn_qpObj_of_posDef (posDef_fullQPHessian hd) 0).2
      (Set.mem_univ (flattenMat U₁)) (Set.mem_univ (flattenMat U₂))
      (flattenMat_injective.ne hne) ha hb hab

/-- When `d_{ij}^2 > 0` for all `(i, j)`, any two global minimizers of `quadObj d` on
`feasibleSet z μ` coincide. -/
theorem eq_of_isMinOn_quadObj_feasibleSet {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) {U₁ U₂ : Matrix (Fin g) (Fin n) ℝ}
    (h₁ : U₁ ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U₁)
    (h₂ : U₂ ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U₂) :
    U₁ = U₂ := by
  have hop₁ := (isQPPrimalOpt_fullQP_iff d z μ U₁).mpr h₁
  have hop₂ := (isQPPrimalOpt_fullQP_iff d z μ U₂).mpr h₂
  exact flattenMat_injective
    (Optimization.eq_of_isQPPrimalOpt_of_posDef (posDef_fullQPHessian hd) hop₁ hop₂)

/-- When `d_{ij}^2 > 0` for all `(i, j)` and `feasibleSet z μ` is nonempty, `quadObj d` has a
unique global minimizer on `feasibleSet z μ`. -/
theorem existsUnique_isMinOn_quadObj_feasibleSet_of_nonempty
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hne : (feasibleSet z μ).Nonempty) :
    ∃! U, U ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U := by
  obtain ⟨U₀, hU₀⟩ := hne
  have hfeas : ∃ v₀, Optimization.IsQPFeasible (fullQPConstraintMat z)
      (fullQPConstraintRhs μ) v₀ :=
    ⟨flattenMat U₀, (isQPFeasible_fullQP_iff z μ U₀).mpr (mem_feasibleSet_iff.mp hU₀)⟩
  obtain ⟨v, hv, hv_uniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (posDef_fullQPHessian hd) 0 (fullQPConstraintMat z) (fullQPConstraintRhs μ) hfeas
  refine ⟨unflattenMat v, ?_, fun U' hU' ↦ ?_⟩
  · dsimp only
    rw [← isQPPrimalOpt_fullQP_iff, flattenMat_unflattenMat]
    exact hv
  · have hflat : flattenMat U' = v :=
      hv_uniq (flattenMat U') ((isQPPrimalOpt_fullQP_iff d z μ U').mpr hU')
    calc U' = unflattenMat (flattenMat U') := (unflattenMat_flattenMat U').symm
      _ = unflattenMat v := congrArg unflattenMat hflat

/-- Under `0 < g`, `d_{ij}^2 > 0`, `μ_i > 0`, and `∑_i μ_i = ∑_j z_j`, the full membership
subproblem has a unique global minimizer. -/
theorem existsUnique_isMinOn_quadObj_feasibleSet {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} {μ : Fin g → ℝ} [NeZero g] (hd : ∀ i j, 0 < (d i j) ^ 2)
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    ∃! U, U ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U :=
  existsUnique_isMinOn_quadObj_feasibleSet_of_nonempty hd (feasibleSet_nonempty hμ hbal)

end Lemma32

/-! ### Theorem 3.1: Karush–Kuhn–Tucker Conditions and Block-Coordinate Stationarity -/

section Theorem31

variable {g n : ℕ}

private lemma fullQP_transpose_mulVec_apply (z : Fin n → ℝ)
    (lam : FullQPConstraintIdx g n → ℝ) (i : Fin g) (j : Fin n) :
    ((fullQPConstraintMat z)ᵀ *ᵥ lam) (i, j) =
      (lam (.inl (.inl j)) - lam (.inl (.inr j))) +
        (lam (.inr (.inl (.inl i))) - lam (.inr (.inl (.inr i)))) * z j -
        lam (.inr (.inr (.inl (i, j)))) + lam (.inr (.inr (.inr (i, j)))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    fullQPConstraintMat_colSumUpper, fullQPConstraintMat_colSumLower,
    fullQPConstraintMat_capUpper, fullQPConstraintMat_capLower,
    fullQPConstraintMat_boxLower, fullQPConstraintMat_boxUpper]
  simp only [ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private def fullQPLamFromMultipliers (α : Fin n → ℝ) (β : Fin g → ℝ)
    (γ δ : Matrix (Fin g) (Fin n) ℝ) : FullQPConstraintIdx g n → ℝ
  | .inl (.inl j) => max (-α j) 0
  | .inl (.inr j) => max (α j) 0
  | .inr (.inl (.inl i)) => max (-β i) 0
  | .inr (.inl (.inr i)) => max (β i) 0
  | .inr (.inr (.inl p)) => γ p.1 p.2
  | .inr (.inr (.inr p)) => δ p.1 p.2

private lemma max_neg_sub_max_self (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with ht | ht
  · have h1 : max (-t) 0 = -t := max_eq_left (neg_nonneg.mpr ht)
    have h2 : max t 0 = 0 := max_eq_right ht
    rw [h1, h2, sub_zero]
  · have h1 : max (-t) 0 = 0 := max_eq_right (neg_nonpos.mpr ht)
    have h2 : max t 0 = t := max_eq_left ht
    rw [h1, h2, zero_sub]

/-- Forward bridge from canonical `Optimization.IsQPKKT` multipliers `lam` to the paper's explicit
KKT multipliers `(α, β, γ, δ)` in `IsFullQPKKT`. -/
theorem isFullQPKKT_of_isQPKKT {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} {U : Matrix (Fin g) (Fin n) ℝ} {lam : FullQPConstraintIdx g n → ℝ}
    (hkkt : Optimization.IsQPKKT (fullQPHessian d) 0 (fullQPConstraintMat z)
      (fullQPConstraintRhs μ) (flattenMat U) lam) :
    IsFullQPKKT d z μ U
      (fun j ↦ lam (.inl (.inr j)) - lam (.inl (.inl j)))
      (fun i ↦ lam (.inr (.inl (.inr i))) - lam (.inr (.inl (.inl i))))
      (Matrix.of fun i j ↦ lam (.inr (.inr (.inl (i, j)))))
      (Matrix.of fun i j ↦ lam (.inr (.inr (.inr (i, j))))) := by
  have hfeas : IsFeasible z μ U := (isQPFeasible_fullQP_iff z μ U).mp hkkt.feasible
  rcases isSimplifiedFeasible_iff.mp (isFeasible_iff.mp hfeas).1 with ⟨hcol, hcap⟩
  have hbox := isBoxMembership_iff.mp (isFeasible_iff.mp hfeas).2
  rw [isFullQPKKT_iff]
  refine ⟨fun i j ↦ ?_, hcol, hcap, hbox, fun i j ↦ ⟨?_, ?_⟩, fun i j ↦ ⟨?_, ?_⟩⟩
  · have hstat := congrArg (· (i, j)) hkkt.stationarity
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, fullQPHessian_mulVec, flattenMat_apply,
      fullQP_transpose_mulVec_apply] at hstat
    simp only [Matrix.of_apply]
    linarith
  · exact hkkt.lam_nonneg (.inr (.inr (.inl (i, j))))
  · exact hkkt.lam_nonneg (.inr (.inr (.inr (i, j))))
  · have hc := hkkt.comp_slack (.inr (.inr (.inl (i, j))))
    simp only [fullQPConstraintMat_mulVec_boxLower, fullQPConstraintRhs_boxLower,
      sub_zero, mul_neg, neg_eq_zero] at hc
    exact hc
  · have hc := hkkt.comp_slack (.inr (.inr (.inr (i, j))))
    simp only [fullQPConstraintMat_mulVec_boxUpper, fullQPConstraintRhs_boxUpper] at hc
    exact hc

/-- Backward bridge from explicit KKT multipliers `(α, β, γ, δ)` satisfying `IsFullQPKKT` to
canonical `Optimization.IsQPKKT` multipliers on `FullQPConstraintIdx g n`. -/
theorem isQPKKT_of_isFullQPKKT {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} {U : Matrix (Fin g) (Fin n) ℝ} {α : Fin n → ℝ} {β : Fin g → ℝ}
    {γ δ : Matrix (Fin g) (Fin n) ℝ} (hkkt : IsFullQPKKT d z μ U α β γ δ) :
    ∃ lam : FullQPConstraintIdx g n → ℝ,
      Optimization.IsQPKKT (fullQPHessian d) 0 (fullQPConstraintMat z)
        (fullQPConstraintRhs μ) (flattenMat U) lam := by
  rw [isFullQPKKT_iff] at hkkt
  rcases hkkt with ⟨hstat, hcol, hcap, hbox, hnn, hcomp⟩
  refine ⟨fullQPLamFromMultipliers α β γ δ, ?_⟩
  rw [Optimization.isQPKKT_iff]
  have hfeas : IsFeasible z μ U :=
    isFeasible_iff.mpr ⟨isSimplifiedFeasible_iff.mpr ⟨hcol, hcap⟩, isBoxMembership_iff.mpr hbox⟩
  refine ⟨(isQPFeasible_fullQP_iff z μ U).mpr hfeas, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rcases k with (j | j) | (i | i) | (q | q)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact (hnn q.1 q.2).1
    · exact (hnn q.1 q.2).2
  · rcases k with (j | j) | (i | i) | (q | q)
    · simp [hcol j]
    · simp [hcol j]
    · simp [hcap i]
    · simp [hcap i]
    · simp only [fullQPLamFromMultipliers, fullQPConstraintMat_mulVec_boxLower,
        fullQPConstraintRhs_boxLower, sub_zero, mul_neg, neg_eq_zero]
      exact (hcomp q.1 q.2).1
    · simp only [fullQPLamFromMultipliers, fullQPConstraintMat_mulVec_boxUpper,
        fullQPConstraintRhs_boxUpper]
      exact (hcomp q.1 q.2).2
  · ext ⟨i, j⟩
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, fullQPHessian_mulVec, flattenMat_apply,
      fullQP_transpose_mulVec_apply, fullQPLamFromMultipliers, max_neg_sub_max_self]
    have h := hstat i j
    linarith

/-- Equivalence between existence of canonical QP KKT multipliers and existence of explicit KKT
multipliers `(α, β, γ, δ)` in `IsFullQPKKT`. -/
theorem exists_isQPKKT_fullQP_iff_exists_isFullQPKKT (d : Matrix (Fin g) (Fin n) ℝ)
    (z : Fin n → ℝ) (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    (∃ lam : FullQPConstraintIdx g n → ℝ,
      Optimization.IsQPKKT (fullQPHessian d) 0 (fullQPConstraintMat z)
        (fullQPConstraintRhs μ) (flattenMat U) lam) ↔
      ∃ α β γ δ, IsFullQPKKT d z μ U α β γ δ :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, _, _, _, isFullQPKKT_of_isQPKKT h⟩,
   fun ⟨_, _, _, _, h⟩ ↦ isQPKKT_of_isFullQPKKT h⟩

/-- Any KKT tuple `(α, β, γ, δ)` satisfying `IsFullQPKKT d z μ U α β γ δ` entails primal
feasibility `IsFeasible z μ U`. -/
theorem isFeasible_of_isFullQPKKT {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} {U : Matrix (Fin g) (Fin n) ℝ} {α : Fin n → ℝ} {β : Fin g → ℝ}
    {γ δ : Matrix (Fin g) (Fin n) ℝ} (hkkt : IsFullQPKKT d z μ U α β γ δ) :
    IsFeasible z μ U := by
  rw [isFullQPKKT_iff] at hkkt
  rw [isFeasible_iff, isSimplifiedFeasible_iff, isBoxMembership_iff]
  exact ⟨⟨hkkt.2.1, hkkt.2.2.1⟩, hkkt.2.2.2.1⟩

/-- Necessary and sufficient Karush–Kuhn–Tucker optimality conditions: `U` is a global minimizer
of `quadObj d` over `feasibleSet z μ` if and only if there exist multipliers `(α, β, γ, δ)`
satisfying `IsFullQPKKT d z μ U α β γ δ`. -/
theorem isMinOn_quadObj_feasibleSet_iff_exists_isFullQPKKT (d : Matrix (Fin g) (Fin n) ℝ)
    (z : Fin n → ℝ) (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    (U ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U) ↔
      ∃ α β γ δ, IsFullQPKKT d z μ U α β γ δ := by
  rw [← isQPPrimalOpt_fullQP_iff,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT (posSemidef_fullQPHessian d),
    exists_isQPKKT_fullQP_iff_exists_isFullQPKKT]

/-- Under strictly positive cluster capacities `μ_i > 0`, joint first-order KKT stationarity
`IsJointStationary x z μ U c` holds if and only if `(U, c)` is a simultaneous block minimizer
of `fuzzyObj x 2`: `U` minimizes `quadObj (distMat x c)` over `feasibleSet z μ`, and `c`
globally minimizes `c' ↦ fuzzyObj x 2 U c'`. -/
theorem isJointStationary_iff_blockMin {d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → ℝ) (μ : Fin g → ℝ) (hμ : ∀ i, 0 < μ i)
    (U : Matrix (Fin g) (Fin n) ℝ) (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    IsJointStationary x z μ U c ↔
      (U ∈ feasibleSet z μ ∧ IsMinOn (quadObj (distMat x c)) (feasibleSet z μ) U) ∧
        IsMinOn (fun c' ↦ fuzzyObj x 2 U c') Set.univ c := by
  rw [isJointStationary_iff, ← isMinOn_quadObj_feasibleSet_iff_exists_isFullQPKKT]
  constructor
  · rintro ⟨hU, hgrad⟩
    have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (U i j) ^ 2 :=
      fun i ↦ sum_sq_pos_of_isSimplifiedFeasible (fun k ↦ ne_of_gt (hμ k))
        (isFeasible_iff.mp (mem_feasibleSet_iff.mp hU.1)).1 i
    exact ⟨hU, (isMinOn_centroid_iff_grad_zero x U hden c).mpr hgrad⟩
  · rintro ⟨hU, hc⟩
    have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (U i j) ^ 2 :=
      fun i ↦ sum_sq_pos_of_isSimplifiedFeasible (fun k ↦ ne_of_gt (hμ k))
        (isFeasible_iff.mp (mem_feasibleSet_iff.mp hU.1)).1 i
    exact ⟨hU, (isMinOn_centroid_iff_grad_zero x U hden c).mp hc⟩

end Theorem31

end Papers.arxiv_2411_07257
