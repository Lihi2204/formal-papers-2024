module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Guo, Xiushan Jiang, Weihai Zhang,
   "Model-free stochastic linear quadratic design by semidefinite programming",
   arXiv:2412.17230, https://arxiv.org/abs/2412.17230. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17230.DiscountedDARE
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Conic.SymmFrobenius

import Mathlib.Algebra.Order.Star.Real

/-!
# Dual Semidefinite Programming Formulation for Discounted SLQ Control

Model-based dual semidefinite programming (SDP) theory for discrete-time discounted stochastic
linear quadratic (SLQ) control on canonical real `Matrix` carriers, under standard Lean axioms:

1. **Schur-complement dual program (Problem 3)**: block-diagonal cost weight
   `augmentedWeightMatrix`, Schur elimination `schurElim` with completion-of-squares decomposition,
   feasibility `Problem3Feasible`, convexity (`convex_problem3Feasible`) for $r \ge 0$, and dual
   objective `dualObjective`.
2. **LMI reformulation & strict feasibility (Problem 4 & Proposition 2)**: affine LMI blocks
   `problem4Constraint1`, `problem4Constraint2`, literal feasibility `Problem4Feasible`, repaired
   strict feasibility `Problem4StrictFeasible` ($F_{22} \succ 0$), convexity, and equivalence
   `problem3Feasible_iff_problem4StrictFeasible` for $r \ge 0$.
3. **KKT certificate, optimality, & uniqueness (Theorem 2)**: Lagrangian `dualLagrangian3`, explicit
   multipliers `G₁Hat`, `G₂Hat`, `G₃Hat`, four-part KKT certificate `theorem2_kkt_certificate`
   ($r \in (0, 1]$, $M_0 \succ 0$), saddle identity `dualLagrangian3_at_hat_eq`, Loewner bound
   `problem3_loewner_le_discountedPStar`, objective bound `problem3_dualObjective_le`, and unique
   recovery `problem3_optimal_unique_PStar_LStar` of $(P^*, L^*)$.
4. **LMI optimality & controller recovery (Algorithm 1)**: Loewner bound
   `problem4_loewner_le_discountedPStar` under literal `Problem4Feasible`, optimality of $M = P^*$,
   and unique recovery `algorithm1_gain_eq_discountedLStar` under `Problem4StrictFeasible`.
5. **Source discrepancy witnesses**: genuine counterexamples for non-uniqueness of $F$ in Problem 3
   and singular optimal points $F_{22} = 0$ in literal Problem 4.

## Main declarations

- `augmentedWeightMatrix`, `schurElim`, `schurElim_isSymm`,
  `fromRows_one_transpose_mul_mul_eq_schurElim_add`, `Problem3Feasible`, `dualObjective`,
  `dualObjective_schurElim_le_trace_fromRows`, `convex_problem3Feasible`.
- `problem4Constraint1`, `problem4Constraint2`, `Problem4Feasible`, `Problem4StrictFeasible`,
  `convex_problem4Feasible`, `convex_problem4StrictFeasible`,
  `problem3Feasible_iff_problem4StrictFeasible`.
- `dualLagrangian3`, `G₁Hat`, `G₂Hat`, `G₂Hat_def`, `G₃Hat`, `G₃Hat_def`,
  `theorem2_kkt_certificate`, `dualLagrangian3_at_hat_eq`, `dualLagrangian3_at_hat_saddle`,
  `problem3_loewner_le_discountedPStar`, `problem3_dualObjective_le`,
  `problem3_eq_PStar_LStar_of_dualObjective_eq`, `problem3_optimal_unique_PStar_LStar`,
  `problem3_optimal_unique_noiseCovariance`, `problem3_strong_duality_slqCostStein`.
- `problem4_loewner_le_discountedPStar`, `problem4_trace_le`, `problem4_optimal_eq_discountedPStar`,
  `algorithm1_gain_eq_discountedLStar`.
- `problem4Feasible_singular_zero_optimal`, `problem3Feasible_optimal_ne_discountedHStar`,
  `exists_problem4_singular_optimal_and_nonunique_fin_one`.

## Source correspondence

Formalizes Section 3.2 of Guo–Jiang–Zhang (`arXiv:2412.17230`):
- Problem 3: `augmentedWeightMatrix`, `schurElim`, `Problem3Feasible`,
  `dualObjective`, `dualObjective_schurElim_le_trace_fromRows`, `convex_problem3Feasible`.
- Theorem 2: `dualLagrangian3`, `G₁Hat`, `G₂Hat`, `G₃Hat`,
  `theorem2_kkt_certificate`, `problem3_loewner_le_discountedPStar`, `problem3_dualObjective_le`,
  `problem3_optimal_unique_PStar_LStar`, `problem3_optimal_unique_noiseCovariance`,
  `problem3_strong_duality_slqCostStein`.
- Proposition 2 & Problem 4: `problem4Constraint1`, `problem4Constraint2`,
  `Problem4Feasible`, `Problem4StrictFeasible`, `problem3Feasible_iff_problem4StrictFeasible`,
  `problem4_loewner_le_discountedPStar`, `problem4_trace_le`, `problem4_optimal_eq_discountedPStar`.
- Algorithm 1: `algorithm1_gain_eq_discountedLStar`.

## Formalization notes

1. **Proposition 2 / Problem 4 missing $F_{22} \succ 0$**: The proof of Proposition 2
   (`arXiv:2412.17230v1`, Section 3.2) asserts $F_{22} \succ 0$ follows implicitly from the second
   LMI. For every valid system, $(F, M) = (\mathrm{fromBlocks}(P^*, 0, 0, 0), P^*)$ is literal
   Problem 4 feasible and optimal with $F_{22} = 0$ (`problem4Feasible_singular_zero_optimal`,
   1D witness `exists_problem4_singular_optimal_and_nonunique_fin_one`). Adding $F_{22} \succ 0$
   (`Problem4StrictFeasible`) restores equivalence (`problem3Feasible_iff_problem4StrictFeasible`)
   and unique gain recovery (`algorithm1_gain_eq_discountedLStar`).
2. **Theorem 2 non-uniqueness of $F^*$**: When $M_0 \succ 0$, optimality uniquely determines
   $(M, \mathrm{schurElim}(F), -F_{22}^{-1} F_{12}^\top) = (P^*, P^*, L^*)$, while $F$ is not
   unique whenever $m$ is nonempty (`problem3Feasible_optimal_ne_discountedHStar`).
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2412_17230

/-! ### Private matrix block, symmetry, and Stein helpers -/

section PrivateHelpers

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective (by
    simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
   fun h ↦ by simp [h]⟩

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma smul_transpose_mul_smul {n m : Type*} [Fintype n] (c : ℝ)
    (X : Matrix n m ℝ) (P : Matrix n n ℝ) {k : Type*} (Y : Matrix n k ℝ) :
    (c • X)ᵀ * P * (c • Y) = (c * c) • (Xᵀ * P * Y) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma toBlocks₂₁_eq_transpose_of_isSymm {n m : Type*} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) : F.toBlocks₂₁ = F.toBlocks₁₂ᵀ := by
  ext i j; exact congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inr i) (Sum.inl j)) hF.eq.symm

private lemma toBlocks₁₁_isSymm {n m : Type*} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) : F.toBlocks₁₁.IsSymm := by
  ext i j; exact congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inl i) (Sum.inl j)) hF.eq

private lemma toBlocks₂₂_isSymm {n m : Type*} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) : F.toBlocks₂₂.IsSymm := by
  ext i j; exact congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inr i) (Sum.inr j)) hF.eq

private lemma fromBlocks_of_isSymm {n m : Type*} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) :
    F = Matrix.fromBlocks F.toBlocks₁₁ F.toBlocks₁₂ F.toBlocks₁₂ᵀ F.toBlocks₂₂ := by
  rw [← toBlocks₂₁_eq_transpose_of_isSymm hF, Matrix.fromBlocks_toBlocks]

private lemma fromBlocks_sub {n m l p : Type*} (A₁ A₂ : Matrix n l ℝ) (B₁ B₂ : Matrix n m ℝ)
    (C₁ C₂ : Matrix p l ℝ) (D₁ D₂ : Matrix p m ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (_ | _) (_ | _) <;> rfl

private lemma posDef_one_sub_smul_add_smul {m : Type*} {F₁ F₂ : Matrix m m ℝ}
    (h₁ : F₁.PosDef) (h₂ : F₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • F₁ + b • F₂).PosDef := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · obtain rfl : b = 1 := by linarith
    simpa using h₂
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · obtain rfl : a = 1 := by linarith
      simpa using h₁
    · exact (h₁.smul ha0).add (h₂.smul hb0)

private lemma fromCols_mul_fromRows_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    Matrix.fromCols A B * Matrix.fromRows 1 L = A + B * L := by
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one]

private lemma conj_fromCols_fromRows_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) (L : Matrix m n ℝ) :
    (Matrix.fromRows 1 L)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
        Matrix.fromRows 1 L = (A + B * L)ᵀ * P * (A + B * L) := by
  have h1 := fromCols_mul_fromRows_one A B L
  have h2 : (Matrix.fromRows 1 L)ᵀ * (Matrix.fromCols A B)ᵀ = (A + B * L)ᵀ := by
    rw [← h1, Matrix.transpose_mul]
  calc (Matrix.fromRows 1 L)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
        Matrix.fromRows 1 L
    _ = ((Matrix.fromRows 1 L)ᵀ * (Matrix.fromCols A B)ᵀ) * P *
          (Matrix.fromCols A B * Matrix.fromRows 1 L) := by simp only [Matrix.mul_assoc]
    _ = (A + B * L)ᵀ * P * (A + B * L) := by rw [h1, h2]

private lemma fromRows_one_transpose_mul_fromBlocks_topLeft {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] (M : Matrix n n ℝ) (L : Matrix m n ℝ) :
    (Matrix.fromRows (1 : Matrix n n ℝ) L)ᵀ * Matrix.fromBlocks M (0 : Matrix n m ℝ) 0 0 *
      Matrix.fromRows 1 L = M := by
  rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private lemma posSemidef_sub_from_sum_eq_zero {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : A + B = 0) : A = 0 ∧ B = 0 := by
  have hA0 : A = 0 := le_antisymm
    (Matrix.le_iff.mpr (by simpa [eq_neg_of_add_eq_zero_left hsum] using hB)) hA.nonneg
  exact ⟨hA0, by rwa [hA0, zero_add] at hsum⟩

private lemma fromRows_neg_transpose_one_mul {n m : Type*} [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) (S : Matrix m m ℝ) :
    Matrix.fromRows (-Lᵀ) (1 : Matrix m m ℝ) * S * (Matrix.fromRows (-Lᵀ) 1)ᵀ =
      Matrix.fromBlocks (Lᵀ * S * L) (-Lᵀ * S) (-S * L) S := by
  rw [Matrix.transpose_fromRows, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private lemma posSemidef_iff_neg_le_zero {ι : Type*} (Z : Matrix ι ι ℝ) :
    Z.PosSemidef ↔ -Z ≤ 0 := by rw [Matrix.le_iff, zero_sub, neg_neg]

end PrivateHelpers

/-! ### Augmented weight matrix, Schur elimination, and Problem 3 feasibility -/

section Problem3

variable {n m : Type*}

/-- Block-diagonal state-control cost weight matrix `W = Matrix.fromBlocks Q 0 0 R`. -/
@[expose] def augmentedWeightMatrix (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks Q 0 0 R

/-- Definitional formula for `augmentedWeightMatrix`. -/
theorem augmentedWeightMatrix_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    augmentedWeightMatrix Q R = Matrix.fromBlocks Q 0 0 R := rfl

/-- Entrywise evaluation of `augmentedWeightMatrix`. -/
@[simp, grind =] lemma augmentedWeightMatrix_apply (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (i j : n ⊕ m) : augmentedWeightMatrix Q R i j = Matrix.fromBlocks Q 0 0 R i j := rfl

/-- Symmetry of `augmentedWeightMatrix Q R` when `Q` and `R` are symmetric. -/
theorem augmentedWeightMatrix_isSymm {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) : (augmentedWeightMatrix Q R).IsSymm := by
  rw [augmentedWeightMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hQ.eq, hR.eq]
  simp only [Matrix.transpose_zero]

/-- Positive semidefiniteness of `augmentedWeightMatrix Q R` when `Q.PosSemidef` and
`R.PosSemidef`. -/
theorem augmentedWeightMatrix_posSemidef [Finite n] [Finite m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (augmentedWeightMatrix Q R).PosSemidef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have hsymm : (augmentedWeightMatrix Q R).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (augmentedWeightMatrix_isSymm hQ.isHermitian.isSymm hR.isHermitian.isSymm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  rw [augmentedWeightMatrix_def]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, star_trivial]
  exact add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg _)

/-- Conjugation of `augmentedWeightMatrix Q R` by `Matrix.fromRows 1 L` equals `Q + Lᵀ * R * L`.
-/
theorem fromRows_one_transpose_mul_augmentedWeightMatrix [Fintype n] [DecidableEq n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (L : Matrix m n ℝ) :
    (Matrix.fromRows 1 L)ᵀ * augmentedWeightMatrix Q R * Matrix.fromRows 1 L = Q + Lᵀ * R * L := by
  rw [augmentedWeightMatrix_def, Matrix.transpose_fromRows, Matrix.transpose_one,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]

/-- Schur complement `F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ`. -/
@[expose] noncomputable def schurElim [Fintype m] [DecidableEq m] (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    Matrix n n ℝ := F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ

/-- Definitional formula for `schurElim`. -/
theorem schurElim_def [Fintype m] [DecidableEq m] (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    schurElim F = F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ := rfl

/-- Entrywise evaluation of `schurElim`. -/
@[simp, grind =] lemma schurElim_apply [Fintype m] [DecidableEq m] (F : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (i j : n) :
    schurElim F i j = (F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) i j := rfl

/-- Symmetry of `schurElim F` when `F` is symmetric. -/
theorem schurElim_isSymm [Fintype m] [DecidableEq m] {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) : (schurElim F).IsSymm := by
  rw [schurElim_def]; refine (toBlocks₁₁_isSymm hF).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (toBlocks₂₂_isSymm hF).inv.eq, Matrix.mul_assoc]

/-- **Completion-of-squares identity for Schur elimination**: when `F.IsSymm` and
`F.toBlocks₂₂.PosDef`, `(Matrix.fromRows 1 L)ᵀ * F * Matrix.fromRows 1 L` decomposes as
`schurElim F + (L + F₂₂⁻¹ * F₁₂ᵀ)ᵀ * F₂₂ * (L + F₂₂⁻¹ * F₁₂ᵀ)`. -/
theorem fromRows_one_transpose_mul_mul_eq_schurElim_add [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef) (L : Matrix m n ℝ) :
    (Matrix.fromRows 1 L)ᵀ * F * Matrix.fromRows 1 L =
      schurElim F + (L + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ)ᵀ * F.toBlocks₂₂ *
        (L + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) := by
  let F₁₁ := F.toBlocks₁₁; let F₁₂ := F.toBlocks₁₂; let F₂₂ := F.toBlocks₂₂
  let K := F₂₂⁻¹ * F₁₂ᵀ
  have hdet : IsUnit F₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hF22.isUnit
  have hF22K : F₂₂ * K = F₁₂ᵀ := by
    dsimp only [K]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hKTF22 : Kᵀ * F₂₂ = F₁₂ := by
    dsimp only [K]; rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      (toBlocks₂₂_isSymm hF).inv.eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  have hlhs : (Matrix.fromRows 1 L)ᵀ * F * Matrix.fromRows 1 L =
      F₁₁ + F₁₂ * L + Lᵀ * F₁₂ᵀ + Lᵀ * F₂₂ * L := by
    conv_lhs => rw [fromBlocks_of_isSymm hF]
    rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]; abel
  have hLK : (L + K)ᵀ * F₂₂ * (L + K) = Lᵀ * F₂₂ * L + F₁₂ * L + Lᵀ * F₁₂ᵀ + F₁₂ * K := by
    rw [Matrix.transpose_add, Matrix.add_mul, hKTF22, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_assoc (Lᵀ) F₂₂ K, hF22K]; abel
  rw [hlhs, schurElim_def, show F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = K from rfl, hLK,
    Matrix.mul_assoc F₁₂ (F₂₂⁻¹) (F₁₂ᵀ), show F₂₂⁻¹ * F₁₂ᵀ = K from rfl]; abel

/-- Congruence of a symmetric matrix `F` with `F.toBlocks₂₂.PosDef` by `Matrix.fromRows 1 L`
dominates `schurElim F` in the Loewner order. -/
theorem posSemidef_fromRows_one_transpose_mul_sub_schurElim [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef) (L : Matrix m n ℝ) :
    ((Matrix.fromRows 1 L)ᵀ * F * Matrix.fromRows 1 L - schurElim F).PosSemidef := by
  rw [fromRows_one_transpose_mul_mul_eq_schurElim_add hF hF22 L, add_sub_cancel_left]
  exact posSemidef_transpose_mul_mul _ hF22.posSemidef

/-- Evaluating `(Matrix.fromRows 1 L)ᵀ * F * Matrix.fromRows 1 L` at
`L = -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ` recovers `schurElim F`. -/
theorem schurElim_eq_fromRows_one_gain [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef) :
    (Matrix.fromRows 1 (-F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ))ᵀ * F *
        Matrix.fromRows 1 (-F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) = schurElim F := by
  rw [fromRows_one_transpose_mul_mul_eq_schurElim_add hF hF22, Matrix.neg_mul, neg_add_cancel,
    Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- Feasibility predicate for the Schur-complement dual SDP of the discounted SLQ problem. -/
@[expose] def Problem3Feasible [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) : Prop :=
  F.IsSymm ∧ M.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
    (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
      augmentedWeightMatrix Q R).PosSemidef ∧ (schurElim F - M).PosSemidef

/-- Definitional unfolding of `Problem3Feasible`. -/
theorem problem3Feasible_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Problem3Feasible A B Q R r F M = (F.IsSymm ∧ M.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
      (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R).PosSemidef ∧ (schurElim F - M).PosSemidef) := rfl

/-- Characterization of `Problem3Feasible`. -/
@[simp, grind =] lemma problem3Feasible_iff [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem3Feasible A B Q R r F M ↔ F.IsSymm ∧ M.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
      (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R).PosSemidef ∧ (schurElim F - M).PosSemidef := Iff.rfl

/-- Dual SDP linear objective `tr(M₀ * M)`. -/
@[expose] def dualObjective [Fintype n] (M₀ M : Matrix n n ℝ) : ℝ := (M₀ * M).trace

/-- Definitional formula for `dualObjective`. -/
theorem dualObjective_def [Fintype n] (M₀ M : Matrix n n ℝ) :
    dualObjective M₀ M = (M₀ * M).trace := rfl

/-- Dual function evaluation `inf_L tr(M₀ * L̄ᵀ F L̄) = tr(M₀ * schurElim F)` for
`M₀.PosSemidef`, `F.IsSymm`, and `F.toBlocks₂₂.PosDef`. -/
theorem dualObjective_schurElim_le_trace_fromRows [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {M₀ : Matrix n n ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM₀ : M₀.PosSemidef) (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef) :
    (∀ L : Matrix m n ℝ, dualObjective M₀ (schurElim F) ≤
      (M₀ * ((Matrix.fromRows 1 L)ᵀ * F * Matrix.fromRows 1 L)).trace) ∧
      (M₀ * ((Matrix.fromRows 1 (-F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ))ᵀ * F *
        Matrix.fromRows 1 (-F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ))).trace =
        dualObjective M₀ (schurElim F) := by
  refine ⟨fun L ↦ ?_, by rw [schurElim_eq_fromRows_one_gain hF hF22, dualObjective_def]⟩
  have htr := hM₀.trace_mul_nonneg (posSemidef_fromRows_one_transpose_mul_sub_schurElim hF hF22 L)
  rw [Matrix.mul_sub, Matrix.trace_sub] at htr; rw [dualObjective_def]; linarith

end Problem3

/-! ### LMI reformulation, strict feasibility, and convexity -/

section Problem4

variable {n m : Type*}

/-- First block-matrix inequality of the dual SDP LMI formulation. -/
@[expose] noncomputable def problem4Constraint1 [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix ((n ⊕ m) ⊕ m) ((n ⊕ m) ⊕ m) ℝ :=
  Matrix.fromBlocks
    (r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
      augmentedWeightMatrix Q R)
    (√r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₂))
    (√r • (F.toBlocks₁₂ᵀ * Matrix.fromCols A B)) F.toBlocks₂₂

/-- Definitional formula for `problem4Constraint1`. -/
theorem problem4Constraint1_def [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    problem4Constraint1 A B Q R r F = Matrix.fromBlocks
      (r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R)
      (√r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₂))
      (√r • (F.toBlocks₁₂ᵀ * Matrix.fromCols A B)) F.toBlocks₂₂ := rfl

/-- Affinity of `problem4Constraint1` under affine combinations `a • F₁ + b • F₂` (`a + b = 1`).
-/
theorem problem4Constraint1_affine [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (F₁ F₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ) {a b : ℝ} (hab : a + b = 1) :
    problem4Constraint1 A B Q R r (a • F₁ + b • F₂) =
      a • problem4Constraint1 A B Q R r F₁ + b • problem4Constraint1 A B Q R r F₂ := by
  let AB := Matrix.fromCols A B
  rw [problem4Constraint1_def, problem4Constraint1_def, problem4Constraint1_def,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  congr 1
  · change r • (ABᵀ * (a • F₁.toBlocks₁₁ + b • F₂.toBlocks₁₁) * AB) - (a • F₁ + b • F₂) +
        augmentedWeightMatrix Q R =
      a • (r • (ABᵀ * F₁.toBlocks₁₁ * AB) - F₁ + augmentedWeightMatrix Q R) +
        b • (r • (ABᵀ * F₂.toBlocks₁₁ * AB) - F₂ + augmentedWeightMatrix Q R)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add, smul_smul, smul_smul, mul_comm r a, mul_comm r b, ← smul_smul,
      ← smul_smul, smul_add, smul_add, smul_sub, smul_sub]
    conv_lhs => rw [show augmentedWeightMatrix Q R =
      a • augmentedWeightMatrix Q R + b • augmentedWeightMatrix Q R by
      rw [← add_smul, hab, one_smul]]
    abel
  · change √r • (ABᵀ * (a • F₁.toBlocks₁₂ + b • F₂.toBlocks₁₂)) =
      a • (√r • (ABᵀ * F₁.toBlocks₁₂)) + b • (√r • (ABᵀ * F₂.toBlocks₁₂))
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, mul_comm a (√r), mul_comm b (√r)]
  · change √r • ((a • F₁.toBlocks₁₂ + b • F₂.toBlocks₁₂)ᵀ * AB) =
      a • (√r • (F₁.toBlocks₁₂ᵀ * AB)) + b • (√r • (F₂.toBlocks₁₂ᵀ * AB))
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm a (√r), mul_comm b (√r)]

/-- Second block-matrix inequality of the dual SDP LMI formulation. -/
@[expose] def problem4Constraint2 (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (F.toBlocks₁₁ - M) F.toBlocks₁₂ F.toBlocks₁₂ᵀ F.toBlocks₂₂

/-- Definitional formula for `problem4Constraint2`. -/
theorem problem4Constraint2_def (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    problem4Constraint2 F M =
      Matrix.fromBlocks (F.toBlocks₁₁ - M) F.toBlocks₁₂ F.toBlocks₁₂ᵀ F.toBlocks₂₂ := rfl

/-- Linearity of `problem4Constraint2` in `(F, M)`. -/
theorem problem4Constraint2_linear (F₁ F₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M₁ M₂ : Matrix n n ℝ)
    (a b : ℝ) :
    problem4Constraint2 (a • F₁ + b • F₂) (a • M₁ + b • M₂) =
      a • problem4Constraint2 F₁ M₁ + b • problem4Constraint2 F₂ M₂ := by
  ext (i | i) (j | j) <;>
    simp [problem4Constraint2_def, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  ring

/-- Feasibility predicate for the literal LMI SDP without explicit `F.toBlocks₂₂.PosDef`. -/
@[expose] def Problem4Feasible [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) : Prop :=
  F.IsSymm ∧ M.IsSymm ∧
    (problem4Constraint1 A B Q R r F).PosSemidef ∧ (problem4Constraint2 F M).PosSemidef

/-- Definitional unfolding of `Problem4Feasible`. -/
theorem problem4Feasible_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Problem4Feasible A B Q R r F M = (F.IsSymm ∧ M.IsSymm ∧
      (problem4Constraint1 A B Q R r F).PosSemidef ∧ (problem4Constraint2 F M).PosSemidef) := rfl

/-- Characterization of `Problem4Feasible`. -/
@[simp, grind =] lemma problem4Feasible_iff [Fintype n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem4Feasible A B Q R r F M ↔ F.IsSymm ∧ M.IsSymm ∧
      (problem4Constraint1 A B Q R r F).PosSemidef ∧ (problem4Constraint2 F M).PosSemidef := Iff.rfl

/-- Repaired strict feasibility predicate for the LMI SDP, adding `F.toBlocks₂₂.PosDef`. -/
@[expose] def Problem4StrictFeasible [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) : Prop :=
  Problem4Feasible A B Q R r F M ∧ F.toBlocks₂₂.PosDef

/-- Definitional unfolding of `Problem4StrictFeasible`. -/
theorem problem4StrictFeasible_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Problem4StrictFeasible A B Q R r F M =
      (Problem4Feasible A B Q R r F M ∧ F.toBlocks₂₂.PosDef) := rfl

/-- Characterization of `Problem4StrictFeasible`. -/
@[simp, grind =] lemma problem4StrictFeasible_iff [Fintype n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem4StrictFeasible A B Q R r F M ↔
      Problem4Feasible A B Q R r F M ∧ F.toBlocks₂₂.PosDef := Iff.rfl

/-- Every strictly feasible LMI SDP point is feasible in the literal LMI SDP. -/
theorem Problem4StrictFeasible.problem4Feasible [Fintype n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (h : Problem4StrictFeasible A B Q R r F M) : Problem4Feasible A B Q R r F M := h.1

/-- Convexity of the literal LMI SDP feasible set. -/
theorem convex_problem4Feasible [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    Convex ℝ {p : Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix n n ℝ |
      Problem4Feasible A B Q R r p.1 p.2} := by
  rintro ⟨F₁, M₁⟩ ⟨hF₁s, hM₁s, hC₁₁, hC₁₂⟩ ⟨F₂, M₂⟩ ⟨hF₂s, hM₂s, hC₂₁, hC₂₂⟩ a b ha hb hab
  refine ⟨(hF₁s.smul a).add (hF₂s.smul b), (hM₁s.smul a).add (hM₂s.smul b), ?_, ?_⟩
  · change (problem4Constraint1 A B Q R r (a • F₁ + b • F₂)).PosSemidef
    rw [problem4Constraint1_affine A B Q R r F₁ F₂ hab]; exact (hC₁₁.smul ha).add (hC₂₁.smul hb)
  · change (problem4Constraint2 (a • F₁ + b • F₂) (a • M₁ + b • M₂)).PosSemidef
    rw [problem4Constraint2_linear]; exact (hC₁₂.smul ha).add (hC₂₂.smul hb)

/-- Convexity of the strictly feasible LMI SDP set (`F.toBlocks₂₂.PosDef`). -/
theorem convex_problem4StrictFeasible [Fintype n] [Finite m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    Convex ℝ {p : Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix n n ℝ |
      Problem4StrictFeasible A B Q R r p.1 p.2} := by
  have := Fintype.ofFinite m
  rintro ⟨F₁, M₁⟩ ⟨h₁, hF₁₂₂⟩ ⟨F₂, M₂⟩ ⟨h₂, hF₂₂₂⟩ a b ha hb hab
  exact ⟨convex_problem4Feasible A B Q R r h₁ h₂ ha hb hab,
    posDef_one_sub_smul_add_smul hF₁₂₂ hF₂₂₂ ha hb hab⟩

private lemma problem4Constraint1_posSemidef_iff [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} (hr : 0 ≤ r) {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF22 : F.toBlocks₂₂.PosDef) :
    (problem4Constraint1 A B Q R r F).PosSemidef ↔
      (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R).PosSemidef := by
  let X := r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
    augmentedWeightMatrix Q R
  let Y := √r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₂)
  have hYt : Yᵀ = √r • (F.toBlocks₁₂ᵀ * Matrix.fromCols A B) := by
    dsimp only [Y]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hYY : (-Y) * F.toBlocks₂₂⁻¹ * (-Y)ᵀ =
      r • ((Matrix.fromCols A B)ᵀ * (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) *
        Matrix.fromCols A B) := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; dsimp only [Y]
    rw [hYt, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hr]
    simp only [Matrix.mul_assoc]
  have heq : -X + (-Y) * F.toBlocks₂₂⁻¹ * (-Y)ᵀ =
      -(r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R) := by
    rw [hYY, schurElim_def]; dsimp only [X]; rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel
  rw [problem4Constraint1_def, ← hYt, posSemidef_iff_neg_le_zero, Matrix.fromBlocks_neg,
    ← Matrix.transpose_neg, Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-X) (-Y) hF22, heq,
    ← posSemidef_iff_neg_le_zero]

private lemma problem4Constraint2_posSemidef_iff [Finite n] [Fintype m] [DecidableEq m]
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} (hF22 : F.toBlocks₂₂.PosDef) :
    (problem4Constraint2 F M).PosSemidef ↔ (schurElim F - M).PosSemidef := by
  rw [posSemidef_iff_neg_le_zero, problem4Constraint2_def, Matrix.fromBlocks_neg,
    ← Matrix.transpose_neg,
    Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-(F.toBlocks₁₁ - M)) (-F.toBlocks₁₂) hF22]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [show -(F.toBlocks₁₁ - M) + F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ =
      -(schurElim F - M) from by rw [schurElim_def]; abel, ← posSemidef_iff_neg_le_zero]

/-- **Exact equivalence between Schur-complement and strict LMI feasibility**: for `0 ≤ r`,
`Problem3Feasible A B Q R r F M ↔ Problem4StrictFeasible A B Q R r F M`. -/
theorem problem3Feasible_iff_problem4StrictFeasible [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} (hr : 0 ≤ r) {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem3Feasible A B Q R r F M ↔ Problem4StrictFeasible A B Q R r F M := by
  rw [problem3Feasible_iff, problem4StrictFeasible_iff, problem4Feasible_iff]
  exact ⟨fun ⟨hFs, hMs, hF22, h1, h2⟩ ↦
      ⟨⟨hFs, hMs, (problem4Constraint1_posSemidef_iff hr hF22).mpr h1,
        (problem4Constraint2_posSemidef_iff hF22).mpr h2⟩, hF22⟩,
    fun ⟨⟨hFs, hMs, h1, h2⟩, hF22⟩ ↦
      ⟨hFs, hMs, hF22, (problem4Constraint1_posSemidef_iff hr hF22).mp h1,
        (problem4Constraint2_posSemidef_iff hF22).mp h2⟩⟩

/-- Convexity of the Schur-complement dual SDP feasible set whenever `0 ≤ r`. -/
theorem convex_problem3Feasible [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ {p : Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix n n ℝ |
      Problem3Feasible A B Q R r p.1 p.2} := by
  rw [show {p : Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix n n ℝ | Problem3Feasible A B Q R r p.1 p.2} =
      {p | Problem4StrictFeasible A B Q R r p.1 p.2} from by
    ext ⟨F, M⟩; exact problem3Feasible_iff_problem4StrictFeasible hr]
  exact convex_problem4StrictFeasible A B Q R r

end Problem4

/-! ### KKT certificate, global optimality, and unique recovery of `(P*, L*)` -/

section Theorem2KKT

/-- Lagrangian of the Schur-complement dual SDP with dual multipliers `G₁`, `G₂`, and `G₃`. -/
@[expose] noncomputable def dualLagrangian3 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (M₀ : Matrix n n ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (M : Matrix n n ℝ) (G₁ : Matrix (n ⊕ m) (n ⊕ m) ℝ) (G₂ : Matrix m m ℝ)
    (G₃ : Matrix n n ℝ) : ℝ :=
  -(M₀ * M).trace - (G₁ * (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
    augmentedWeightMatrix Q R)).trace - (G₂ * F.toBlocks₂₂).trace - (G₃ * (schurElim F - M)).trace

/-- Definitional formula for `dualLagrangian3`. -/
theorem dualLagrangian3_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (M₀ : Matrix n n ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (M : Matrix n n ℝ) (G₁ : Matrix (n ⊕ m) (n ⊕ m) ℝ) (G₂ : Matrix m m ℝ)
    (G₃ : Matrix n n ℝ) :
    dualLagrangian3 M₀ A B Q R r F M G₁ G₂ G₃ = -(M₀ * M).trace -
      (G₁ * (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R)).trace -
      (G₂ * F.toBlocks₂₂).trace - (G₃ * (schurElim F - M)).trace := rfl

/-- Explicit first KKT multiplier `G₁Hat` for the Schur-complement dual SDP, given by
`(fromRows 1 L*) * steinSeries (√r • (A + B * L*))ᵀ M₀ * (fromRows 1 L*)ᵀ`. -/
@[expose] noncomputable def G₁Hat {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (M₀ : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  let Lstar := discountedLStar A B Q R r
  Matrix.fromRows 1 Lstar * Matrix.steinSeries (√r • (A + B * Lstar))ᵀ M₀ *
    (Matrix.fromRows 1 Lstar)ᵀ

/-- Definitional formula for `G₁Hat`. -/
theorem G₁Hat_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (M₀ : Matrix n n ℝ) :
    G₁Hat A B Q R r M₀ = Matrix.fromRows 1 (discountedLStar A B Q R r) *
      Matrix.steinSeries (√r • (A + B * discountedLStar A B Q R r))ᵀ M₀ *
      (Matrix.fromRows 1 (discountedLStar A B Q R r))ᵀ := rfl

/-- Explicit second KKT multiplier `G₂Hat = 0` associated with `F.toBlocks₂₂`. -/
@[expose] def G₂Hat {m : Type*} : Matrix m m ℝ := 0

/-- Definitional formula for `G₂Hat`. -/
theorem G₂Hat_def {m : Type*} : (G₂Hat : Matrix m m ℝ) = 0 := rfl

/-- Explicit third KKT multiplier `G₃Hat = M₀`. -/
@[expose] def G₃Hat {n : Type*} (M₀ : Matrix n n ℝ) : Matrix n n ℝ := M₀

/-- Definitional formula for `G₃Hat`. -/
theorem G₃Hat_def {n : Type*} (M₀ : Matrix n n ℝ) : G₃Hat M₀ = M₀ := rfl

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma G₁Hat_toBlocks₁₁ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (r : ℝ) (M₀ : Matrix n n ℝ) :
    (G₁Hat A B Q R r M₀).toBlocks₁₁ =
      Matrix.steinSeries (√r • (A + B * discountedLStar A B Q R r))ᵀ M₀ := by
  rw [G₁Hat_def, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_one, Matrix.toBlocks_fromBlocks₁₁]

private lemma steinLinearMap_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) :
    let Lstar := discountedLStar A B Q R r
    Matrix.steinLinearMap (√r • (A + B * Lstar)) (discountedPStar A B Q R r) =
      Q + Lstarᵀ * R * Lstar := by
  intro Lstar
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm : (discountedPStar A B Q R r).IsSymm := hP_psd.isHermitian.isSymm
  have hH_symm := discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm
  have hH22 := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar
  have hH_schur : schurElim (discountedHStar A B Q R r) = discountedPStar A B Q R r := by
    rw [schurElim_def]; exact discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc
  have hJ_H_J : Jᵀ * discountedHStar A B Q R r * J = discountedPStar A B Q R r := by
    rw [show J = Matrix.fromRows 1 (-(discountedHStar A B Q R r).toBlocks₂₂⁻¹ *
        (discountedHStar A B Q R r).toBlocks₁₂ᵀ) from by
      dsimp only [J]; rw [← discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm]]
    rw [schurElim_eq_fromRows_one_gain hH_symm hH22, hH_schur]
  have hbell := congrArg (fun X ↦ Jᵀ * X * J) (discountedHStar_bellman_eq_zero A B Q R r)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_zero,
    Matrix.zero_mul, ← augmentedWeightMatrix_def,
    fromRows_one_transpose_mul_augmentedWeightMatrix Q R Lstar, hJ_H_J,
    Matrix.mul_smul, Matrix.smul_mul, conj_fromCols_fromRows_one,
    ← show (√r • (A + B * Lstar))ᵀ * discountedPStar A B Q R r * (√r • (A + B * Lstar)) =
      r • ((A + B * Lstar)ᵀ * discountedPStar A B Q R r * (A + B * Lstar)) by
      rw [smul_transpose_mul_smul, Real.mul_self_sqrt hr.1.le]] at hbell
  have hneg := congrArg (-·) hbell
  rw [neg_zero] at hneg; rw [Matrix.steinLinearMap_apply]
  exact eq_of_sub_eq_zero (by rw [← hneg]; abel)

private lemma G₁Hat_posSemidef {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) : (G₁Hat A B Q R r M₀).PosSemidef := by
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  rw [show discountedGain A B R r (discountedPStar A B Q R r) =
    discountedLStar A B Q R r from (discountedLStar_def A B Q R r).symm,
    isDiscountAdmissibleGain_iff] at hL_stab
  rw [G₁Hat_def]
  simpa only [Matrix.transpose_transpose] using posSemidef_transpose_mul_mul
    (Matrix.fromRows (1 : Matrix n n ℝ) (discountedLStar A B Q R r))ᵀ
    (hL_stab.transpose.posSemidef_steinSeries hM₀)

private lemma G₁Hat_toBlocks₁₁_posDef {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosDef) : (G₁Hat A B Q R r M₀).toBlocks₁₁.PosDef := by
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  rw [show discountedGain A B R r (discountedPStar A B Q R r) =
    discountedLStar A B Q R r from (discountedLStar_def A B Q R r).symm,
    isDiscountAdmissibleGain_iff] at hL_stab
  rw [G₁Hat_toBlocks₁₁]; exact hL_stab.transpose.posDef_steinSeries hM₀

/-- `(discountedHStar A B Q R r, discountedPStar A B Q R r)` is feasible for Problem 3 whenever
`r ∈ (0, 1]`, `Q.PosSemidef`, `R.PosDef`, `IsStabilizable A B`, and `IsDetectable A (CFC.sqrt Q)`.
-/
theorem problem3Feasible_discountedHStar_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (_hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    Problem3Feasible A B Q R r (discountedHStar A B Q R r) (discountedPStar A B Q R r) := by
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm : (discountedPStar A B Q R r).IsSymm := hP_psd.isHermitian.isSymm
  have hschur : schurElim (discountedHStar A B Q R r) = discountedPStar A B Q R r := by
    rw [schurElim_def]; exact discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc
  refine problem3Feasible_iff.mpr
    ⟨discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm, hP_symm,
      discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd, ?_, ?_⟩
  · rw [hschur, augmentedWeightMatrix_def, discountedHStar_bellman_eq_zero]
    exact Matrix.PosSemidef.zero
  · rw [hschur, sub_self]; exact Matrix.PosSemidef.zero

/-- **Full KKT certificate for the Schur-complement dual SDP**: for every `r ∈ (0, 1]` and
`M₀.PosDef`, `(H*, P*)` with `(G₁Hat, G₂Hat, G₃Hat)` satisfies all four KKT conditions. -/
theorem theorem2_kkt_certificate {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosDef) :
    let Fhat := discountedHStar A B Q R r; let Mhat := discountedPStar A B Q R r
    let G₁ := G₁Hat A B Q R r M₀; let G₂ : Matrix m m ℝ := G₂Hat; let G₃ := G₃Hat M₀
    let E₁ : Matrix (n ⊕ m) n ℝ := Matrix.fromRows 1 0
    let E₂ : Matrix (n ⊕ m) m ℝ := Matrix.fromRows 0 1
    let AB := Matrix.fromCols A B
    Problem3Feasible A B Q R r Fhat Mhat ∧
      (G₁.PosSemidef ∧ G₁.toBlocks₁₁.PosDef ∧ G₂.PosSemidef ∧ G₃.PosSemidef) ∧
      ((G₁ * (r • (ABᵀ * schurElim Fhat * AB) - Fhat + augmentedWeightMatrix Q R)).trace = 0 ∧
        (G₂ * Fhat.toBlocks₂₂).trace = 0 ∧
        (G₃ * (schurElim Fhat - Mhat)).trace = 0) ∧
      (-M₀ᵀ + G₃ᵀ = 0 ∧
        -G₃ - r • (AB * G₁ * ABᵀ) + E₁ᵀ * G₁ * E₁ = 0 ∧
        (2 : ℝ) • (r • (AB * G₁ * ABᵀ) * Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹) +
            (2 : ℝ) • (G₃ * Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹) +
            (2 : ℝ) • (E₁ᵀ * G₁ * E₂) = 0 ∧
        E₂ᵀ * G₁ * E₂ - Fhat.toBlocks₂₂⁻¹ *
            (Fhat.toBlocks₁₂ᵀ * G₃ * Fhat.toBlocks₁₂ +
              Fhat.toBlocks₁₂ᵀ * (r • (AB * G₁ * ABᵀ)) * Fhat.toBlocks₁₂) *
            Fhat.toBlocks₂₂⁻¹ = 0) := by
  intro Fhat Mhat G₁ G₂ G₃ E₁ E₂ AB
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  have hP_symm : Mhat.IsSymm := hP_psd.isHermitian.isSymm
  have hH_symm : Fhat.IsSymm :=
    discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm
  have hschur : schurElim Fhat = Mhat := by
    rw [schurElim_def]; exact discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc
  have hbell : r • (ABᵀ * schurElim Fhat * AB) - Fhat + augmentedWeightMatrix Q R = 0 := by
    rw [hschur, augmentedWeightMatrix_def]; exact discountedHStar_bellman_eq_zero A B Q R r
  let Lstar := discountedLStar A B Q R r; let Acl := √r • (A + B * Lstar)
  let G11 := Matrix.steinSeries Aclᵀ M₀; let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar
  have hAcl_stab : Acl.IsSchurStable := by
    rw [show discountedGain A B R r Mhat = Lstar from (discountedLStar_def A B Q R r).symm,
      isDiscountAdmissibleGain_iff] at hL_stab; exact hL_stab
  have hstein : G11 - r • ((A + B * Lstar) * G11 * (A + B * Lstar)ᵀ) = M₀ := by
    have hs := hAcl_stab.transpose.steinLinearMap_steinSeries M₀
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hs
    rwa [show Acl * G11 * Aclᵀ = r • ((A + B * Lstar) * G11 * (A + B * Lstar)ᵀ) by
      dsimp only [Acl]; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hr.1.le]] at hs
  have hG1 : G₁ = J * G11 * Jᵀ := G₁Hat_def A B Q R r M₀
  have hE1J : E₁ᵀ * J = 1 := by
    dsimp only [E₁, J]; rw [Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  have hJTE1 : Jᵀ * E₁ = 1 := by
    rw [← @Matrix.transpose_one n ℝ _ _, ← hE1J, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hJTE2 : Jᵀ * E₂ = Lstarᵀ := by
    dsimp only [E₂, J]; rw [Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hE2J : E₂ᵀ * J = Lstar := by
    rw [← Matrix.transpose_transpose Lstar, ← hJTE2, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hABJ : AB * J = A + B * Lstar := fromCols_mul_fromRows_one A B Lstar
  have hE1G1E1 : E₁ᵀ * G₁ * E₁ = G11 := by
    rw [hG1]; simp only [Matrix.mul_assoc]; rw [hJTE1, Matrix.mul_one, ← Matrix.mul_assoc, hE1J,
      Matrix.one_mul]
  have hE1G1E2 : E₁ᵀ * G₁ * E₂ = G11 * Lstarᵀ := by
    rw [hG1]; simp only [Matrix.mul_assoc]; rw [hJTE2, ← Matrix.mul_assoc, hE1J, Matrix.one_mul]
  have hE2G1E2 : E₂ᵀ * G₁ * E₂ = Lstar * G11 * Lstarᵀ := by
    rw [hG1]; simp only [Matrix.mul_assoc]; rw [hJTE2, ← Matrix.mul_assoc, hE2J]
  have hABG1ABT : AB * G₁ * ABᵀ = (A + B * Lstar) * G11 * (A + B * Lstar)ᵀ := by
    rw [hG1]; simp only [Matrix.mul_assoc]
    rw [show Jᵀ * ABᵀ = (A + B * Lstar)ᵀ by rw [← hABJ, Matrix.transpose_mul], ← Matrix.mul_assoc,
      hABJ]
  have hsc2 : -G₃ - r • (AB * G₁ * ABᵀ) + E₁ᵀ * G₁ * E₁ = 0 := by
    rw [hE1G1E1, hABG1ABT, show G₃ = M₀ from G₃Hat_def M₀, ← hstein]; abel
  have hsumG : G₃ + r • (AB * G₁ * ABᵀ) = G11 := eq_of_sub_eq_zero (by
    rw [show G₃ + r • (AB * G₁ * ABᵀ) - G11 = -(-G₃ - r • (AB * G₁ * ABᵀ) + E₁ᵀ * G₁ * E₁) by
      rw [hE1G1E1]; abel, hsc2, neg_zero])
  have hF22_inv_F12T : Fhat.toBlocks₂₂⁻¹ * Fhat.toBlocks₁₂ᵀ = -Lstar := by
    dsimp only [Lstar]
    rw [discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm, Matrix.neg_mul, neg_neg]
  have hF12_F22_inv : Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹ = -Lstarᵀ := by
    have htr := congrArg Matrix.transpose hF22_inv_F12T
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
      (toBlocks₂₂_isSymm hH_symm).inv.eq] at htr
  refine ⟨problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet,
    ⟨G₁Hat_posSemidef hr hQ hR hstab hdet hM₀.posSemidef,
      G₁Hat_toBlocks₁₁_posDef hr hQ hR hstab hdet hM₀,
      by rw [show G₂ = 0 from G₂Hat_def]; exact Matrix.PosSemidef.zero,
      by rw [show G₃ = M₀ from G₃Hat_def M₀]; exact hM₀.posSemidef⟩,
    ⟨by rw [hbell, Matrix.mul_zero, Matrix.trace_zero],
      by rw [show G₂ = 0 from G₂Hat_def, Matrix.zero_mul, Matrix.trace_zero],
      by rw [hschur, sub_self, Matrix.mul_zero, Matrix.trace_zero]⟩,
    ⟨by rw [show G₃ = M₀ from G₃Hat_def M₀]; abel, hsc2, ?_, ?_⟩⟩
  · rw [← smul_add, show r • (AB * G₁ * ABᵀ) * Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹ +
        G₃ * Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹ =
        (G₃ + r • (AB * G₁ * ABᵀ)) * (Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹) by
      simp only [Matrix.add_mul, Matrix.mul_assoc]; abel,
      hsumG, hF12_F22_inv, hE1G1E2, Matrix.mul_neg, ← smul_add, neg_add_cancel, smul_zero]
  · rw [show Fhat.toBlocks₁₂ᵀ * G₃ * Fhat.toBlocks₁₂ +
        Fhat.toBlocks₁₂ᵀ * (r • (AB * G₁ * ABᵀ)) * Fhat.toBlocks₁₂ =
        Fhat.toBlocks₁₂ᵀ * (G₃ + r • (AB * G₁ * ABᵀ)) * Fhat.toBlocks₁₂ by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc], hsumG, hE2G1E2,
      show Fhat.toBlocks₂₂⁻¹ * (Fhat.toBlocks₁₂ᵀ * G11 * Fhat.toBlocks₁₂) * Fhat.toBlocks₂₂⁻¹ =
        (Fhat.toBlocks₂₂⁻¹ * Fhat.toBlocks₁₂ᵀ) * G11 * (Fhat.toBlocks₁₂ * Fhat.toBlocks₂₂⁻¹) by
      simp only [Matrix.mul_assoc], hF22_inv_F12T, hF12_F22_inv]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_self]

private lemma steinLinearMap_sub_schurElim_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B)
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef) :
    let Lstar := discountedLStar A B Q R r; let Pstar := discountedPStar A B Q R r
    let Acl := √r • (A + B * Lstar); let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar
    let Res := r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
      augmentedWeightMatrix Q R
    let Δ := (Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ)ᵀ * F.toBlocks₂₂ *
      (Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ)
    Matrix.steinLinearMap Acl (Pstar - schurElim F) = Jᵀ * Res * J + Δ := by
  intro Lstar Pstar Acl J Res Δ
  have hterm1 : Jᵀ * (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B)) * J =
      Aclᵀ * schurElim F * Acl := by
    rw [Matrix.mul_smul, Matrix.smul_mul, conj_fromCols_fromRows_one]
    dsimp only [Acl]; rw [smul_transpose_mul_smul, Real.mul_self_sqrt hr.1.le]
  dsimp only [Res]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hterm1,
    fromRows_one_transpose_mul_mul_eq_schurElim_add hF hF22 Lstar,
    fromRows_one_transpose_mul_augmentedWeightMatrix Q R Lstar,
    ← steinLinearMap_discountedPStar hr hQ hR hstab, map_sub, Matrix.steinLinearMap_apply,
    Matrix.steinLinearMap_apply]
  abel

/-- **Exact Lagrangian completion-of-squares identity at the KKT multipliers**. -/
theorem dualLagrangian3_at_hat_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {r : ℝ} (M₀ : Matrix n n ℝ)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef)
    (M : Matrix n n ℝ) :
    let Lstar := discountedLStar A B Q R r; let Pstar := discountedPStar A B Q R r
    let Δ := (Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ)ᵀ * F.toBlocks₂₂ *
      (Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ)
    dualLagrangian3 M₀ A B Q R r F M (G₁Hat A B Q R r M₀) G₂Hat (G₃Hat M₀) =
      -dualObjective M₀ Pstar + ((G₁Hat A B Q R r M₀).toBlocks₁₁ * Δ).trace := by
  intro Lstar Pstar Δ
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar; let Acl := √r • (A + B * Lstar)
  let G11 := Matrix.steinSeries Aclᵀ M₀
  have hAcl_stab : Acl.IsSchurStable := by
    rw [show discountedGain A B R r Pstar = Lstar from (discountedLStar_def A B Q R r).symm,
      isDiscountAdmissibleGain_iff] at hL_stab; exact hL_stab
  have hRes_eq := eq_sub_of_add_eq (steinLinearMap_sub_schurElim_eq hr hQ hR hstab hF hF22).symm
  have htr_G1 : (G₁Hat A B Q R r M₀ * (r • ((Matrix.fromCols A B)ᵀ * schurElim F *
        Matrix.fromCols A B) - F + augmentedWeightMatrix Q R)).trace =
      (M₀ * (Pstar - schurElim F)).trace - (G11 * Δ).trace := by
    rw [G₁Hat_def]
    rw [show ((J * G11 * Jᵀ) * (r • ((Matrix.fromCols A B)ᵀ * schurElim F *
          Matrix.fromCols A B) - F + augmentedWeightMatrix Q R)).trace =
        (G11 * (Jᵀ * (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) -
          F + augmentedWeightMatrix Q R) * J)).trace by
      simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
      hRes_eq, Matrix.mul_sub, Matrix.trace_sub]
    congr 1
    have hstein_G11 : G11 - Acl * G11 * Aclᵀ = M₀ := by
      have hs := hAcl_stab.transpose.steinLinearMap_steinSeries M₀
      rwa [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hs
    have hcyc2 : (G11 * (Aclᵀ * (Pstar - schurElim F) * Acl)).trace =
        ((Acl * G11 * Aclᵀ) * (Pstar - schurElim F)).trace := by
      calc (G11 * (Aclᵀ * (Pstar - schurElim F) * Acl)).trace
        _ = ((G11 * Aclᵀ * (Pstar - schurElim F)) * Acl).trace := by simp only [Matrix.mul_assoc]
        _ = (Acl * (G11 * Aclᵀ * (Pstar - schurElim F))).trace := Matrix.trace_mul_comm _ _
        _ = ((Acl * G11 * Aclᵀ) * (Pstar - schurElim F)).trace := by simp only [Matrix.mul_assoc]
    rw [Matrix.steinLinearMap_apply, Matrix.mul_sub, Matrix.trace_sub, hcyc2,
      ← Matrix.trace_sub, ← Matrix.sub_mul, hstein_G11]
  rw [dualLagrangian3_def, htr_G1, G₂Hat_def, G₃Hat_def, Matrix.zero_mul, Matrix.trace_zero,
    G₁Hat_toBlocks₁₁, dualObjective_def]
  change -(M₀ * M).trace - ((M₀ * (Pstar - schurElim F)).trace - (G11 * Δ).trace) - 0 -
      (M₀ * (schurElim F - M)).trace = -(M₀ * Pstar).trace + (G11 * Δ).trace
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub]; ring

/-- **Lagrangian saddle-point inequalities at `(H*, P*, G₁Hat, G₂Hat, G₃Hat)`**. -/
theorem dualLagrangian3_at_hat_saddle {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) :
    let Fhat := discountedHStar A B Q R r; let Mhat := discountedPStar A B Q R r
    let G₁ := G₁Hat A B Q R r M₀; let G₂ : Matrix m m ℝ := G₂Hat; let G₃ := G₃Hat M₀
    dualLagrangian3 M₀ A B Q R r Fhat Mhat G₁ G₂ G₃ = -dualObjective M₀ Mhat ∧
      (∀ F M, F.IsSymm → F.toBlocks₂₂.PosDef →
        dualLagrangian3 M₀ A B Q R r Fhat Mhat G₁ G₂ G₃ ≤
          dualLagrangian3 M₀ A B Q R r F M G₁ G₂ G₃) ∧
      (∀ F M, Problem3Feasible A B Q R r F M →
        dualLagrangian3 M₀ A B Q R r F M G₁ G₂ G₃ ≤ -dualObjective M₀ M) := by
  intro Fhat Mhat G₁ G₂ G₃
  have hcert_feas := problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet
  have hH_symm : Fhat.IsSymm := (problem3Feasible_iff.mp hcert_feas).1
  have hH22 : Fhat.toBlocks₂₂.PosDef := (problem3Feasible_iff.mp hcert_feas).2.2.1
  have hP_symm : Mhat.IsSymm := (problem3Feasible_iff.mp hcert_feas).2.1
  have hat_eq : dualLagrangian3 M₀ A B Q R r Fhat Mhat G₁ G₂ G₃ = -dualObjective M₀ Mhat := by
    rw [dualLagrangian3_at_hat_eq M₀ hr hQ hR hstab hdet hH_symm hH22 Mhat]
    have hgain : discountedLStar A B Q R r + Fhat.toBlocks₂₂⁻¹ * Fhat.toBlocks₁₂ᵀ = 0 := by
      rw [discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm, Matrix.neg_mul,
        neg_add_cancel]
    simp [hgain]; rfl
  refine ⟨hat_eq, fun F M hF hF22 ↦ ?_, fun F M hfeas ↦ ?_⟩
  · rw [hat_eq, dualLagrangian3_at_hat_eq M₀ hr hQ hR hstab hdet hF hF22 M]
    obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
      (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
    rw [show discountedGain A B R r Mhat = discountedLStar A B Q R r from
      (discountedLStar_def A B Q R r).symm, isDiscountAdmissibleGain_iff] at hL_stab
    have hG11_psd : (G₁Hat A B Q R r M₀).toBlocks₁₁.PosSemidef := by
      rw [G₁Hat_toBlocks₁₁]; exact hL_stab.transpose.posSemidef_steinSeries hM₀
    exact le_add_of_nonneg_right
      (hG11_psd.trace_mul_nonneg (posSemidef_transpose_mul_mul _ hF22.posSemidef))
  · obtain ⟨_, _, _, hc1, hc2⟩ := problem3Feasible_iff.mp hfeas
    have htr1 := (G₁Hat_posSemidef hr hQ hR hstab hdet hM₀).trace_mul_nonneg hc1
    have htr2 : (G₂ * F.toBlocks₂₂).trace = 0 := by
      rw [show G₂ = 0 from G₂Hat_def, Matrix.zero_mul, Matrix.trace_zero]
    have htr3 : 0 ≤ (G₃ * (schurElim F - M)).trace := by
      rw [show G₃ = M₀ from G₃Hat_def M₀]; exact hM₀.trace_mul_nonneg hc2
    rw [dualLagrangian3_def, dualObjective_def, htr2]; linarith

/-- **Global Loewner upper bound for the Schur-complement dual SDP**: for every `r ∈ (0, 1]` and
every `Problem3Feasible A B Q R r F M`, `schurElim F ≤ P*` and `M ≤ P*`. -/
theorem problem3_loewner_le_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {M : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hfeas : Problem3Feasible A B Q R r F M) :
    (discountedPStar A B Q R r - schurElim F).PosSemidef ∧
      (discountedPStar A B Q R r - M).PosSemidef := by
  obtain ⟨hFs, _, hF22, h1, h2⟩ := problem3Feasible_iff.mp hfeas
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  let Lstar := discountedLStar A B Q R r; let Pstar := discountedPStar A B Q R r
  let Acl := √r • (A + B * Lstar)
  have hAcl_stab : Acl.IsSchurStable := by
    rw [show discountedGain A B R r Pstar = Lstar from (discountedLStar_def A B Q R r).symm,
      isDiscountAdmissibleGain_iff] at hL_stab; exact hL_stab
  have hPS_psd : (Pstar - schurElim F).PosSemidef := by
    rw [hAcl_stab.eq_steinSeries_of_steinLinearMap_eq (P := Pstar - schurElim F) rfl,
      steinLinearMap_sub_schurElim_eq hr hQ hR hstab hFs hF22]
    exact hAcl_stab.posSemidef_steinSeries
      ((posSemidef_transpose_mul_mul (Matrix.fromRows 1 Lstar) h1).add
        (posSemidef_transpose_mul_mul (Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) hF22.posSemidef))
  exact ⟨hPS_psd, by
    rw [show Pstar - M = (Pstar - schurElim F) + (schurElim F - M) from by abel]
    exact hPS_psd.add h2⟩

/-- **Weak duality / objective upper bound**: `dualObjective M₀ M ≤ dualObjective M₀ P*`. -/
theorem problem3_dualObjective_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) (hfeas : Problem3Feasible A B Q R r F M) :
    dualObjective M₀ M ≤ dualObjective M₀ (discountedPStar A B Q R r) := by
  have htr := hM₀.trace_mul_nonneg (problem3_loewner_le_discountedPStar hr hQ hR hstab hdet hfeas).2
  rw [Matrix.mul_sub, Matrix.trace_sub] at htr; rw [dualObjective_def, dualObjective_def]; linarith

/-- **Unique recovery of `P*` and `L*` from objective attainment in Problem 3**. -/
theorem problem3_eq_PStar_LStar_of_dualObjective_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosDef) (hfeas : Problem3Feasible A B Q R r F M)
    (heq : dualObjective M₀ M = dualObjective M₀ (discountedPStar A B Q R r)) :
    M = discountedPStar A B Q R r ∧ schurElim F = discountedPStar A B Q R r ∧
      -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r := by
  let Pstar := discountedPStar A B Q R r; let Lstar := discountedLStar A B Q R r
  obtain ⟨hFs, _, hF22, h1, h2⟩ := problem3Feasible_iff.mp hfeas
  obtain ⟨hPS_psd, hPM_psd⟩ := problem3_loewner_le_discountedPStar hr hQ hR hstab hdet hfeas
  have htr0 : (M₀ * (Pstar - M)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [dualObjective_def, dualObjective_def] at heq; linarith
  have hPM0 : Pstar - M = 0 := by
    have hinv := congrArg (M₀⁻¹ * ·) ((hM₀.posSemidef.trace_mul_eq_zero_iff hPM_psd).mp htr0)
    rwa [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₀.isUnit),
      Matrix.one_mul, Matrix.mul_zero] at hinv
  have hPS0 : Pstar - schurElim F = 0 :=
    (posSemidef_sub_from_sum_eq_zero hPS_psd h2 (by rw [← hPM0]; abel)).1
  have hstein := steinLinearMap_sub_schurElim_eq hr hQ hR hstab hFs hF22
  dsimp only at hstein
  rw [show discountedPStar A B Q R r - schurElim F = 0 from hPS0, map_zero] at hstein
  have hΔ0 := (posSemidef_sub_from_sum_eq_zero
    (posSemidef_transpose_mul_mul (Matrix.fromRows (1 : Matrix n n ℝ) Lstar) h1)
    (posSemidef_transpose_mul_mul (Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) hF22.posSemidef)
    hstein.symm).2
  have hL_sum0 : Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = 0 := by
    ext i j
    have hv := (posDef_quad_eq_zero_iff hF22 _).mp (by
      rw [← dotProduct_transpose_mul_mul_mulVec, hΔ0, Matrix.zero_mulVec, dotProduct_zero]
      : ((Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) *ᵥ Pi.single j 1) ⬝ᵥ
        (F.toBlocks₂₂ *ᵥ ((Lstar + F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) *ᵥ Pi.single j 1)) = 0)
    simpa [Matrix.mulVec_single] using congrFun hv i
  refine ⟨(sub_eq_zero.mp hPM0).symm, (sub_eq_zero.mp hPS0).symm, ?_⟩
  rw [Matrix.neg_mul, neg_eq_iff_eq_neg]; exact eq_neg_of_add_eq_zero_right hL_sum0

/-- **Global optimality and unique `(P*, L*)` recovery (independent of `M₀.PosDef`)**. -/
theorem problem3_optimal_unique_PStar_LStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {M₀ : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosDef) :
    (Problem3Feasible A B Q R r (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
        ∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ (discountedPStar A B Q R r)) ∧
      (∀ F M, Problem3Feasible A B Q R r F M →
        (∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ M) →
        M = discountedPStar A B Q R r ∧ schurElim F = discountedPStar A B Q R r ∧
          -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) := by
  have hcert := problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet
  refine ⟨⟨hcert, fun F' M' h' ↦
    problem3_dualObjective_le hr hQ hR hstab hdet hM₀.posSemidef h'⟩, fun F M hfeas hmax ↦ ?_⟩
  exact problem3_eq_PStar_LStar_of_dualObjective_eq hr hQ hR hstab hdet hM₀ hfeas
    (le_antisymm (problem3_dualObjective_le hr hQ hR hstab hdet hM₀.posSemidef hfeas)
      (hmax _ _ hcert))

/-- Specialization of `problem3_optimal_unique_PStar_LStar` to `M₀ = X₀ + (r / (1 - r)) • Sigma`.
-/
theorem problem3_optimal_unique_noiseCovariance {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X₀ Sigma : Matrix n n ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hX₀ : X₀.PosDef) (hSigma : Sigma.PosSemidef) :
    let M₀ := X₀ + (r / (1 - r)) • Sigma
    (Problem3Feasible A B Q R r (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
        ∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ (discountedPStar A B Q R r)) ∧
      (∀ F M, Problem3Feasible A B Q R r F M →
        (∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ M) →
        M = discountedPStar A B Q R r ∧ schurElim F = discountedPStar A B Q R r ∧
          -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) :=
  problem3_optimal_unique_PStar_LStar (Set.Ioo_subset_Ioc_self hr) hQ hR hstab hdet
    (hX₀.add_posSemidef (hSigma.smul (div_nonneg hr.1.le (sub_nonneg.mpr hr.2.le))))

/-- **Strong duality between the primal Stein SLQ cost and Problem 3**: for any `r ∈ (0, 1]` and
`M₀.PosSemidef`, every `Problem3Feasible` objective is at most `dualObjective M₀ P*`, `dualObjective
M₀ P*` is at most every admissible primal Stein cost `slqCostStein A B r M₀ Q R L`, and equality
holds at `L = discountedLStar A B Q R r`. -/
theorem problem3_strong_duality_slqCostStein {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {M₀ : Matrix n n ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) :
    (∀ F M, Problem3Feasible A B Q R r F M →
      dualObjective M₀ M ≤ dualObjective M₀ (discountedPStar A B Q R r)) ∧
      (∀ L, IsDiscountAdmissibleGain A B r L →
        dualObjective M₀ (discountedPStar A B Q R r) ≤ slqCostStein A B r M₀ Q R L) ∧
      dualObjective M₀ (discountedPStar A B Q R r) =
        slqCostStein A B r M₀ Q R (discountedLStar A B Q R r) := by
  refine ⟨fun _ _ hfeas ↦ problem3_dualObjective_le hr hQ hR hstab hdet hM₀ hfeas,
    fun L hL ↦ ?_, ?_⟩
  · rw [dualObjective_def, Matrix.trace_mul_comm]
    exact discountedPStar_trace_le_slqCostStein hr hQ hR hstab hdet hM₀ hL
  · obtain ⟨_, _, hLstar⟩ := isStabilizingDiscountedDARE_iff.mp
      (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
    rw [show discountedGain A B R r (discountedPStar A B Q R r) =
      discountedLStar A B Q R r from (discountedLStar_def A B Q R r).symm] at hLstar
    rw [slqCostStein_eq_completion_of_squares hr hQ hR hstab hdet hLstar, sub_self,
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
      add_zero, dualObjective_def, Matrix.trace_mul_comm]

end Theorem2KKT

/-! ### Global optimality for Problem 4 and Algorithm 1 gain recovery -/

section Problem4Optimality

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Global Loewner upper bound directly under literal LMI feasibility**: even without
`F.toBlocks₂₂.PosDef`, `(Matrix.fromRows 1 L*)ᵀ * F * Matrix.fromRows 1 L* ≤ P*` and `M ≤ P*`. -/
theorem problem4_loewner_le_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {M : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hfeas : Problem4Feasible A B Q R r F M) :
    (discountedPStar A B Q R r -
        (Matrix.fromRows 1 (discountedLStar A B Q R r))ᵀ * F *
          Matrix.fromRows 1 (discountedLStar A B Q R r)).PosSemidef ∧
      (discountedPStar A B Q R r - M).PosSemidef := by
  obtain ⟨hFs, _, hC1, hC2⟩ := problem4Feasible_iff.mp hfeas
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  let Lstar := discountedLStar A B Q R r; let Pstar := discountedPStar A B Q R r
  let Acl₀ := A + B * Lstar; let Acl := √r • Acl₀
  let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar; let FL := Jᵀ * F * J
  have hAcl_stab : Acl.IsSchurStable := by
    rw [show discountedGain A B R r Pstar = Lstar from (discountedLStar_def A B Q R r).symm,
      isDiscountAdmissibleGain_iff] at hL_stab; exact hL_stab
  have hFL_M : (FL - M).PosSemidef := by
    have hproj := posSemidef_transpose_mul_mul J hC2
    have hC2_eq : problem4Constraint2 F M = F - Matrix.fromBlocks M (0 : Matrix n m ℝ) 0 0 := by
      rw [problem4Constraint2_def]; conv_rhs => rw [fromBlocks_of_isSymm hFs]
      rw [fromBlocks_sub, sub_zero, sub_zero, sub_zero]
    rwa [hC2_eq, Matrix.mul_sub, Matrix.sub_mul,
      fromRows_one_transpose_mul_fromBlocks_topLeft M Lstar] at hproj
  let U := √r • (Lstar * Acl₀); let K : Matrix ((n ⊕ m) ⊕ m) n ℝ := Matrix.fromRows J U
  have hK_C1_K : Kᵀ * problem4Constraint1 A B Q R r F * K =
      Matrix.steinLinearMap Acl (Pstar - FL) := by
    have hABJ : Matrix.fromCols A B * J = Acl₀ := fromCols_mul_fromRows_one A B Lstar
    have hJTABT : Jᵀ * (Matrix.fromCols A B)ᵀ = Acl₀ᵀ := by rw [← hABJ, Matrix.transpose_mul]
    have hUT : Uᵀ = √r • (Acl₀ᵀ * Lstarᵀ) := by
      dsimp only [U]; rw [Matrix.transpose_smul, Matrix.transpose_mul]
    have hFL_expand : FL = F.toBlocks₁₁ + F.toBlocks₁₂ * Lstar +
        Lstarᵀ * F.toBlocks₁₂ᵀ + Lstarᵀ * F.toBlocks₂₂ * Lstar := by
      dsimp only [FL, J]; conv_lhs => rw [fromBlocks_of_isSymm hFs]
      rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
        Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]; abel
    rw [show Kᵀ * problem4Constraint1 A B Q R r F * K =
        Jᵀ * (r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
            augmentedWeightMatrix Q R) * J +
          Jᵀ * (√r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₂)) * U +
          Uᵀ * (√r • (F.toBlocks₁₂ᵀ * Matrix.fromCols A B)) * J + Uᵀ * F.toBlocks₂₂ * U by
      dsimp only [K]; rw [problem4Constraint1_def, Matrix.transpose_fromRows,
        Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.add_mul,
        Matrix.add_mul]; abel,
      show Jᵀ * (r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
            augmentedWeightMatrix Q R) * J =
          r • (Acl₀ᵀ * F.toBlocks₁₁ * Acl₀) - FL + (Q + Lstarᵀ * R * Lstar) by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          fromRows_one_transpose_mul_augmentedWeightMatrix Q R Lstar,
          show Jᵀ * F * J = FL from rfl, Matrix.mul_smul, Matrix.smul_mul,
          conj_fromCols_fromRows_one],
      show Jᵀ * (√r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₂)) * U =
          r • (Acl₀ᵀ * (F.toBlocks₁₂ * Lstar) * Acl₀) by
        dsimp only [U]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hr.1.le,
          Matrix.mul_assoc]; rw [← Matrix.mul_assoc Jᵀ, hJTABT],
      show Uᵀ * (√r • (F.toBlocks₁₂ᵀ * Matrix.fromCols A B)) * J =
          r • (Acl₀ᵀ * (Lstarᵀ * F.toBlocks₁₂ᵀ) * Acl₀) by
        rw [hUT]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Real.mul_self_sqrt hr.1.le, Matrix.mul_assoc]; rw [hABJ],
      show Uᵀ * F.toBlocks₂₂ * U = r • (Acl₀ᵀ * (Lstarᵀ * F.toBlocks₂₂ * Lstar) * Acl₀) by
        dsimp only [U]; rw [hUT]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Real.mul_self_sqrt hr.1.le, Matrix.mul_assoc]]
    have hcombine : r • (Acl₀ᵀ * F.toBlocks₁₁ * Acl₀) +
          r • (Acl₀ᵀ * (F.toBlocks₁₂ * Lstar) * Acl₀) +
          r • (Acl₀ᵀ * (Lstarᵀ * F.toBlocks₁₂ᵀ) * Acl₀) +
          r • (Acl₀ᵀ * (Lstarᵀ * F.toBlocks₂₂ * Lstar) * Acl₀) = Aclᵀ * FL * Acl := by
      rw [← smul_add, ← smul_add, ← smul_add, hFL_expand,
        show Acl₀ᵀ * F.toBlocks₁₁ * Acl₀ + Acl₀ᵀ * (F.toBlocks₁₂ * Lstar) * Acl₀ +
            Acl₀ᵀ * (Lstarᵀ * F.toBlocks₁₂ᵀ) * Acl₀ +
            Acl₀ᵀ * (Lstarᵀ * F.toBlocks₂₂ * Lstar) * Acl₀ =
          Acl₀ᵀ * (F.toBlocks₁₁ + F.toBlocks₁₂ * Lstar + Lstarᵀ * F.toBlocks₁₂ᵀ +
            Lstarᵀ * F.toBlocks₂₂ * Lstar) * Acl₀ by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
      dsimp only [Acl]
      rw [smul_transpose_mul_smul (√r) Acl₀ _ Acl₀, Real.mul_self_sqrt hr.1.le]
    rw [show r • (Acl₀ᵀ * F.toBlocks₁₁ * Acl₀) - FL + (Q + Lstarᵀ * R * Lstar) +
        r • (Acl₀ᵀ * (F.toBlocks₁₂ * Lstar) * Acl₀) +
        r • (Acl₀ᵀ * (Lstarᵀ * F.toBlocks₁₂ᵀ) * Acl₀) +
        r • (Acl₀ᵀ * (Lstarᵀ * F.toBlocks₂₂ * Lstar) * Acl₀) =
        Aclᵀ * FL * Acl - FL + (Q + Lstarᵀ * R * Lstar) from by rw [← hcombine]; abel,
      ← steinLinearMap_discountedPStar hr hQ hR hstab, map_sub, Matrix.steinLinearMap_apply,
      Matrix.steinLinearMap_apply]; abel
  have hP_FL_psd : (Pstar - FL).PosSemidef := by
    rw [hAcl_stab.eq_steinSeries_of_steinLinearMap_eq (P := Pstar - FL) rfl, ← hK_C1_K]
    exact hAcl_stab.posSemidef_steinSeries (posSemidef_transpose_mul_mul K hC1)
  exact ⟨hP_FL_psd, by
    rw [show Pstar - M = (Pstar - FL) + (FL - M) from by abel]; exact hP_FL_psd.add hFL_M⟩

/-- Trace upper bound for literal LMI feasibility: `M.trace ≤ (discountedPStar A B Q R r).trace`.
-/
theorem problem4_trace_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {M : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hfeas : Problem4Feasible A B Q R r F M) :
    M.trace ≤ (discountedPStar A B Q R r).trace := by
  have htr := (problem4_loewner_le_discountedPStar hr hQ hR hstab hdet hfeas).2.trace_nonneg
  rw [Matrix.trace_sub] at htr; linarith

/-- Every optimal feasible point `(F, M)` of the literal LMI SDP has
`M = discountedPStar A B Q R r`. -/
theorem problem4_optimal_eq_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {M : Matrix n n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hfeas : Problem4Feasible A B Q R r F M)
    (hmax : ∀ F' M', Problem4Feasible A B Q R r F' M' → M'.trace ≤ M.trace) :
    M = discountedPStar A B Q R r := by
  have hcert : Problem4Feasible A B Q R r
      (discountedHStar A B Q R r) (discountedPStar A B Q R r) :=
    ((problem3Feasible_iff_problem4StrictFeasible hr.1.le).mp
      (problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet)).problem4Feasible
  have hle := problem4_trace_le hr hQ hR hstab hdet hfeas
  have hge := hmax _ _ hcert
  have hPM := (problem4_loewner_le_discountedPStar hr hQ hR hstab hdet hfeas).2
  have htr0 : (discountedPStar A B Q R r - M).trace = 0 := by rw [Matrix.trace_sub]; linarith
  exact (sub_eq_zero.mp (hPM.trace_eq_zero_iff.mp htr0)).symm

/-- **Model-based SDP algorithm recovery**: `(H*, P*)` is optimal over `Problem4StrictFeasible`,
and every maximizer `(F, M)` satisfies `M = P*`, `schurElim F = P*`, and `-F₂₂⁻¹ F₁₂ᵀ = L*`. -/
theorem algorithm1_gain_eq_discountedLStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    (Problem4StrictFeasible A B Q R r (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
        ∀ F' M', Problem4StrictFeasible A B Q R r F' M' →
          M'.trace ≤ (discountedPStar A B Q R r).trace) ∧
      (∀ F M, Problem4StrictFeasible A B Q R r F M →
        (∀ F' M', Problem4StrictFeasible A B Q R r F' M' → M'.trace ≤ M.trace) →
        M = discountedPStar A B Q R r ∧
          schurElim F = discountedPStar A B Q R r ∧
          -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) := by
  have hequiv : ∀ F M, Problem3Feasible A B Q R r F M ↔ Problem4StrictFeasible A B Q R r F M :=
    fun _ _ ↦ problem3Feasible_iff_problem4StrictFeasible hr.1.le
  have h1 := problem3_optimal_unique_PStar_LStar hr hQ hR hstab hdet (Matrix.PosDef.one (n := n))
  have hobj : ∀ M : Matrix n n ℝ, dualObjective (1 : Matrix n n ℝ) M = M.trace := fun M ↦ by
    rw [dualObjective_def, Matrix.one_mul]
  refine ⟨⟨(hequiv _ _).mp h1.1.1, fun F' M' h' ↦ ?_⟩, fun F M hfeas hmax ↦ ?_⟩
  · rw [← hobj M', ← hobj (discountedPStar A B Q R r)]
    exact h1.1.2 F' M' ((hequiv F' M').mpr h')
  · refine h1.2 F M ((hequiv F M).mpr hfeas) fun F' M' h' ↦ ?_
    rw [hobj M', hobj M]; exact hmax F' M' ((hequiv F' M').mp h')

end Problem4Optimality

/-! ### Source discrepancy witnesses on genuine intended-domain carriers -/

section SourceErrataWitnesses

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- For every valid system `(A, B, Q, R, r)` with `r ∈ (0, 1]`, `F = fromBlocks P* 0 0 0` and
`M = P*` is `Problem4Feasible` with optimal trace `P*.trace`, even though `¬ F.toBlocks₂₂.PosDef`
whenever `m` is nonempty. -/
theorem problem4Feasible_singular_zero_optimal {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    let Pstar := discountedPStar A B Q R r
    let F : Matrix (n ⊕ m) (n ⊕ m) ℝ := Matrix.fromBlocks Pstar 0 0 0
    Problem4Feasible A B Q R r F Pstar ∧
      (∀ F' M', Problem4Feasible A B Q R r F' M' → M'.trace ≤ Pstar.trace) ∧
      (Nonempty m → ¬ F.toBlocks₂₂.PosDef) := by
  intro Pstar F
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm : Pstar.IsSymm := hP_psd.isHermitian.isSymm
  have hF_symm : F.IsSymm := by
    dsimp only [F]; rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP_symm.eq]
    simp only [Matrix.transpose_zero]
  have hH_symm : (discountedHStar A B Q R r).IsSymm :=
    discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm
  have hH22 : (discountedHStar A B Q R r).toBlocks₂₂.PosDef :=
    discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  have hC1_psd : (problem4Constraint1 A B Q R r F).PosSemidef := by
    let H := discountedHStar A B Q R r
    let H' := Matrix.fromBlocks (H.toBlocks₁₁ - Pstar) H.toBlocks₁₂ H.toBlocks₁₂ᵀ H.toBlocks₂₂
    have htl : r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
          augmentedWeightMatrix Q R = H' := by
      have htop : r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) +
          Matrix.fromBlocks Q 0 0 R = H :=
        eq_of_sub_eq_zero (by rw [← discountedHStar_bellman_eq_zero A B Q R r]; abel)
      rw [show r • ((Matrix.fromCols A B)ᵀ * F.toBlocks₁₁ * Matrix.fromCols A B) - F +
            augmentedWeightMatrix Q R = H - F by
          dsimp only [F]; rw [Matrix.toBlocks_fromBlocks₁₁, augmentedWeightMatrix_def,
            show r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) -
                Matrix.fromBlocks Pstar 0 0 0 + Matrix.fromBlocks Q 0 0 R =
              (r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) +
                Matrix.fromBlocks Q 0 0 R) - Matrix.fromBlocks Pstar 0 0 0 from by abel, htop]]
      dsimp only [F, H, H']; conv_lhs => rw [fromBlocks_of_isSymm hH_symm]
      rw [fromBlocks_sub, sub_zero, sub_zero, sub_zero]
    have htl_psd : H'.PosSemidef := by
      let _ : Invertible H.toBlocks₂₂ := hH22.isUnit.invertible
      have hH21 : H.toBlocks₁₂ᵀ = H.toBlocks₁₂ᴴ :=
        (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
      dsimp only [H']
      rw [hH21, hH22.fromBlocks₂₂ (H.toBlocks₁₁ - Pstar) H.toBlocks₁₂, ← hH21]
      have hschur := discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc
      dsimp only at hschur
      change H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₁₂ᵀ = Pstar at hschur
      rw [show H.toBlocks₁₁ - Pstar - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₁₂ᵀ = 0 from by
        rw [← hschur]; abel]
      exact Matrix.PosSemidef.zero
    have hC1_eq : problem4Constraint1 A B Q R r F = Matrix.fromBlocks H' 0 0 0 := by
      rw [problem4Constraint1_def, htl]
      have h0 : F.toBlocks₁₂ = 0 := rfl; have h0' : F.toBlocks₂₂ = 0 := rfl
      rw [h0, h0']; simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    have hsymm_C1 : (problem4Constraint1 A B Q R r F).IsHermitian := by
      rw [hC1_eq, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
        htl_psd.isHermitian.isSymm.eq]; simp only [Matrix.transpose_zero]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm_C1 fun x ↦ ?_
    rw [hC1_eq, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, Matrix.dotProduct_block, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_zero, star_trivial]
    simpa only [Matrix.dotProduct_block, star_trivial] using
      htl_psd.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hC2_psd : (problem4Constraint2 F Pstar).PosSemidef := by
    rw [problem4Constraint2_def]; dsimp only [F]
    rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
      sub_self, Matrix.transpose_zero, Matrix.fromBlocks_zero]; exact Matrix.PosSemidef.zero
  refine ⟨⟨hF_symm, hP_symm, hC1_psd, hC2_psd⟩,
    fun F' M' h' ↦ problem4_trace_le hr hQ hR hstab hdet h', fun ⟨i⟩ hpos ↦ ?_⟩
  exact lt_irrefl 0 (by simpa [F] using hpos.diag_pos (i := i) : (0 : ℝ) < (0 : Matrix m m ℝ) i i)

/-- Whenever `m` is nonempty, `F = discountedHStar A B Q R r` is not the unique optimal `F` in
Problem 3. -/
theorem problem3Feasible_optimal_ne_discountedHStar [Nonempty m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    let Pstar := discountedPStar A B Q R r; let Lstar := discountedLStar A B Q R r
    let Hstar := discountedHStar A B Q R r
    let K := Matrix.fromRows (-Lstarᵀ) (1 : Matrix m m ℝ)
    let F := Hstar - K * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) * Kᵀ
    Problem3Feasible A B Q R r F Pstar ∧
      (∀ M₀ : Matrix n n ℝ, M₀.PosSemidef →
        ∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ Pstar) ∧
      F ≠ Hstar := by
  intro Pstar Lstar Hstar K F
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm : Pstar.IsSymm := hP_psd.isHermitian.isSymm
  have hH_symm : Hstar.IsSymm :=
    discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm
  have hH22 : Hstar.toBlocks₂₂.PosDef := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  have hK := fromRows_neg_transpose_one_mul Lstar ((1 / 2 : ℝ) • Hstar.toBlocks₂₂)
  have hF_blocks : F = Matrix.fromBlocks
      (Hstar.toBlocks₁₁ - Lstarᵀ * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) * Lstar)
      (Hstar.toBlocks₁₂ - -Lstarᵀ * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂))
      (Hstar.toBlocks₁₂ᵀ - -((1 / 2 : ℝ) • Hstar.toBlocks₂₂) * Lstar)
      (Hstar.toBlocks₂₂ - (1 / 2 : ℝ) • Hstar.toBlocks₂₂) := by
    dsimp only [F, K]; rw [hK]; conv_lhs => arg 1; rw [fromBlocks_of_isSymm hH_symm]
    rw [fromBlocks_sub]
  have hF22_sub : F.toBlocks₂₂ = Hstar.toBlocks₂₂ - (1 / 2 : ℝ) • Hstar.toBlocks₂₂ := by
    rw [hF_blocks, Matrix.toBlocks_fromBlocks₂₂]
  have hF22_eq : F.toBlocks₂₂ = (1 / 2 : ℝ) • Hstar.toBlocks₂₂ := by
    rw [hF22_sub]; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hF22_pos : F.toBlocks₂₂.PosDef := by rw [hF22_eq]; exact hH22.smul (by norm_num)
  have hF_symm : F.IsSymm := by
    dsimp only [F]; refine hH_symm.sub ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ((toBlocks₂₂_isSymm hH_symm).smul (1 / 2 : ℝ)).eq, Matrix.mul_assoc]
  have hschur_F : schurElim F = Pstar := by
    have hH12 : Hstar.toBlocks₁₂ = -Lstarᵀ * Hstar.toBlocks₂₂ := by
      have htr :=
        congrArg Matrix.transpose (discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
        (toBlocks₂₂_isSymm hH_symm).inv.eq, Matrix.mul_neg] at htr
      have hmul := congrArg (· * Hstar.toBlocks₂₂) htr
      rw [Matrix.neg_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH22.isUnit),
        Matrix.mul_one] at hmul
      rw [Matrix.neg_mul]; exact neg_eq_iff_eq_neg.mp hmul.symm
    have hF12 : F.toBlocks₁₂ = -Lstarᵀ * F.toBlocks₂₂ := by
      rw [show F.toBlocks₁₂ = Hstar.toBlocks₁₂ - -Lstarᵀ * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) by
          rw [hF_blocks, Matrix.toBlocks_fromBlocks₁₂], hH12, ← Matrix.mul_sub, ← hF22_sub]
    have h12t : Hstar.toBlocks₁₂ᵀ = -Hstar.toBlocks₂₂ * Lstar := by
      rw [hH12, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
        (toBlocks₂₂_isSymm hH_symm).eq, Matrix.mul_neg, Matrix.neg_mul]
    have hH11 : Hstar.toBlocks₁₁ = Pstar + Lstarᵀ * Hstar.toBlocks₂₂ * Lstar := by
      have hH_schur := discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc
      change Hstar.toBlocks₁₁ - Hstar.toBlocks₁₂ * Hstar.toBlocks₂₂⁻¹ * Hstar.toBlocks₁₂ᵀ = Pstar
        at hH_schur
      rw [h12t, hH12] at hH_schur; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hH_schur
      rw [Matrix.mul_assoc (Lstarᵀ) Hstar.toBlocks₂₂ (Hstar.toBlocks₂₂⁻¹),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH22.isUnit), Matrix.mul_one,
        ← Matrix.mul_assoc] at hH_schur
      exact eq_add_of_sub_eq hH_schur
    have hF11 : F.toBlocks₁₁ = Pstar + Lstarᵀ * F.toBlocks₂₂ * Lstar := by
      rw [show F.toBlocks₁₁ = Hstar.toBlocks₁₁ - Lstarᵀ * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) *
          Lstar by rw [hF_blocks, Matrix.toBlocks_fromBlocks₁₁],
        hH11, add_sub_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub, ← hF22_sub]
    have hF12T : F.toBlocks₁₂ᵀ = -F.toBlocks₂₂ * Lstar := by
      rw [hF12, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
        (toBlocks₂₂_isSymm hF_symm).eq, Matrix.mul_neg, Matrix.neg_mul]
    rw [schurElim_def, hF11, hF12T, hF12]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc (Lstarᵀ) F.toBlocks₂₂ (F.toBlocks₂₂⁻¹),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hF22_pos.isUnit),
      Matrix.mul_one, ← Matrix.mul_assoc, add_sub_cancel_right]
  have h1_psd : (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
      augmentedWeightMatrix Q R).PosSemidef := by
    have hbell := discountedHStar_bellman_eq_zero A B Q R r
    rw [show r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
          augmentedWeightMatrix Q R = K * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) * Kᵀ by
        rw [hschur_F, augmentedWeightMatrix_def]; dsimp only [F]
        rw [show r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) -
              (Hstar - K * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) * Kᵀ) + Matrix.fromBlocks Q 0 0 R =
            (r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) - Hstar +
              Matrix.fromBlocks Q 0 0 R) + K * ((1 / 2 : ℝ) • Hstar.toBlocks₂₂) * Kᵀ from by
          abel, hbell, zero_add]]
    have hconj := posSemidef_transpose_mul_mul Kᵀ
      (hH22.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa only [Matrix.transpose_transpose] using hconj
  refine ⟨problem3Feasible_iff.mpr ⟨hF_symm, hP_symm, hF22_pos, h1_psd, ?_⟩,
    fun M₀ hM₀ F' M' h' ↦ problem3_dualObjective_le hr hQ hR hstab hdet hM₀ h', fun hFH ↦ ?_⟩
  · rw [hschur_F, sub_self]; exact Matrix.PosSemidef.zero
  · obtain ⟨i⟩ := ‹Nonempty m›
    have h22 : F.toBlocks₂₂ i i = Hstar.toBlocks₂₂ i i := by rw [hFH]
    rw [hF22_eq, Matrix.smul_apply, smul_eq_mul] at h22; linarith [hH22.diag_pos (i := i)]

/-- Concrete 1-dimensional witness (`A = 1, B = 1, Q = 1, R = 1`) for `r ∈ (0, 1)`, showing
`L* ≠ 0`, singular optimal literal Problem 4 feasibility (`F₀`), and non-uniqueness in Problem 3.
-/
theorem exists_problem4_singular_optimal_and_nonunique_fin_one {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pstar := discountedPStar A B Q R r; let Lstar := discountedLStar A B Q R r
    let Hstar := discountedHStar A B Q R r
    ∃ (F₀ F₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      Lstar ≠ 0 ∧ Problem4Feasible A B Q R r F₀ Pstar ∧
      (∀ F' M', Problem4Feasible A B Q R r F' M' → M'.trace ≤ Pstar.trace) ∧
      ¬ F₀.toBlocks₂₂.PosDef ∧
      -F₀.toBlocks₂₂⁻¹ * F₀.toBlocks₁₂ᵀ ≠ Lstar ∧ Problem3Feasible A B Q R r F₁ Pstar ∧
      (∀ M₀ : Matrix (Fin 1) (Fin 1) ℝ, M₀.PosSemidef →
        ∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ Pstar) ∧ F₁ ≠ Hstar := by
  intro A B Q R Pstar Lstar Hstar
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hr
  have hQ_pos : Q.PosDef := Matrix.PosDef.one
  have hQ : Q.PosSemidef := hQ_pos.posSemidef; have hR : R.PosDef := Matrix.PosDef.one
  have hstab : Matrix.IsStabilizable A B := ⟨1, by simpa [A, B] using Matrix.isSchurStable_zero⟩
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := isDetectable_cfc_sqrt_of_posDef A hQ_pos
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab (Set.Ioc_subset_Icc_self hr_ioc)
  have hP_symm : Pstar.IsSymm := hP_psd.isHermitian.isSymm
  have hP_nonneg : 0 ≤ Pstar 0 0 := hP_psd.diag_nonneg
  have hP_ge_one : 1 ≤ Pstar 0 0 := by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (steinLinearMap_discountedPStar hr_ioc hQ hR hstab)
    rw [Matrix.steinLinearMap_apply, smul_transpose_mul_smul (√r) (A + B * Lstar) Pstar
      (A + B * Lstar), Real.mul_self_sqrt hr.1.le] at h00
    simp only [A, B, Q, R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_one, Matrix.one_mul,
      smul_eq_mul] at h00
    have hsq1 : 0 ≤ Lstar 0 0 * Lstar 0 0 := mul_self_nonneg _
    have hsq2 : 0 ≤ (1 + Lstar 0 0) * (1 + Lstar 0 0) * Pstar 0 0 :=
      mul_nonneg (mul_self_nonneg _) hP_nonneg
    nlinarith [hr.1]
  have hL_ne : Lstar ≠ 0 := by
    intro h0
    have hH22_pos : Hstar.toBlocks₂₂.PosDef := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
    have hmul : Hstar.toBlocks₂₂ * Lstar = -Hstar.toBlocks₁₂ᵀ := by
      dsimp only [Lstar]
      rw [discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm, Matrix.neg_mul,
        Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH22_pos.isUnit),
        Matrix.one_mul]
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (by simpa [h0] using hmul : (0 : Matrix (Fin 1) (Fin 1) ℝ) = -Hstar.toBlocks₁₂ᵀ)
    have h12 : Hstar.toBlocks₁₂ᵀ 0 0 = r * Pstar 0 0 := by
      dsimp only [Hstar, Pstar]; rw [Matrix.transpose_apply, discountedHStar₁₂]
      simp only [A, B, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
        smul_eq_mul]
    rw [Matrix.zero_apply, Matrix.neg_apply, h12] at h00; nlinarith [hr.1]
  obtain ⟨hP4, htr, hnot22⟩ := problem4Feasible_singular_zero_optimal hr_ioc hQ hR hstab hdet
  obtain ⟨hP3, hmax3, hne⟩ := problem3Feasible_optimal_ne_discountedHStar hr_ioc hQ hR hstab hdet
  refine ⟨Matrix.fromBlocks Pstar 0 0 0, _, hL_ne, hP4, htr, hnot22 ⟨0⟩, ?_, hP3, hmax3, hne⟩
  rw [Matrix.toBlocks_fromBlocks₁₂, Matrix.transpose_zero, Matrix.mul_zero]; exact hL_ne.symm

end SourceErrataWitnesses

end Papers.arxiv_2412_17230
