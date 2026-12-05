module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v1), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03014.Defs
public import PaperLib.Optimization.Sparse.TikhonovLasso
public import PaperLib.Statistics.HighDimensional.SparseRegression

import Papers.arxiv_2410_03014.BoxReduction
import Papers.arxiv_2410_03014.SparseModels
import PaperLib.Optimization.VariationalAnalysis.NearestPoint

/-!
# Sparsity of Lasso and Box-Constrained Lasso (arXiv:2410.03014v1)

Formalization of the lasso and box-constrained lasso results in Section 2.3 ("Applications on
sparse regression models") of James Yang and Trevor Hastie, *A Fast Coordinate Descent Method for
High-Dimensional Non-Negative Least Squares using a Unified Sparse Regression Framework*
(`arXiv:2410.03014v1`), together with canonical bridges to `Optimization.IsWeightedLassoMin` and
`Matrix.IsLassoMinimizer`:

- **Lasso sparsity and canonical bridges**: `isLassoSol_of_constrained_min` connects the
  constrained $\ell_1$-ball form to the penalized objective; `lasso_sparse` proves that every
  $\ell_1$-penalized lasso problem (`0 ≤ lam`) admits a solution with at most `X.rank` nonzero
  entries; `isLassoSol_iff_isWeightedLassoMin`, `lasso_isWeightedLassoMin_sparse`,
  `isLassoSol_iff_matrix_isLassoMinimizer`, and `matrix_isLassoMinimizer_sparse` lift this to
  `Optimization.IsWeightedLassoMin` and `Matrix.IsLassoMinimizer`.
- **Box-constrained lasso sparsity**: `lasso_box_sparse` proves that every feasible box-constrained
  lasso problem on `[ℓ, u]` admits a solution with at most `X.rank` nonzero, strictly interior
  entries.

## Main declarations

- `Papers.arxiv_2410_03014.lassoLoss_eq_weightedLassoObj`
- `Papers.arxiv_2410_03014.isLassoSol_iff_isWeightedLassoMin`
- `Papers.arxiv_2410_03014.isLassoSol_of_constrained_min`
- `Papers.arxiv_2410_03014.lasso_sparse`
- `Papers.arxiv_2410_03014.lasso_isWeightedLassoMin_sparse`
- `Papers.arxiv_2410_03014.lassoObjective_eq_div_card_mul_lassoLoss`
- `Papers.arxiv_2410_03014.isLassoSol_iff_matrix_isLassoMinimizer`
- `Papers.arxiv_2410_03014.matrix_isLassoMinimizer_sparse`
- `Papers.arxiv_2410_03014.lasso_box_sparse`

## Source correspondence

- `theoretical.tex`, `\label{cor:lasso-sparse}`: `isLassoSol_of_constrained_min`, `lasso_sparse`,
  `lasso_isWeightedLassoMin_sparse`, `matrix_isLassoMinimizer_sparse`.
- `theoretical.tex`, `\label{cor:lasso-box-sparse}`: `lasso_box_sparse`.

## Formalization Notes

In `theoretical.tex`, the orthant reparametrization writes the
transformed lower bound as `0` rather than `max (ℓ j) 0` on positive orthants (and `max (-u j) 0`
on negative orthants), which can violate `ℓ ≤ D *ᵥ β` when `ℓ j > 0` (witnessed in
`Papers.arxiv_2410_03014.erratum_box_lasso_reparametrization_counterexample`). `lasso_box_sparse`
uses the repaired lower bound `if 0 ≤ β₀ j then max (ℓ j) 0 else max (-u j) 0`.
-/

public section

open scoped Matrix

namespace Matrix
export PaperLib.Matrix (lassoObjective IsLassoMinimizer)
end Matrix

namespace Papers.arxiv_2410_03014

/-! ### Unconstrained lasso sparsity and canonical bridges -/

section UnconstrainedLasso

/-- Objective equality linking `lassoLoss` to `Optimization.weightedLassoObj`. -/
lemma lassoLoss_eq_weightedLassoObj {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (β : p → ℝ) :
    lassoLoss X y lam β = Optimization.weightedLassoObj X y (fun _ ↦ lam) β := by
  rw [lassoLoss_apply, leastSquaresLoss_apply, Optimization.weightedLassoObj_def,
    PaperLib.Matrix.vecL2NormSq_def]
  simp [Pi.sub_apply, Finset.mul_sum]

/-- Equivalence between `IsLassoSol` and `Optimization.IsWeightedLassoMin` for constant penalty
`fun _ ↦ lam`. -/
theorem isLassoSol_iff_isWeightedLassoMin {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (βhat : p → ℝ) :
    IsLassoSol X y lam βhat ↔ Optimization.IsWeightedLassoMin X y (fun _ ↦ lam) βhat := by
  simp only [isLassoSol_iff, Optimization.isWeightedLassoMin_iff, lassoLoss_eq_weightedLassoObj]

private lemma continuous_lassoLoss {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) :
    Continuous (lassoLoss X y lam) := by
  have heq : lassoLoss X y lam = Optimization.weightedLassoObj X y (fun _ ↦ lam) :=
    funext (lassoLoss_eq_weightedLassoObj X y lam)
  rw [heq]
  exact Optimization.continuous_weightedLassoObj X y (fun _ ↦ lam)

private lemma exists_lasso_minimizer {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ β₀ : p → ℝ, IsLassoSol X y lam β₀ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · let A₀ : Matrix Empty p ℝ := 0
    let b₀ : Empty → ℝ := 0
    have h0_mem : (0 : p → ℝ) ∈ A₀.halfspacePolyhedron b₀ := fun i ↦ Empty.elim i
    have hne : (A₀.halfspacePolyhedron b₀).Nonempty := ⟨0, h0_mem⟩
    let K : Set (WithLp 2 (n → ℝ)) := {z | z.ofLp ∈ Matrix.polyhedronHull X A₀ b₀}
    have hKne : K.Nonempty := by
      refine ⟨WithLp.toLp 2 (X *ᵥ 0), ?_⟩
      rw [Set.mem_ofPred_eq, WithLp.ofLp_toLp, Matrix.mem_polyhedronHull_iff_of_nonempty hne]
      exact ⟨0, h0_mem, rfl⟩
    have hKcl : IsClosed K :=
      (Matrix.isClosed_polyhedronHull X A₀ b₀).preimage
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i)
    have hKconv : Convex ℝ K := fun _ hz₁ _ hz₂ _ _ hc₁ hc₂ hsum ↦
      Matrix.convex_polyhedronHull X A₀ b₀ hz₁ hz₂ hc₁ hc₂ hsum
    obtain ⟨zhat, hzhat, _⟩ :=
      VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hKne hKcl hKconv
        (WithLp.toLp 2 y)
    rw [VariationalAnalysis.mem_nearestPts_iff] at hzhat
    obtain ⟨hzhatK, hzhat_min⟩ := hzhat
    obtain ⟨β₀, _, hXβ₀⟩ := (Matrix.mem_polyhedronHull_iff_of_nonempty hne).mp hzhatK
    refine ⟨β₀, (isLassoSol_iff).mpr fun β ↦ ?_⟩
    have hmemK : WithLp.toLp 2 (X *ᵥ β) ∈ K := by
      rw [Set.mem_ofPred_eq, WithLp.ofLp_toLp, Matrix.mem_polyhedronHull_iff_of_nonempty hne]
      exact ⟨β, fun i ↦ Empty.elim i, rfl⟩
    have hdist := hzhat_min (WithLp.toLp 2 (X *ᵥ β)) hmemK
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hsub1 : WithLp.toLp 2 y - zhat = WithLp.toLp 2 (y - X *ᵥ β₀) := by ext i; simp [hXβ₀]
    have hsub2 : WithLp.toLp 2 y - WithLp.toLp 2 (X *ᵥ β) = WithLp.toLp 2 (y - X *ᵥ β) := by
      ext i; simp
    rw [hsub1, hsub2] at hdist
    have hsq : ‖WithLp.toLp 2 (y - X *ᵥ β₀)‖ ^ 2 ≤ ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (y - X *ᵥ β₀)),
        norm_nonneg (WithLp.toLp 2 (y - X *ᵥ β))]
    rw [lassoLoss_apply, lassoLoss_apply, zero_mul, zero_mul, add_zero, add_zero,
      leastSquaresLoss_eq_withLp, leastSquaresLoss_eq_withLp]
    linarith
  · obtain ⟨β₀, hβ₀⟩ :=
      Optimization.exists_isWeightedLassoMin (A := X) (y := y) (w := fun _ ↦ lam) fun _ ↦ hlam_pos
    exact ⟨β₀, (isLassoSol_iff_isWeightedLassoMin X y lam β₀).mpr hβ₀⟩

/-- Any minimizer `βhat` of `leastSquaresLoss X y` subject to `l1Norm β ≤ l1Norm β₀`, where `β₀`
is an unconstrained lasso solution (`IsLassoSol X y lam β₀`, `0 ≤ lam`), is itself a global lasso
solution `IsLassoSol X y lam βhat`. -/
theorem isLassoSol_of_constrained_min {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {β₀ βhat : p → ℝ}
    (hβ₀ : IsLassoSol X y lam β₀) (hl1 : l1Norm βhat ≤ l1Norm β₀)
    (hls : leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β₀) :
    IsLassoSol X y lam βhat := by
  rw [isLassoSol_iff] at hβ₀ ⊢
  intro β
  have h1 : lassoLoss X y lam βhat ≤ lassoLoss X y lam β₀ := by
    rw [lassoLoss_def, lassoLoss_def]
    have hmul := mul_le_mul_of_nonneg_left hl1 hlam
    linarith
  exact h1.trans (hβ₀ β)

/-- Existence of a sparse $\ell_1$-penalized lasso solution: for any `X : Matrix n p ℝ`,
`y : n → ℝ`, and `0 ≤ lam`, there exists `βhat : p → ℝ` minimizing
`leastSquaresLoss X y β + lam * l1Norm β` over all `β : p → ℝ` with at most `X.rank` nonzero
coordinates. -/
theorem lasso_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ βhat : p → ℝ, IsLassoSol X y lam βhat ∧ (nonzeroSupport βhat).card ≤ X.rank := by
  classical
  obtain ⟨β₀, hβ₀⟩ := exists_lasso_minimizer X y hlam
  let C : ℝ := l1Norm β₀
  have hC : 0 ≤ C := by
    dsimp only [C]
    rw [l1Norm_apply]
    exact Finset.sum_nonneg fun j _ ↦ abs_nonneg (β₀ j)
  let s : p → ℝ := fun j ↦ if 0 ≤ β₀ j then 1 else -1
  have hs_sq (j : p) : s j * s j = 1 := by dsimp only [s]; split_ifs <;> norm_num
  obtain ⟨γhat, hsol, hcard⟩ := isls_sparse (X * Matrix.diagonal s) y hC
  rw [isISLSSol_iff] at hsol
  obtain ⟨⟨hγ1, hγ2⟩, hγmin⟩ := hsol
  let βhat : p → ℝ := fun j ↦ s j * γhat j
  have hβhat_l1 : l1Norm βhat ≤ C := by
    rw [l1Norm_apply]
    have habs : ∀ j : p, |βhat j| = γhat j := fun j ↦ by
      dsimp only [βhat, s]
      split_ifs <;> simp [abs_of_nonneg (hγ1 j)]
    simp_rw [habs]
    exact hγ2
  have hβhat_ls : leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β₀ := by
    let γ₀ : p → ℝ := fun j ↦ s j * β₀ j
    have hγ₀1 : 0 ≤ γ₀ := fun j ↦ by
      dsimp only [γ₀, s]
      simp only [Pi.zero_apply]
      split_ifs with h
      · exact mul_nonneg zero_le_one h
      · linarith [lt_of_not_ge h]
    have hγ₀2 : ∑ j : p, γ₀ j ≤ C := by
      have heq : ∀ j : p, γ₀ j = |β₀ j| := fun j ↦ by
        dsimp only [γ₀, s]
        split_ifs with h
        · simp [abs_of_nonneg h]
        · simp [abs_of_neg (lt_of_not_ge h)]
      simp_rw [heq, ← l1Norm_apply]
      exact le_rfl
    have hls := hγmin γ₀ hγ₀1 hγ₀2
    rw [leastSquaresLoss_apply, leastSquaresLoss_apply,
      mul_diagonal_sign_mulVec_cancel X s hs_sq β₀,
      mul_diagonal_sign_mulVec X s γhat] at hls
    rw [leastSquaresLoss_apply, leastSquaresLoss_apply]
    exact hls
  refine ⟨βhat, isLassoSol_of_constrained_min X y hlam hβ₀ hβhat_l1 hβhat_ls, ?_⟩
  have hsub : nonzeroSupport βhat ⊆ posSupport γhat := by
    intro j hj
    rw [mem_nonzeroSupport_iff] at hj
    rw [mem_posSupport_iff]
    exact lt_of_le_of_ne (hγ1 j) (fun h0 ↦ hj (by simp [βhat, ← h0]))
  exact (Finset.card_le_card hsub).trans (hcard.trans_eq (rank_mul_diagonal_sign X s hs_sq))

/-- Sparse weighted-lasso attainment on `Optimization.IsWeightedLassoMin` for constant nonnegative
penalty `fun _ ↦ lam`. -/
theorem lasso_isWeightedLassoMin_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ βhat : p → ℝ,
      Optimization.IsWeightedLassoMin X y (fun _ ↦ lam) βhat ∧
        (nonzeroSupport βhat).card ≤ X.rank := by
  obtain ⟨βhat, hsol, hcard⟩ := lasso_sparse X y hlam
  exact ⟨βhat, (isLassoSol_iff_isWeightedLassoMin X y lam βhat).mp hsol, hcard⟩

/-- Sample-size scaling identity linking normalized `Matrix.lassoObjective` to `lassoLoss` when
`[Nonempty n]`. -/
lemma lassoObjective_eq_div_card_mul_lassoLoss {n p : Type*} [Fintype n] [Fintype p] [Nonempty n]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (β : p → ℝ) :
    X.lassoObjective y lam β =
      (1 / (Fintype.card n : ℝ)) * lassoLoss X y ((Fintype.card n : ℝ) * lam) β := by
  have hnpos : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PaperLib.Matrix.lassoObjective_def, PaperLib.Matrix.vecL1Norm_def,
    lassoLoss_apply, leastSquaresLoss_apply]
  field_simp [hnpos]

/-- Equivalence between sample-rescaled `IsLassoSol` and `Matrix.IsLassoMinimizer` on
`[Nonempty n]`. -/
theorem isLassoSol_iff_matrix_isLassoMinimizer {n p : Type*} [Fintype n] [Fintype p] [Nonempty n]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (βhat : p → ℝ) :
    IsLassoSol X y ((Fintype.card n : ℝ) * lam) βhat ↔ X.IsLassoMinimizer y lam βhat := by
  have hpos : (0 : ℝ) < (1 / (Fintype.card n : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [isLassoSol_iff, PaperLib.Matrix.isLassoMinimizer_def]
  simp_rw [lassoObjective_eq_div_card_mul_lassoLoss]
  exact forall_congr' fun β ↦ (mul_le_mul_iff_right₀ hpos).symm

/-- Sparse `Matrix.IsLassoMinimizer` attainment on canonical `Matrix` statistics carriers: for any
nonempty sample index `n`, `X : Matrix n p ℝ`, `y : n → ℝ`, and `0 ≤ lam`, there exists a
minimizer `βhat` of `X.lassoObjective y lam` with at most `X.rank` nonzero coordinates. -/
theorem matrix_isLassoMinimizer_sparse {n p : Type*} [Fintype n] [Fintype p] [Nonempty n]
    (X : Matrix n p ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ βhat : p → ℝ, X.IsLassoMinimizer y lam βhat ∧ (nonzeroSupport βhat).card ≤ X.rank := by
  have hscaled : 0 ≤ (Fintype.card n : ℝ) * lam := mul_nonneg (Nat.cast_nonneg _) hlam
  obtain ⟨βhat, hsol, hcard⟩ := lasso_sparse X y hscaled
  exact ⟨βhat, (isLassoSol_iff_matrix_isLassoMinimizer X y lam βhat).mp hsol, hcard⟩

end UnconstrainedLasso

/-! ### Box-constrained lasso sparsity -/

section BoxConstrainedLasso

/-- Existence of a sparse box-constrained lasso solution: for any `X : Matrix n p ℝ`, `y : n → ℝ`,
`ℓ ≤ u`, and `0 ≤ lam`, there exists `βhat : p → ℝ` minimizing
`leastSquaresLoss X y β + lam * l1Norm β` over `ℓ ≤ β ≤ u` with at most `X.rank` nonzero,
strictly interior coordinates `βhat j ≠ 0 ∧ ℓ j < βhat j ∧ βhat j < u j`. -/
theorem lasso_box_sparse {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) {ℓ u : p → ℝ} (hℓu : ℓ ≤ u)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ βhat : p → ℝ, IsBoxLassoSol X y ℓ u lam βhat ∧
      (boxLassoInteriorSupport ℓ u βhat).card ≤ X.rank := by
  classical
  let B : Set (p → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (ℓ j) (u j)
  have hBne : B.Nonempty := ⟨ℓ, fun j _ ↦ ⟨le_rfl, hℓu j⟩⟩
  have hBcomp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨β₀, hβ₀B, hminOn⟩ :=
    hBcomp.exists_isMinOn hBne (continuous_lassoLoss X y lam).continuousOn
  have hβ₀_box : ℓ ≤ β₀ ∧ β₀ ≤ u :=
    ⟨fun j ↦ (hβ₀B j (Set.mem_univ j)).1, fun j ↦ (hβ₀B j (Set.mem_univ j)).2⟩
  let C : ℝ := l1Norm β₀
  let s : p → ℝ := fun j ↦ if 0 ≤ β₀ j then 1 else -1
  have hs_sq (j : p) : s j * s j = 1 := by dsimp only [s]; split_ifs <;> norm_num
  let ltilde : p → ℝ := fun j ↦ if 0 ≤ β₀ j then max (ℓ j) 0 else max (-u j) 0
  let utilde : p → ℝ := fun j ↦ if 0 ≤ β₀ j then u j else -ℓ j
  have hltilde0 : 0 ≤ ltilde := fun j ↦ by dsimp only [ltilde]; split_ifs <;> exact le_max_right _ 0
  have hltilde_le : ltilde ≤ utilde := fun j ↦ by
    dsimp only [ltilde, utilde]
    split_ifs with h
    · exact max_le (hℓu j) (h.trans (hβ₀_box.2 j))
    · exact max_le (neg_le_neg (hℓu j)) (by linarith [hβ₀_box.1 j])
  let γ₀ : p → ℝ := fun j ↦ s j * β₀ j
  have hγ₀_box : ltilde ≤ γ₀ ∧ γ₀ ≤ utilde := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [γ₀, s, ltilde, utilde] <;>
      split_ifs with h
    · simpa using max_le (hβ₀_box.1 j) h
    · simp only [neg_one_mul]
      exact max_le (neg_le_neg (hβ₀_box.2 j)) (by linarith [lt_of_not_ge h])
    · simpa using hβ₀_box.2 j
    · simpa using neg_le_neg (hβ₀_box.1 j)
  have hγ₀_sum : ∑ j : p, γ₀ j ≤ C := by
    have heq : ∀ j : p, γ₀ j = |β₀ j| := fun j ↦ by
      dsimp only [γ₀, s]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    simp_rw [heq, ← l1Norm_apply]
    exact le_rfl
  have hsum_ltilde : ∑ j : p, ltilde j ≤ C :=
    (Finset.sum_le_sum fun j _ ↦ hγ₀_box.1 j).trans hγ₀_sum
  obtain ⟨γhat, ⟨hγ1, hγ2, hγ3⟩, hγmin, hcard⟩ :=
    box_isls_sparse (X * Matrix.diagonal s) y ltilde utilde hltilde_le hsum_ltilde
  let βhat : p → ℝ := fun j ↦ s j * γhat j
  have hβhat_box : ℓ ≤ βhat ∧ βhat ≤ u := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [βhat, s] <;> split_ifs with h
    · have h1 := hγ1 j; simp only [ltilde, h, ite_true] at h1
      simpa using (le_max_left (ℓ j) 0).trans h1
    · have h2 := hγ2 j; simp only [utilde, h, ite_false] at h2
      have h2' : ℓ j ≤ -γhat j := by linarith
      simpa using h2'
    · have h2 := hγ2 j; simp only [utilde, h, ite_true] at h2; simpa using h2
    · have h1 := hγ1 j; simp only [ltilde, h, ite_false] at h1
      have h1' : -γhat j ≤ u j := by linarith [(le_max_left (-u j) 0).trans h1]
      simpa using h1'
  have hβhat_l1 : l1Norm βhat ≤ C := by
    rw [l1Norm_apply]
    have hγ_nonneg : ∀ j : p, 0 ≤ γhat j := fun j ↦ (hltilde0 j).trans (hγ1 j)
    have habs : ∀ j : p, |βhat j| = γhat j := fun j ↦ by
      dsimp only [βhat, s]
      split_ifs <;> simp [abs_of_nonneg (hγ_nonneg j)]
    simp_rw [habs]
    exact hγ3
  have hβhat_ls : leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β₀ := by
    have hls := hγmin γ₀ hγ₀_box.1 hγ₀_box.2 hγ₀_sum
    rw [leastSquaresLoss_apply, leastSquaresLoss_apply,
      mul_diagonal_sign_mulVec_cancel X s hs_sq β₀,
      mul_diagonal_sign_mulVec X s γhat] at hls
    rw [leastSquaresLoss_apply, leastSquaresLoss_apply]
    exact hls
  refine ⟨βhat, (isBoxLassoSol_iff).mpr ⟨hβhat_box, fun β g1 g2 ↦ ?_⟩, ?_⟩
  · have h1 : lassoLoss X y lam βhat ≤ lassoLoss X y lam β₀ := by
      rw [lassoLoss_apply, lassoLoss_apply, ← l1Norm_apply, ← l1Norm_apply]
      have hlam_le := mul_le_mul_of_nonneg_left hβhat_l1 hlam
      linarith
    exact h1.trans (hminOn fun j _ ↦ ⟨g1 j, g2 j⟩)
  · have hsub : boxLassoInteriorSupport ℓ u βhat ⊆ bvlsInteriorSupport ltilde utilde γhat := by
      intro j hj
      obtain ⟨hne0, hℓj, huj⟩ := (mem_boxLassoInteriorSupport_iff).mp hj
      rw [mem_bvlsInteriorSupport_iff]
      have hγ_pos : 0 < γhat j := lt_of_le_of_ne ((hltilde0 j).trans (hγ1 j))
        (fun h0 ↦ hne0 (by simp [βhat, ← h0]))
      dsimp only [ltilde, utilde]
      by_cases h : 0 ≤ β₀ j
      · have hβeq : βhat j = γhat j := by simp [βhat, s, h]
        rw [hβeq] at hℓj huj
        simp only [h, ite_true]
        exact ⟨max_lt hℓj hγ_pos, huj⟩
      · have hβeq : βhat j = -γhat j := by simp [βhat, s, h]
        rw [hβeq] at hℓj huj
        simp only [h, ite_false]
        exact ⟨max_lt (by linarith) hγ_pos, by linarith⟩
    exact (Finset.card_le_card hsub).trans (hcard.trans_eq (rank_mul_diagonal_sign X s hs_sq))

end BoxConstrainedLasso

end Papers.arxiv_2410_03014
