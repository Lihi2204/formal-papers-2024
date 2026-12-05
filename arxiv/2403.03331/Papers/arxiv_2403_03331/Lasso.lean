module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.GradientResidualContraction
public import Papers.arxiv_2403_03331.Relaxations

/-!
# Lasso Optimization and Performance Verification of ISTA and FISTA

Formalizes the $\ell_1$-regularized least-squares (Lasso) problem, its coordinatewise subgradient
optimality characterization and epigraph parametric quadratic program reformulation, the iterative
soft-thresholding algorithm (ISTA) and fast iterative soft-thresholding algorithm (FISTA) with their
primitive-step and semidefinite relaxation encodings, contraction and residual monotonicity bounds,
unregularized least-squares warm-starting, branch-and-bound optimality gap metrics, and concrete
two-dimensional witnesses comparing ISTA and FISTA residuals across iterations.

## Main declarations

In `namespace Papers.arxiv_2403_03331`:
- **Lasso objective, convexity, subdifferential optimality & epigraph QP**:
  `lassoObj`, `lassoObj_eq_qpObj`, `lassoGradSmooth`, `half_norm_mulVec_add_sub_sq`,
  `IsLassoOptimal`, `convexOn_lassoObj`, `strictConvexOn_lassoObj_of_posDef`,
  `eq_of_isLassoOptimal_of_posDef`, `existsUnique_isLassoOptimal_of_posDef`, `IsLassoSubgradOpt`,
  `isLassoOptimal_iff_isLassoSubgradOpt`, `lassoEpigraphP`, `lassoEpigraphQ`, `lassoEpigraphA`,
  `posSemidef_lassoEpigraphP`, `isQPFeasible_lassoEpigraphA_iff`,
  `isPQPFeasible_lassoEpigraphA_iff`, `qpObj_lassoEpigraph_sumElim`,
  `isLassoOptimal_iff_isQPPrimalOpt_lassoEpigraph`,
  `isLassoOptimal_iff_isPQPOptimal_lassoEpigraph`,
  `isLassoOptimal_inl_of_isQPPrimalOpt_lassoEpigraph`.
- **ISTA operator, primitive & SDP encodings, fixed-point optimality & contraction**:
  `istaGradStep`, `istaGradStep_eq_gradStepVec`, `isAffineStep_istaGradStep_iff`, `istaStep`,
  `isCoordProxMin_istaStep_iff`, `eq_istaStep_iff_exists_primitiveSteps`,
  `istaStep_eq_operatorChain`, `exists_sdpLift_of_eq_istaStep`,
  `isFixedPt_istaStep_iff_isLassoSubgradOpt`, `isFixedPt_istaStep_iff_isLassoOptimal`,
  `norm_istaGradStep_sub_le`, `norm_istaStep_sub_le`, `vpResidualSq_istaStep_succ_le_of_mul_le`,
  `vpResidualSq_istaStep_succ_le`, `norm_istaStep_iterate_sub_le_of_isLassoOptimal`,
  `vpResidualSq_istaStep_le_of_isLassoOptimal`, `tendsto_istaStep_iterate_of_isLassoOptimal`.
- **FISTA Beck–Teboulle sequence, primitive & Nesterov encodings, and fixed points**:
  `fistaBeta`, `one_le_fistaBeta`, `fistaBeta_pos`, `fistaBeta_strictMono`,
  `fistaBeta_succ_sq_sub`, `half_add_two_le_fistaBeta`, `fistaMomentum`, `fistaMomentum_bounds`,
  `fistaStep`, `fistaRollout`, `fistaIter`, `fistaResidualSq`,
  `eq_fistaStep_zero_lam_iff_isAffineStep_nesterov`, `eq_fistaStep_iff_primitiveSteps`,
  `exists_sdpLift_of_eq_fistaStep`, `fistaRollout_diag_one`, `fistaIter_diag_two`,
  `fistaResidualSq_diag_one_eq_vpResidualSq`, `fistaResidualSq_diag_two_eq_vpResidualSq`,
  `isFixedPt_fistaStep_iff_isLassoOptimal`, `fistaRollout_eq_of_isLassoOptimal`.
- **Warm-start least squares, solver optimality gap & `Fin 2` comparison witnesses**:
  `lassoLSWarmStart`, `mulVec_lassoLSWarmStart`, `isLassoOptimal_zero_iff_eq_lassoLSWarmStart`,
  `forall_half_norm_sub_sq_le_iff_eq_lassoLSWarmStart`, `lassoSolverOptGap`,
  `lassoSolverOptGap_bounds`, `lassoSolverOptGap_eq_zero_iff`, `lassoSolverOptGap_soundness`,
  `lassoSolverOptGap_mono`, `lasso_optimality_witnesses_fin2`, `ista_vs_fista_comparison_fin2`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{sec:lasso_exp}`, `\label{prob:pqp}` (lines 207–226, 1437–1445):
  `lassoObj`, `lassoGradSmooth`, `IsLassoOptimal`, `convexOn_lassoObj`, `IsLassoSubgradOpt`,
  `isLassoOptimal_iff_isLassoSubgradOpt`, `lassoEpigraphP`, `lassoEpigraphQ`, `lassoEpigraphA`,
  `isLassoOptimal_iff_isQPPrimalOpt_lassoEpigraph`, `isLassoOptimal_iff_isPQPOptimal_lassoEpigraph`.
- `\label{alg:ista}` (lines 1448–1460): `istaGradStep`, `istaStep`, `isCoordProxMin_istaStep_iff`,
  `eq_istaStep_iff_exists_primitiveSteps`, `exists_sdpLift_of_eq_istaStep`,
  `isFixedPt_istaStep_iff_isLassoOptimal`, `norm_istaStep_sub_le`, `vpResidualSq_istaStep_succ_le`.
- `\label{alg:fista}` (lines 1462–1476): `fistaBeta`, `fistaMomentum`, `fistaStep`, `fistaRollout`,
  `fistaIter`, `fistaResidualSq`, `eq_fistaStep_zero_lam_iff_isAffineStep_nesterov`,
  `eq_fistaStep_iff_primitiveSteps`, `exists_sdpLift_of_eq_fistaStep`, `fistaIter_diag_two`,
  `isFixedPt_fistaStep_iff_isLassoOptimal`.
- Warm start, global solver gap, `\label{tab:lasso_results}` (lines 1478–1515,
  2791–2840): `lassoLSWarmStart`, `forall_half_norm_sub_sq_le_iff_eq_lassoLSWarmStart`,
  `lassoSolverOptGap`, `lassoSolverOptGap_soundness`, `lasso_optimality_witnesses_fin2`,
  `ista_vs_fista_comparison_fin2`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. Lasso Problem, Convexity, Subdifferential Optimality, and Epigraph QP -/

section LassoProblem
private lemma isSymm_transpose_mul_self {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
private lemma posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A
private lemma subgrad_of_quad_abs_ineq {g C lam x₀ : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 ≤ s * g + (1 / 2 : ℝ) * C * s ^ 2 + lam * (|x₀ + s| - |x₀|)) :
    (x₀ = 0 → |g| ≤ lam) ∧ (0 < x₀ → g = -lam) ∧ (x₀ < 0 → g = lam) := by
  have hbound : ∀ δ a : ℝ, 0 < δ →
      (∀ s : ℝ, 0 < s → s < δ → 0 ≤ s * a + (1 / 2 : ℝ) * C * s ^ 2) → 0 ≤ a := by
    intro δ a hδ hsa; by_contra hlt; push Not at hlt
    let s : ℝ := min (δ / 2) ((-a) / (C + 1))
    have hs_pos : 0 < s := lt_min (half_pos hδ) (div_pos (by linarith) (by linarith))
    have hs_lt : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hCs : C * s ≤ -a := by
      have h1 : s * (C + 1) ≤ -a := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      nlinarith
    have hdiv : 0 ≤ a + (1 / 2 : ℝ) * (C * s) :=
      nonneg_of_mul_nonneg_right (by linarith [hsa s hs_pos hs_lt]) hs_pos
    linarith
  refine ⟨fun hx0 ↦ ?_, fun hxpos ↦ ?_, fun hxneg ↦ ?_⟩
  · subst hx0
    have h1 := hbound 1 (g + lam) one_pos fun s hs _ ↦ by
      have h0 := h s; rw [zero_add, abs_zero, sub_zero, abs_of_pos hs] at h0; linarith
    have h2 := hbound 1 (-g + lam) one_pos fun s hs _ ↦ by
      have h0 := h (-s); rw [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos hs] at h0; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 := hbound x₀ (g + lam) hxpos fun s hs _ ↦ by
      have h0 := h s; rw [abs_of_pos (by linarith), abs_of_pos hxpos] at h0; linarith
    have h2 := hbound x₀ (-(g + lam)) hxpos fun s hs hslt ↦ by
      have h0 := h (-s); rw [abs_of_pos (by linarith), abs_of_pos hxpos] at h0; linarith
    linarith
  · have h1 := hbound (-x₀) (g - lam) (by linarith) fun s hs hslt ↦ by
      have h0 := h s; rw [abs_of_neg (by linarith), abs_of_neg hxneg] at h0; linarith
    have h2 := hbound (-x₀) (-(g - lam)) (by linarith) fun s hs _ ↦ by
      have h0 := h (-s); rw [abs_of_neg (by linarith), abs_of_neg hxneg] at h0; linarith
    linarith
section ObjectiveAndSubgrad
variable {m n : Type*} [Fintype m] [Fintype n]
/-- $\ell_1$-regularized least-squares (Lasso) objective. -/
noncomputable def lassoObj (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 + lam * ∑ j : n, |x j|
lemma lassoObj_def (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) :
    lassoObj A b lam x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 + lam * ∑ j : n, |x j| := rfl
@[simp, grind =] lemma lassoObj_zero_right (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    lassoObj A b lam 0 = (1 / 2 : ℝ) * ‖WithLp.toLp 2 b‖ ^ 2 := by
  rw [lassoObj_def, Matrix.mulVec_zero, zero_sub, WithLp.toLp_neg, norm_neg]; simp
@[simp, grind =] lemma lassoObj_zero_lam (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    lassoObj A b 0 x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 := by simp [lassoObj_def]
/-- Dot-product expansion of `lassoObj A b lam x`. -/
theorem lassoObj_eq_dotProduct (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) :
    lassoObj A b lam x = (1 / 2 : ℝ) * ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) + lam * ∑ j : n, |x j| := by
  rw [lassoObj_def, norm_toLp_two_sq_eq_dotProduct]
/-- For `0 ≤ lam`, `lassoObj A b lam x` is nonnegative. -/
theorem lassoObj_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    0 ≤ lassoObj A b lam x :=
  add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
/-- Exact decomposition of `lassoObj` into `Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x`,
`(1 / 2) * (b ⬝ᵥ b)`, and `lam * ∑ j, |x j|`. -/
theorem lassoObj_eq_qpObj (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) :
    lassoObj A b lam x = Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x +
      (1 / 2 : ℝ) * (b ⬝ᵥ b) + lam * ∑ j : n, |x j| := by
  rw [lassoObj_eq_dotProduct, Optimization.qpObj_def]
  have hquad : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hlin : (Aᵀ *ᵥ b) ⬝ᵥ x = b ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  rw [hquad, neg_dotProduct, hlin, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (A *ᵥ x) b]; ring
/-- Continuity of `lassoObj A b lam` on `n → ℝ`. -/
theorem continuous_lassoObj (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    Continuous (lassoObj A b lam) := by
  rw [show lassoObj A b lam = _ from funext (lassoObj_eq_qpObj A b lam)]
  exact ((Optimization.continuous_qpObj _ _).add continuous_const).add
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).abs))
/-- Gradient `(Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b` of `(1 / 2) ‖A x - b‖₂²`. -/
def lassoGradSmooth (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : n → ℝ :=
  (Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b
lemma lassoGradSmooth_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    lassoGradSmooth A b x = (Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b := rfl
@[simp, grind =] lemma lassoGradSmooth_apply (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (j : n) :
    lassoGradSmooth A b x j = ((Aᵀ * A) *ᵥ x) j - (Aᵀ *ᵥ b) j := rfl
@[simp, grind =] lemma lassoGradSmooth_zero (A : Matrix m n ℝ) (b : m → ℝ) :
    lassoGradSmooth A b 0 = -(Aᵀ *ᵥ b) := by simp [lassoGradSmooth_def]
/-- Factored residual form `Aᵀ *ᵥ (A *ᵥ x - b)` of `lassoGradSmooth A b x`. -/
theorem lassoGradSmooth_eq_transpose_mulVec (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    lassoGradSmooth A b x = Aᵀ *ᵥ (A *ᵥ x - b) := by
  rw [lassoGradSmooth_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
/-- Exact second-order quadratic expansion of `(1 / 2) ‖A x - b‖₂²` around `x`. -/
theorem half_norm_mulVec_add_sub_sq (A : Matrix m n ℝ) (b : m → ℝ) (x d : n → ℝ) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (x + d) - b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 =
      d ⬝ᵥ lassoGradSmooth A b x + (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ d)‖ ^ 2 := by
  rw [norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct,
    norm_toLp_two_sq_eq_dotProduct, lassoGradSmooth_eq_transpose_mulVec]
  have hsplit : A *ᵥ (x + d) - b = (A *ᵥ x - b) + A *ᵥ d := by rw [Matrix.mulVec_add]; abel
  have hcross : d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x - b)) = (A *ᵥ d) ⬝ᵥ (A *ᵥ x - b) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, hcross,
    dotProduct_comm (A *ᵥ x - b) (A *ᵥ d)]; ring
/-- Global optimality predicate `∀ y, lassoObj A b lam x ≤ lassoObj A b lam y` for Lasso. -/
def IsLassoOptimal (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) : Prop :=
  ∀ y : n → ℝ, lassoObj A b lam x ≤ lassoObj A b lam y
lemma isLassoOptimal_def (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) :
    IsLassoOptimal A b lam x = ∀ y : n → ℝ, lassoObj A b lam x ≤ lassoObj A b lam y := rfl
@[simp, grind =] lemma isLassoOptimal_iff {A : Matrix m n ℝ} {b : m → ℝ} {lam : ℝ} {x : n → ℝ} :
    IsLassoOptimal A b lam x ↔ ∀ y : n → ℝ, lassoObj A b lam x ≤ lassoObj A b lam y := Iff.rfl
/-- Equivalence between `IsLassoOptimal A b lam x` and `IsMinOn (lassoObj A b lam) Set.univ x`. -/
theorem isLassoOptimal_iff_isMinOn {A : Matrix m n ℝ} {b : m → ℝ} {lam : ℝ} {x : n → ℝ} :
    IsLassoOptimal A b lam x ↔ IsMinOn (lassoObj A b lam) Set.univ x :=
  ⟨fun h y _ ↦ h y, fun h y ↦ h (Set.mem_univ y)⟩
private lemma convexOn_l1_penalty {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun x : n → ℝ ↦ lam * ∑ j : n, |x j|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_comm a lam, mul_comm b lam, mul_assoc lam a, mul_assoc lam b,
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
/-- Convexity of `lassoObj A b lam` on `Set.univ` whenever `0 ≤ lam`. -/
theorem convexOn_lassoObj {lam : ℝ} (hlam : 0 ≤ lam) (A : Matrix m n ℝ) (b : m → ℝ) :
    ConvexOn ℝ Set.univ (lassoObj A b lam) := by
  rw [show lassoObj A b lam = _ from funext (lassoObj_eq_qpObj A b lam)]
  exact ((Optimization.convexOn_qpObj_of_posSemidef (posSemidef_transpose_mul_self A)
    (-(Aᵀ *ᵥ b))).add_const _).add (convexOn_l1_penalty hlam)
/-- Strict convexity of `lassoObj A b lam` on `Set.univ` when `(Aᵀ * A).PosDef` and `0 ≤ lam`. -/
theorem strictConvexOn_lassoObj_of_posDef {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) {lam : ℝ}
    (hlam : 0 ≤ lam) (b : m → ℝ) :
    StrictConvexOn ℝ Set.univ (lassoObj A b lam) := by
  have hfun : lassoObj A b lam = fun x ↦ Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x +
      ((1 / 2 : ℝ) * (b ⬝ᵥ b) + lam * ∑ j : n, |x j|) :=
    funext fun x ↦ by rw [lassoObj_eq_qpObj, add_assoc]
  rw [hfun]
  exact (Optimization.strictConvexOn_qpObj_of_posDef hA (-(Aᵀ *ᵥ b))).add_convexOn
    ((convexOn_const _ convex_univ).add (convexOn_l1_penalty hlam))
/-- Uniqueness of global Lasso minimizers when `(Aᵀ * A).PosDef` and `0 ≤ lam`. -/
theorem eq_of_isLassoOptimal_of_posDef {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) {lam : ℝ}
    (hlam : 0 ≤ lam) {b : m → ℝ} {x y : n → ℝ} (hx : IsLassoOptimal A b lam x)
    (hy : IsLassoOptimal A b lam y) : x = y :=
  (strictConvexOn_lassoObj_of_posDef hA hlam b).eq_of_isMinOn
    (isLassoOptimal_iff_isMinOn.mp hx) (isLassoOptimal_iff_isMinOn.mp hy)
    (Set.mem_univ x) (Set.mem_univ y)
/-- Existence and uniqueness of a global Lasso minimizer when `(Aᵀ * A).PosDef` and `0 ≤ lam`. -/
theorem existsUnique_isLassoOptimal_of_posDef {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) {lam : ℝ}
    (hlam : 0 ≤ lam) (b : m → ℝ) :
    ∃! x : n → ℝ, IsLassoOptimal A b lam x := by
  let S : Set (n → ℝ) := {x | lassoObj A b lam x ≤ lassoObj A b lam 0}
  have hsub : S ⊆ {x | Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x ≤
      lassoObj A b lam 0 - (1 / 2 : ℝ) * (b ⬝ᵥ b)} := fun x hx ↦ by
    change Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x ≤ _
    have hx' : lassoObj A b lam x ≤ lassoObj A b lam 0 := hx
    rw [lassoObj_eq_qpObj] at hx'
    have hpen : 0 ≤ lam * ∑ j : n, |x j| :=
      mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith
  have hcomp : IsCompact S :=
    (Optimization.isCompact_qpSublevel_of_posDef hA (-(Aᵀ *ᵥ b)) _).of_isClosed_subset
      (isClosed_le (continuous_lassoObj A b lam) continuous_const) hsub
  have h0S : (0 : n → ℝ) ∈ S := show lassoObj A b lam 0 ≤ lassoObj A b lam 0 from le_rfl
  obtain ⟨xStar, -, hmin⟩ :=
    hcomp.exists_isMinOn ⟨0, h0S⟩ (continuous_lassoObj A b lam).continuousOn
  have hxStar : IsLassoOptimal A b lam xStar := fun y ↦ by
    by_cases hy : lassoObj A b lam y ≤ lassoObj A b lam 0
    · exact hmin hy
    · push Not at hy; exact (hmin h0S).trans hy.le
  exact ⟨xStar, hxStar, fun y hy ↦ eq_of_isLassoOptimal_of_posDef hA hlam hy hxStar⟩
/-- Coordinatewise first-order subdifferential optimality condition for the Lasso objective. -/
def IsLassoSubgradOpt (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) : Prop :=
  ∀ j : n, (x j = 0 → |lassoGradSmooth A b x j| ≤ lam) ∧
    (0 < x j → lassoGradSmooth A b x j = -lam) ∧ (x j < 0 → lassoGradSmooth A b x j = lam)
lemma isLassoSubgradOpt_def (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x : n → ℝ) :
    IsLassoSubgradOpt A b lam x = ∀ j : n, (x j = 0 → |lassoGradSmooth A b x j| ≤ lam) ∧
      (0 < x j → lassoGradSmooth A b x j = -lam) ∧ (x j < 0 → lassoGradSmooth A b x j = lam) := rfl
@[simp, grind =] lemma isLassoSubgradOpt_iff {A : Matrix m n ℝ} {b : m → ℝ} {lam : ℝ}
    {x : n → ℝ} : IsLassoSubgradOpt A b lam x ↔ ∀ j : n,
      (x j = 0 → |lassoGradSmooth A b x j| ≤ lam) ∧
        (0 < x j → lassoGradSmooth A b x j = -lam) ∧
        (x j < 0 → lassoGradSmooth A b x j = lam) := Iff.rfl
/-- **First-order subdifferential optimality theorem for Lasso**: when `0 ≤ lam`, `x` globally
minimizes `lassoObj A b lam` if and only if `IsLassoSubgradOpt A b lam x` holds. -/
theorem isLassoOptimal_iff_isLassoSubgradOpt {A : Matrix m n ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) {x : n → ℝ} :
    IsLassoOptimal A b lam x ↔ IsLassoSubgradOpt A b lam x := by
  rw [isLassoOptimal_iff, isLassoSubgradOpt_iff]
  refine ⟨fun hopt j ↦ ?_, fun hsub y ↦ ?_⟩
  · classical
    let e : n → ℝ := Pi.single j 1
    let C : ℝ := ‖WithLp.toLp 2 (A *ᵥ e)‖ ^ 2
    refine subgrad_of_quad_abs_ineq (C := C) (sq_nonneg _) fun s ↦ ?_
    have hexp := half_norm_mulVec_add_sub_sq A b x (s • e)
    have hmin := hopt (x + s • e)
    rw [lassoObj_def, lassoObj_def] at hmin
    have hdot : (s • e) ⬝ᵥ lassoGradSmooth A b x = s * lassoGradSmooth A b x j := by
      simp [e, smul_dotProduct]
    have hnorm : ‖WithLp.toLp 2 (A *ᵥ (s • e))‖ ^ 2 = s ^ 2 * C := by
      rw [Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hl1 : lam * ∑ i : n, |(x + s • e) i| - lam * ∑ i : n, |x i| =
        lam * (|x j + s| - |x j|) := by
      rw [← mul_sub]; congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have herase : ∑ i ∈ Finset.univ.erase j, (|(x + s • e) i| - |x i|) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase, add_zero]; simp [e]
    linarith
  · have hexp := half_norm_mulVec_add_sub_sq A b x (y - x)
    rw [add_sub_cancel] at hexp
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x))‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have hcoord : 0 ≤ (y - x) ⬝ᵥ lassoGradSmooth A b x +
        lam * ((∑ j : n, |y j|) - ∑ j : n, |x j|) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      obtain ⟨h0, hpos, hneg⟩ := hsub j
      simp only [Pi.sub_apply]
      rcases lt_trichotomy (x j) 0 with hxj | hxj | hxj
      · rw [hneg hxj, abs_of_neg hxj]; nlinarith [neg_abs_le (y j)]
      · rw [hxj, sub_zero, abs_zero, sub_zero]
        have hmul : -(y j * lassoGradSmooth A b x j) ≤ |y j| * lam :=
          (neg_le_abs _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left (h0 hxj) (abs_nonneg _)))
        linarith
      · rw [hpos hxj, abs_of_pos hxj]; nlinarith [le_abs_self (y j)]
    rw [lassoObj_def, lassoObj_def]; linarith
end ObjectiveAndSubgrad
section EpigraphQP
section EpigraphDefs
variable {m n : Type*} [Fintype m]
/-- Block-diagonal Hessian `[[Aᵀ * A, 0], [0, 0]]` on `n ⊕ n` for the Lasso epigraph QP. -/
def lassoEpigraphP (A : Matrix m n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks (Aᵀ * A) 0 0 0
lemma lassoEpigraphP_def (A : Matrix m n ℝ) :
    lassoEpigraphP A = Matrix.fromBlocks (Aᵀ * A) 0 0 0 := rfl
@[simp, grind =] lemma lassoEpigraphP_inl_inl (A : Matrix m n ℝ) (i j : n) :
    lassoEpigraphP A (Sum.inl i) (Sum.inl j) = (Aᵀ * A) i j := rfl
@[simp, grind =] lemma lassoEpigraphP_inl_inr (A : Matrix m n ℝ) (i j : n) :
    lassoEpigraphP A (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma lassoEpigraphP_inr_inl (A : Matrix m n ℝ) (i j : n) :
    lassoEpigraphP A (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] lemma lassoEpigraphP_inr_inr (A : Matrix m n ℝ) (i j : n) :
    lassoEpigraphP A (Sum.inr i) (Sum.inr j) = 0 := rfl
/-- Positive semidefiniteness of the epigraph Hessian `lassoEpigraphP A`. -/
theorem posSemidef_lassoEpigraphP [Finite n] (A : Matrix m n ℝ) :
    (lassoEpigraphP A).PosSemidef := by
  have hfac : lassoEpigraphP A =
      (Matrix.fromCols A (0 : Matrix m n ℝ))ᵀ * Matrix.fromCols A (0 : Matrix m n ℝ) := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  exact hfac ▸ posSemidef_transpose_mul_self _

/-- Linear cost vector `Sum.elim (-(Aᵀ *ᵥ b)) (fun _ ↦ lam)` for the Lasso epigraph QP. -/
def lassoEpigraphQ (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) : n ⊕ n → ℝ :=
  Sum.elim (-(Aᵀ *ᵥ b)) (fun _ : n ↦ lam)
lemma lassoEpigraphQ_def (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    lassoEpigraphQ A b lam = Sum.elim (-(Aᵀ *ᵥ b)) (fun _ : n ↦ lam) := rfl
@[simp, grind =] lemma lassoEpigraphQ_inl (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (j : n) :
    lassoEpigraphQ A b lam (Sum.inl j) = -(Aᵀ *ᵥ b) j := rfl
@[simp, grind =] lemma lassoEpigraphQ_inr (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (j : n) :
    lassoEpigraphQ A b lam (Sum.inr j) = lam := rfl
end EpigraphDefs

/-- Epigraph constraint matrix `[[I, -I], [-I, -I]]` encoding `-u ≤ x ≤ u`. -/
def lassoEpigraphA (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 1 (-1) (-1) (-1)
lemma lassoEpigraphA_def (n : Type*) [DecidableEq n] :
    lassoEpigraphA n = Matrix.fromBlocks 1 (-1) (-1) (-1) := rfl
@[simp, grind =] lemma lassoEpigraphA_inl_inl (n : Type*) [DecidableEq n] (i j : n) :
    lassoEpigraphA n (Sum.inl i) (Sum.inl j) = (1 : Matrix n n ℝ) i j := rfl
@[simp, grind =] lemma lassoEpigraphA_inl_inr (n : Type*) [DecidableEq n] (i j : n) :
    lassoEpigraphA n (Sum.inl i) (Sum.inr j) = (-1 : Matrix n n ℝ) i j := rfl
@[simp, grind =] lemma lassoEpigraphA_inr_inl (n : Type*) [DecidableEq n] (i j : n) :
    lassoEpigraphA n (Sum.inr i) (Sum.inl j) = (-1 : Matrix n n ℝ) i j := rfl
@[simp, grind =] lemma lassoEpigraphA_inr_inr (n : Type*) [DecidableEq n] (i j : n) :
    lassoEpigraphA n (Sum.inr i) (Sum.inr j) = (-1 : Matrix n n ℝ) i j := rfl

section EpigraphTheorems
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Evaluation of the epigraph QP objective on `Sum.elim x u` up to `(1 / 2) * (b ⬝ᵥ b)`. -/
theorem qpObj_lassoEpigraph_sumElim (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (x u : n → ℝ) :
    Optimization.qpObj (lassoEpigraphP A) (lassoEpigraphQ A b lam) (Sum.elim x u) +
        (1 / 2 : ℝ) * (b ⬝ᵥ b) =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 + lam * ∑ j : n, u j := by
  have hbase := lassoObj_eq_qpObj A b 0 x
  rw [lassoObj_zero_lam, Optimization.qpObj_def] at hbase
  rw [Optimization.qpObj_def, lassoEpigraphP_def, lassoEpigraphQ_def, Matrix.fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, dotProduct_zero]
  have hu : (fun _ : n ↦ lam) ⬝ᵥ u = lam * ∑ j : n, u j := by simp [dotProduct, Finset.mul_sum]
  rw [hu]
  linarith

section WithDecidableEq
variable [DecidableEq n]

/-- Feasibility of `Sum.elim x u` for `lassoEpigraphA n *ᵥ z ≤ 0` holds iff `-u ≤ x ≤ u`. -/
theorem isQPFeasible_lassoEpigraphA_iff (x u : n → ℝ) :
    Optimization.IsQPFeasible (lassoEpigraphA n) 0 (Sum.elim x u) ↔
      ∀ j : n, -u j ≤ x j ∧ x j ≤ u j := by
  rw [Optimization.isQPFeasible_iff, Sum.forall]
  simp only [lassoEpigraphA_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.one_mulVec, Matrix.neg_mulVec, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
    Pi.zero_apply]
  refine ⟨fun ⟨h1, h2⟩ j ↦ ⟨by linarith [h2 j], by linarith [h1 j]⟩,
    fun h ↦ ⟨fun j ↦ by linarith [(h j).2], fun j ↦ by linarith [(h j).1]⟩⟩

/-- Extended-box `IsPQPFeasible` characterization of the epigraph constraints `-u ≤ x ≤ u`. -/
theorem isPQPFeasible_lassoEpigraphA_iff (x u : n → ℝ) :
    IsPQPFeasible (lassoEpigraphA n) (fun _ ↦ ⊥) 0 (Sum.elim x u) ↔
      ∀ j : n, -u j ≤ x j ∧ x j ≤ u j := by
  have h0 : (0 : n ⊕ n → EReal) = fun i ↦ ((0 : n ⊕ n → ℝ) i : EReal) := rfl
  rw [h0, isPQPFeasible_bot_coe_iff (lassoEpigraphA n) 0, isQPFeasible_lassoEpigraphA_iff]

private lemma isQPFeasible_lassoEpigraphA_abs (y : n → ℝ) :
    Optimization.IsQPFeasible (lassoEpigraphA n) 0 (Sum.elim y fun j ↦ |y j|) :=
  (isQPFeasible_lassoEpigraphA_iff y _).mpr fun j ↦ ⟨neg_abs_le (y j), le_abs_self (y j)⟩

/-- **Epigraph QP primal optimality equivalence**: for `0 ≤ lam`, `x` globally minimizes
`lassoObj A b lam` iff `Sum.elim x (fun j ↦ |x j|)` satisfies `Optimization.IsQPPrimalOpt` for
`(lassoEpigraphP A, lassoEpigraphQ A b lam, lassoEpigraphA n, 0)`. -/
theorem isLassoOptimal_iff_isQPPrimalOpt_lassoEpigraph {A : Matrix m n ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (x : n → ℝ) :
    IsLassoOptimal A b lam x ↔ Optimization.IsQPPrimalOpt (lassoEpigraphP A)
      (lassoEpigraphQ A b lam) (lassoEpigraphA n) 0 (Sum.elim x fun j ↦ |x j|) := by
  rw [isLassoOptimal_iff, Optimization.isQPPrimalOpt_iff]
  refine ⟨fun hopt ↦ ⟨isQPFeasible_lassoEpigraphA_abs x, fun z hz ↦ ?_⟩, fun ⟨_, hqp⟩ y ↦ ?_⟩
  · have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
    rw [hz_eq] at hz ⊢
    have hbounds := (isQPFeasible_lassoEpigraphA_iff _ _).mp hz
    have hmul_le : lam * ∑ j : n, |(z ∘ Sum.inl) j| ≤ lam * ∑ j : n, (z ∘ Sum.inr) j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ abs_le.mpr (hbounds j)) hlam
    have hopt_z := hopt (z ∘ Sum.inl); rw [lassoObj_def, lassoObj_def] at hopt_z
    linarith [qpObj_lassoEpigraph_sumElim A b lam x (fun j ↦ |x j|),
      qpObj_lassoEpigraph_sumElim A b lam (z ∘ Sum.inl) (z ∘ Sum.inr)]
  · rw [lassoObj_def, lassoObj_def]
    linarith [hqp _ (isQPFeasible_lassoEpigraphA_abs y),
      qpObj_lassoEpigraph_sumElim A b lam x (fun j ↦ |x j|),
      qpObj_lassoEpigraph_sumElim A b lam y (fun j ↦ |y j|)]

/-- **Extended-box PQP optimality equivalence** for the Lasso epigraph reformulation (`0 ≤ lam`). -/
theorem isLassoOptimal_iff_isPQPOptimal_lassoEpigraph {A : Matrix m n ℝ} {b : m → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (x : n → ℝ) :
    IsLassoOptimal A b lam x ↔ IsPQPOptimal (lassoEpigraphP A) (lassoEpigraphQ A b lam)
      (lassoEpigraphA n) (fun _ ↦ ⊥) 0 (Sum.elim x fun j ↦ |x j|) := by
  have h0 : (0 : n ⊕ n → EReal) = fun i ↦ ((0 : n ⊕ n → ℝ) i : EReal) := rfl
  rw [h0, isPQPOptimal_bot_coe_iff _ _ _ 0, isLassoOptimal_iff_isQPPrimalOpt_lassoEpigraph hlam]

/-- Primal recovery from any optimal solution `z : n ⊕ n → ℝ` of the Lasso epigraph QP (`0 ≤ lam`),
with exact slack tightness `z ∘ Sum.inr = fun j ↦ |z (Sum.inl j)|` whenever `0 < lam`. -/
theorem isLassoOptimal_inl_of_isQPPrimalOpt_lassoEpigraph {A : Matrix m n ℝ} {b : m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {z : n ⊕ n → ℝ}
    (hz : Optimization.IsQPPrimalOpt (lassoEpigraphP A) (lassoEpigraphQ A b lam)
      (lassoEpigraphA n) 0 z) :
    IsLassoOptimal A b lam (z ∘ Sum.inl) ∧
      (0 < lam → z ∘ Sum.inr = fun j ↦ |z (Sum.inl j)|) := by
  let x : n → ℝ := z ∘ Sum.inl; let u : n → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x u := (Sum.elim_comp_inl_inr z).symm
  have habs : ∀ j : n, |x j| ≤ u j := fun j ↦
    abs_le.mpr (((isQPFeasible_lassoEpigraphA_iff x u).mp (hz_eq ▸ hz.feasible)) j)
  refine ⟨fun y ↦ ?_, fun hpos ↦ ?_⟩
  · have hle := hz.le_of_feasible (isQPFeasible_lassoEpigraphA_abs y); rw [hz_eq] at hle
    have hpen : lam * ∑ j : n, |x j| ≤ lam * ∑ j : n, u j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ habs j) hlam
    rw [lassoObj_def, lassoObj_def]
    linarith [qpObj_lassoEpigraph_sumElim A b lam x u,
      qpObj_lassoEpigraph_sumElim A b lam y (fun j ↦ |y j|)]
  · have hle := hz.le_of_feasible (isQPFeasible_lassoEpigraphA_abs x); rw [hz_eq] at hle
    have hzu := qpObj_lassoEpigraph_sumElim A b lam x u
    have hx_val := qpObj_lassoEpigraph_sumElim A b lam x (fun j ↦ |x j|)
    have hsum_le : ∑ j : n, u j ≤ ∑ j : n, |x j| :=
      le_of_mul_le_mul_left (by linarith : lam * ∑ j : n, u j ≤ lam * ∑ j : n, |x j|) hpos
    have hdiff_zero : ∑ j : n, (u j - |x j|) = 0 :=
      le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
        (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (habs j))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (habs j)).mp hdiff_zero
    ext j; exact sub_eq_zero.mp (hall j (Finset.mem_univ j))

end WithDecidableEq
end EpigraphTheorems
end EpigraphQP
end LassoProblem

/-! ### 2. ISTA Operator, Primitive & SDP Encodings, Fixed-Point Optimality, and Contraction -/

section ISTA
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

section ISTADefs
variable (A : Matrix m n ℝ)

/-- Forward least-squares gradient step `(1 - t • (Aᵀ * A)) *ᵥ z + t • (Aᵀ *ᵥ b)`. -/
def istaGradStep (t : ℝ) (b : m → ℝ) (z : n → ℝ) : n → ℝ :=
  (1 - t • (Aᵀ * A)) *ᵥ z + t • (Aᵀ *ᵥ b)
lemma istaGradStep_def (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    istaGradStep A t b z = (1 - t • (Aᵀ * A)) *ᵥ z + t • (Aᵀ *ᵥ b) := rfl
@[simp, grind =] lemma istaGradStep_apply (t : ℝ) (b : m → ℝ) (z : n → ℝ) (j : n) :
    istaGradStep A t b z j = ((1 - t • (Aᵀ * A)) *ᵥ z) j + t * (Aᵀ *ᵥ b) j := rfl
@[simp, grind =] lemma istaGradStep_zero_t (b : m → ℝ) (z : n → ℝ) :
    istaGradStep A 0 b z = z := by simp [istaGradStep_def]

/-- Gradient-descent form `z - t • lassoGradSmooth A b z` of `istaGradStep A t b z`. -/
theorem istaGradStep_eq_sub_smul_lassoGradSmooth (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    istaGradStep A t b z = z - t • lassoGradSmooth A b z := by
  rw [istaGradStep_def, lassoGradSmooth_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, smul_sub]; abel

/-- Identification of `istaGradStep A t b z` with `gradStepVec (Aᵀ * A) t (-(Aᵀ *ᵥ b)) z`. -/
theorem istaGradStep_eq_gradStepVec (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    istaGradStep A t b z = gradStepVec (Aᵀ * A) t (-(Aᵀ *ᵥ b)) z := by
  rw [istaGradStep_def, gradStepVec_def, smul_neg, sub_neg_eq_add]

/-- Primitive `IsAffineStep` encoding of `y = istaGradStep A t b z`. -/
theorem isAffineStep_istaGradStep_iff (t : ℝ) (b : m → ℝ) (z y : n → ℝ) :
    IsAffineStep 1 (1 - t • (Aᵀ * A)) (-t • 1) (-(Aᵀ *ᵥ b)) z y ↔ y = istaGradStep A t b z := by
  rw [isAffineStep_gradStep_iff, istaGradStep_eq_gradStepVec]

/-- Iterative soft-thresholding algorithm (ISTA) step
`softThresholdMax (istaGradStep A t b z) (lam * t)`. -/
def istaStep (t lam : ℝ) (b : m → ℝ) (z : n → ℝ) : n → ℝ :=
  softThresholdMax (istaGradStep A t b z) (lam * t)
lemma istaStep_def (t lam : ℝ) (b : m → ℝ) (z : n → ℝ) :
    istaStep A t lam b z = softThresholdMax (istaGradStep A t b z) (lam * t) := rfl
@[simp, grind =] lemma istaStep_apply (t lam : ℝ) (b : m → ℝ) (z : n → ℝ) (j : n) :
    istaStep A t lam b z j =
      max (istaGradStep A t b z j) (lam * t) - max (-istaGradStep A t b z j) (lam * t) := by
  rw [istaStep_def, softThresholdMax_apply]

/-- Coordinatewise bridge from `istaStep` to `Real.softThreshold (lam * t)`. -/
theorem istaStep_apply_eq_softThreshold (t lam : ℝ) (b : m → ℝ) (z : n → ℝ) (j : n) :
    istaStep A t lam b z j = Real.softThreshold (lam * t) (istaGradStep A t b z j) := by
  rw [istaStep_def, softThresholdMax_apply_eq_softThreshold]

/-- Bridge from `WithLp.toLp 2 (istaStep A t lam b z)` to `EuclideanSpace.softThreshold`. -/
theorem toLp_istaStep_eq_softThreshold (t lam : ℝ) (b : m → ℝ) (z : n → ℝ) :
    WithLp.toLp 2 (istaStep A t lam b z) =
      EuclideanSpace.softThreshold (lam * t) (WithLp.toLp 2 (istaGradStep A t b z)) := by
  ext j; rw [EuclideanSpace.softThreshold_apply]
  exact istaStep_apply_eq_softThreshold A t lam b z j

@[simp, grind =] lemma istaStep_zero_t (lam : ℝ) (b : m → ℝ) (z : n → ℝ) :
    istaStep A 0 lam b z = z := by
  ext j; rw [istaStep_apply_eq_softThreshold, mul_zero, istaGradStep_zero_t,
    Real.softThreshold_zero_left]

@[simp, grind =] lemma istaStep_zero_lam (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    istaStep A t 0 b z = istaGradStep A t b z := by
  ext j; rw [istaStep_apply_eq_softThreshold, zero_mul, Real.softThreshold_zero_left]

/-- Proximal variational characterization of `istaStep` via `IsCoordProxMin` when `0 ≤ lam * t`. -/
theorem isCoordProxMin_istaStep_iff {t lam : ℝ} (h : 0 ≤ lam * t) (b : m → ℝ) (z z' : n → ℝ) :
    IsCoordProxMin (fun u ↦ (lam * t) * ∑ j : n, |u j|) (istaGradStep A t b z) z' ↔
      z' = istaStep A t lam b z := by
  rw [istaStep_def, isCoordProxMin_l1_iff_eq_softThresholdMax h]

/-- Exact primitive-step decomposition of `z' = istaStep A t lam b z`. -/
theorem eq_istaStep_iff_exists_primitiveSteps (t lam : ℝ) (b : m → ℝ) (z z' : n → ℝ) :
    z' = istaStep A t lam b z ↔ ∃ y u w : n → ℝ,
      IsAffineStep 1 (1 - t • (Aᵀ * A)) (-t • 1) (-(Aᵀ *ᵥ b)) z y ∧
        (∀ j, lam * t ≤ u j ∧ y j ≤ u j) ∧ (u - fun _ ↦ lam * t) ⬝ᵥ (u - y) = 0 ∧
        (∀ j, lam * t ≤ w j ∧ -y j ≤ w j) ∧ (w - fun _ ↦ lam * t) ⬝ᵥ (w + y) = 0 ∧
        z' = u - w := by
  rw [istaStep_def]
  refine ⟨fun hz' ↦ ?_, fun ⟨y, u, w, haff, hu1, hu2, hw1, hw2, hsub⟩ ↦ ?_⟩
  · obtain ⟨u, w, hu1, hu2, hw1, hw2, hsub⟩ :=
      (exists_l1ProxConstraints_iff_eq_softThresholdMax _ _ _).mpr hz'
    exact ⟨_, u, w, (isAffineStep_istaGradStep_iff A t b z _).mpr rfl, hu1, hu2, hw1, hw2, hsub⟩
  · rw [← (isAffineStep_istaGradStep_iff A t b z y).mp haff]
    exact (exists_l1ProxConstraints_iff_eq_softThresholdMax y z' _).mp
      ⟨u, w, hu1, hu2, hw1, hw2, hsub⟩

/-- Two-stage `operatorChain` representation of one ISTA step and `K`-step ISTA rollouts. -/
theorem istaStep_eq_operatorChain (t lam : ℝ) (b : m → ℝ) (z : n → ℝ) (K : ℕ) :
    istaStep A t lam b z =
        operatorChain [fun _ y ↦ softThresholdMax y (lam * t), istaGradStep A t] b z ∧
      (istaStep A t lam b)^[K] z = operatorChain (List.replicate K (istaStep A t lam)) b z := by
  refine ⟨rfl, ?_⟩
  induction K with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', List.replicate_succ, operatorChain_cons, ih]
end ISTADefs

/-- **SDP relaxation lift soundness for one ISTA step**: every `z' = istaStep A t lam b z` admits
simultaneous rank-one SDP lifts into `affineRelaxSet`, `IsL1ProxRelaxed2d`, and
`IsL1ProxRelaxed3d`. -/
theorem exists_sdpLift_of_eq_istaStep {A : Matrix m n ℝ} {t lam : ℝ} {b : m → ℝ} {z z' : n → ℝ}
    (hz' : z' = istaStep A t lam b z) :
    let y := istaGradStep A t b z; let q := -(Aᵀ *ᵥ b)
    (y, z, q, Matrix.vecMulVec y y, Matrix.vecMulVec (Sum.elim z q) (Sum.elim z q)) ∈
        affineRelaxSet (1 : Matrix n n ℝ) (1 - t • (Aᵀ * A)) (-t • 1) ∧
      (∃ u w M₁ M₂ M₃ M₄, IsL1ProxRelaxed2d (lam * t) y u w z' M₁ M₂ M₃ M₄) ∧
      (∃ u w M₁ M₂ M₃ M₄, IsL1ProxRelaxed3d (lam * t) y u w z' M₁ M₂ M₃ M₄) := by
  intro y q
  have haff : (1 : Matrix n n ℝ) *ᵥ y = (1 - t • (Aᵀ * A)) *ᵥ z + (-t • 1) *ᵥ q :=
    isAffineStep_iff.mp ((isAffineStep_istaGradStep_iff A t b z y).mpr rfl)
  exact ⟨affineExactSet_subset_affineRelaxSet _ _ _ (mem_affineExactSet_iff.mpr ⟨haff, rfl, rfl⟩),
    ⟨_, _, _, _, _, _, exists_isL1ProxRelaxed2d_of_eq_softThresholdMax hz'⟩,
    ⟨_, _, _, _, _, _, exists_isL1ProxRelaxed3d_of_eq_softThresholdMax hz'⟩⟩

/-- **ISTA fixed-point ↔ Lasso subgradient optimality** for `0 < t` and `0 ≤ lam`. -/
theorem isFixedPt_istaStep_iff_isLassoSubgradOpt {A : Matrix m n ℝ} {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) (b : m → ℝ) (z : n → ℝ) :
    Function.IsFixedPt (istaStep A t lam b) z ↔ IsLassoSubgradOpt A b lam z := by
  have hlt_nn : 0 ≤ lam * t := mul_nonneg hlam ht.le
  rw [Function.IsFixedPt, funext_iff, isLassoSubgradOpt_iff]
  refine forall_congr' fun j ↦ ?_
  rw [istaStep_apply_eq_softThreshold, istaGradStep_eq_sub_smul_lassoGradSmooth, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  let g : ℝ := lassoGradSmooth A b z j
  change Real.softThreshold (lam * t) (z j - t * g) = z j ↔
    (z j = 0 → |g| ≤ lam) ∧ (0 < z j → g = -lam) ∧ (z j < 0 → g = lam)
  rcases lt_trichotomy (z j) 0 with hzj | hzj | hzj
  · refine ⟨fun hfp ↦ ⟨fun h0 ↦ absurd h0 hzj.ne, fun hp ↦ absurd hzj hp.asymm, fun _ ↦ ?_⟩,
      fun ⟨_, _, hn⟩ ↦ ?_⟩
    · have hlt := (Real.softThreshold_neg_iff hlt_nn).mp (hfp.symm ▸ hzj)
      rw [Real.softThreshold_of_le_neg hlt_nn hlt.le] at hfp; nlinarith
    · rw [hn hzj, Real.softThreshold_of_le_neg hlt_nn (by linarith)]; ring
  · rw [hzj, zero_sub]
    refine ⟨fun hfp ↦ ⟨fun _ ↦ ?_, fun hp ↦ absurd hp (lt_irrefl 0),
        fun hn ↦ absurd hn (lt_irrefl 0)⟩, fun ⟨h0, _, _⟩ ↦ ?_⟩
    · have habs := (Real.softThreshold_eq_zero_iff hlt_nn).mp hfp
      rw [abs_neg, abs_mul, abs_of_pos ht, mul_comm] at habs
      exact le_of_mul_le_mul_right habs ht
    · refine (Real.softThreshold_eq_zero_iff hlt_nn).mpr ?_
      rw [abs_neg, abs_mul, abs_of_pos ht, mul_comm]
      exact mul_le_mul_of_nonneg_right (h0 rfl) ht.le
  · refine ⟨fun hfp ↦ ⟨fun h0 ↦ absurd h0 hzj.ne', fun _ ↦ ?_, fun hn ↦ absurd hzj hn.asymm⟩,
      fun ⟨_, hp, _⟩ ↦ ?_⟩
    · have hgt := (Real.softThreshold_pos_iff hlt_nn).mp (hfp.symm ▸ hzj)
      rw [Real.softThreshold_of_ge hlt_nn hgt.le] at hfp; nlinarith
    · rw [hp hzj, Real.softThreshold_of_ge hlt_nn (by linarith)]; ring

/-- **Exact fixed-point ↔ global Lasso optimality theorem for ISTA** (`0 < t`, `0 ≤ lam`). -/
theorem isFixedPt_istaStep_iff_isLassoOptimal {A : Matrix m n ℝ} {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) (b : m → ℝ) (z : n → ℝ) :
    Function.IsFixedPt (istaStep A t lam b) z ↔ IsLassoOptimal A b lam z :=
  (isFixedPt_istaStep_iff_isLassoSubgradOpt ht hlam b z).trans
    (isLassoOptimal_iff_isLassoSubgradOpt hlam).symm

/-- Vanishing `fixedPointResidual` of ISTA characterizes global Lasso optimality (`0 < t`,
`0 ≤ lam`). -/
theorem fixedPointResidual_istaStep_eq_zero_iff {A : Matrix m n ℝ} {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) (b : m → ℝ) (z : n → ℝ) :
    fixedPointResidual (istaStep A t lam) b z = 0 ↔ IsLassoOptimal A b lam z := by
  rw [fixedPointResidual_eq_zero_iff, isFixedPt_istaStep_iff_isLassoOptimal ht hlam]

/-- **Gradient-step contraction bound** under Rayleigh bounds `μ ‖u‖² ≤ uᵀ (Aᵀ A) u ≤ L ‖u‖²` for
any `μ, L : ℝ` and step size `0 ≤ t`. -/
theorem norm_istaGradStep_sub_le {A : Matrix m n ℝ} {μ L t : ℝ}
    (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 ≤ t) (b : m → ℝ)
    (z₁ z₂ : n → ℝ) :
    ‖WithLp.toLp 2 (istaGradStep A t b z₁ - istaGradStep A t b z₂)‖ ≤
      Optimization.gradStepContraction μ L t * ‖WithLp.toLp 2 (z₁ - z₂)‖ := by
  let Q : Matrix n n ℝ := 1 - t • (Aᵀ * A)
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      (isSymm_transpose_mul_self A).eq]
  have hdiff : istaGradStep A t b z₁ - istaGradStep A t b z₂ = Q *ᵥ (z₁ - z₂) := by
    rw [istaGradStep_def, istaGradStep_def, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
  have hray : ∀ v : EuclideanSpace ℝ n,
      |⟪v, Q.toEuclideanLin v⟫_ℝ| ≤ Optimization.gradStepContraction μ L t * ‖v‖ ^ 2 := fun v ↦ by
    have hto : Q.toEuclideanLin v = WithLp.toLp 2 (Q *ᵥ v.ofLp) := rfl
    have hinner : ⟪v, Q.toEuclideanLin v⟫_ℝ =
        v.ofLp ⬝ᵥ v.ofLp - t * (v.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ v.ofLp)) := by
      have heq : ⟪v, Q.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
        simp only [hto, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [heq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hnorm_sq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := norm_toLp_two_sq_eq_dotProduct v.ofLp
    have hc1 : -(Optimization.gradStepContraction μ L t) ≤ 1 - t * L := by
      rw [Optimization.gradStepContraction_def]; linarith [le_max_right |1 - t * μ| |1 - t * L|,
        neg_abs_le (1 - t * L)]
    have hc2 : 1 - t * μ ≤ Optimization.gradStepContraction μ L t := by
      rw [Optimization.gradStepContraction_def]; linarith [le_max_left |1 - t * μ| |1 - t * L|,
        le_abs_self (1 - t * μ)]
    have hv_nn : 0 ≤ v.ofLp ⬝ᵥ v.ofLp := hnorm_sq ▸ sq_nonneg ‖v‖
    rw [hinner, hnorm_sq, abs_le]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hL v.ofLp) ht,
        mul_le_mul_of_nonneg_right hc1 hv_nn],
      by linarith [mul_le_mul_of_nonneg_left (hμ v.ofLp) ht,
        mul_le_mul_of_nonneg_right hc2 hv_nn]⟩
  rw [hdiff]
  exact Optimization.norm_toEuclideanLin_le_of_isSymm hQ_symm
    (Optimization.gradStepContraction_nonneg μ L t) hray (WithLp.toLp 2 (z₁ - z₂))

/-- **ISTA Lipschitz contraction bound**: under `0 ≤ t`, `0 ≤ lam`, and Rayleigh bounds
`μ ‖u‖² ≤ uᵀ (Aᵀ A) u ≤ L ‖u‖²`, `istaStep A t lam b` contracts Euclidean distance by at most
`Optimization.gradStepContraction μ L t`. -/
theorem norm_istaStep_sub_le {A : Matrix m n ℝ} {μ L t lam : ℝ}
    (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 ≤ t) (hlam : 0 ≤ lam)
    (b : m → ℝ) (z₁ z₂ : n → ℝ) :
    ‖WithLp.toLp 2 (istaStep A t lam b z₁ - istaStep A t lam b z₂)‖ ≤
      Optimization.gradStepContraction μ L t * ‖WithLp.toLp 2 (z₁ - z₂)‖ := by
  rw [WithLp.toLp_sub, toLp_istaStep_eq_softThreshold, toLp_istaStep_eq_softThreshold]
  exact (EuclideanSpace.norm_softThreshold_sub_le (mul_nonneg hlam ht) _ _).trans
    (norm_istaGradStep_sub_le hμ hL ht b z₁ z₂)

private lemma gradStepContraction_le_one_of_mul_le {μ L t : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    (ht : 0 ≤ t) (htL : t * L ≤ 2) : Optimization.gradStepContraction μ L t ≤ 1 := by
  have htμ_nn : 0 ≤ t * μ := mul_nonneg ht hμ0
  have htμ_le : t * μ ≤ t * L := mul_le_mul_of_nonneg_left hμL ht
  rw [Optimization.gradStepContraction_def, max_le_iff, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **ISTA squared fixed-point residual monotonicity** (`t * L ≤ 2` division-free form):
for `0 ≤ μ ≤ L`, `0 ≤ t`, `t * L ≤ 2`, `0 ≤ lam`, and `1 ≤ K`,
`vpResidualSq (istaStep A t lam) (K + 1) (z₀, b) ≤ vpResidualSq (istaStep A t lam) K (z₀, b)`. -/
theorem vpResidualSq_istaStep_succ_le_of_mul_le {A : Matrix m n ℝ} {μ L t lam : ℝ}
    (hμ0 : 0 ≤ μ) (hμL : μ ≤ L) (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 ≤ t) (htL : t * L ≤ 2)
    (hlam : 0 ≤ lam) {K : ℕ} (hK : 1 ≤ K) (z₀ : n → ℝ) (b : m → ℝ) :
    vpResidualSq (istaStep A t lam) (K + 1) (z₀, b) ≤
      vpResidualSq (istaStep A t lam) K (z₀, b) := by
  cases K with
  | zero => omega
  | succ k =>
    rw [vpResidualSq_mk, vpResidualSq_mk, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Function.iterate_succ_apply' (istaStep A t lam b) (k + 1) z₀]
    have hstep := norm_istaStep_sub_le hμ hL ht hlam b
      ((istaStep A t lam b)^[k + 1] z₀) ((istaStep A t lam b)^[k] z₀)
    rw [← Function.iterate_succ_apply' (istaStep A t lam b) k z₀] at hstep
    have hc := gradStepContraction_le_one_of_mul_le hμ0 hμL ht htL
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hstep.trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _))) 2

/-- **ISTA squared fixed-point residual monotonicity** on `t ∈ [0, 2 / L]` (`0 < L`, `1 ≤ K`). -/
theorem vpResidualSq_istaStep_succ_le {A : Matrix m n ℝ} {μ L t lam : ℝ} (hμ0 : 0 ≤ μ)
    (hμL : μ ≤ L) (hL0 : 0 < L) (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 ≤ t) (htL : t ≤ 2 / L)
    (hlam : 0 ≤ lam) {K : ℕ} (hK : 1 ≤ K) (z₀ : n → ℝ) (b : m → ℝ) :
    vpResidualSq (istaStep A t lam) (K + 1) (z₀, b) ≤
      vpResidualSq (istaStep A t lam) K (z₀, b) :=
  vpResidualSq_istaStep_succ_le_of_mul_le hμ0 hμL hμ hL ht ((le_div_iff₀ hL0).mp htL) hlam hK z₀ b

/-- **Finite-step distance contraction of ISTA** toward a Lasso minimizer `zStar` (`0 < t`,
`0 ≤ lam`). -/
theorem norm_istaStep_iterate_sub_le_of_isLassoOptimal {A : Matrix m n ℝ} {μ L t lam : ℝ}
    (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 < t) (hlam : 0 ≤ lam)
    {b : m → ℝ} {zStar : n → ℝ} (hzStar : IsLassoOptimal A b lam zStar) (z₀ : n → ℝ) (K : ℕ) :
    ‖WithLp.toLp 2 ((istaStep A t lam b)^[K] z₀ - zStar)‖ ≤
      Optimization.gradStepContraction μ L t ^ K * ‖WithLp.toLp 2 (z₀ - zStar)‖ := by
  have hfp : istaStep A t lam b zStar = zStar :=
    (isFixedPt_istaStep_iff_isLassoOptimal ht hlam b zStar).mpr hzStar
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := norm_istaStep_sub_le hμ hL ht.le hlam b ((istaStep A t lam b)^[k] z₀) zStar
    rw [hfp] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih
      (Optimization.gradStepContraction_nonneg μ L t)).trans_eq (by rw [pow_succ', mul_assoc]))

/-- **Finite-step squared residual bound for ISTA** via `Optimization.gradStepResidualFactor`
around a
Lasso minimizer `zStar` (`0 < t`, `0 ≤ lam`). -/
theorem vpResidualSq_istaStep_le_of_isLassoOptimal {A : Matrix m n ℝ} {μ L t lam : ℝ}
    (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 < t) (hlam : 0 ≤ lam)
    {b : m → ℝ} {zStar : n → ℝ} (hzStar : IsLassoOptimal A b lam zStar) (z₀ : n → ℝ) (K : ℕ) :
    vpResidualSq (istaStep A t lam) K (z₀, b) ≤
      Optimization.gradStepResidualFactor μ L t K ^ 2 * ‖WithLp.toLp 2 (z₀ - zStar)‖ ^ 2 := by
  rw [vpResidualSq_mk, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  cases K with
  | zero =>
    simp only [Nat.zero_sub, sub_self, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (Optimization.gradStepResidualFactor_nonneg μ L t 0) (norm_nonneg _)
  | succ k =>
    simp only [Nat.add_sub_cancel, Function.iterate_succ_apply',
      Optimization.gradStepResidualFactor_succ]
    have hfp : istaStep A t lam b zStar = zStar :=
      (isFixedPt_istaStep_iff_isLassoOptimal ht hlam b zStar).mpr hzStar
    have htri : ‖WithLp.toLp 2 (istaStep A t lam b ((istaStep A t lam b)^[k] z₀) -
        (istaStep A t lam b)^[k] z₀)‖ ≤
        ‖WithLp.toLp 2 (istaStep A t lam b ((istaStep A t lam b)^[k] z₀) - zStar)‖ +
          ‖WithLp.toLp 2 ((istaStep A t lam b)^[k] z₀ - zStar)‖ := by
      have hsplit : WithLp.toLp 2 (istaStep A t lam b ((istaStep A t lam b)^[k] z₀) -
          (istaStep A t lam b)^[k] z₀) =
          WithLp.toLp 2 (istaStep A t lam b ((istaStep A t lam b)^[k] z₀) - zStar) -
            WithLp.toLp 2 ((istaStep A t lam b)^[k] z₀ - zStar) := by ext j; simp
      rw [hsplit]; exact norm_sub_le _ _
    have hstep := norm_istaStep_sub_le hμ hL ht.le hlam b ((istaStep A t lam b)^[k] z₀) zStar
    rw [hfp] at hstep
    have hdist := norm_istaStep_iterate_sub_le_of_isLassoOptimal hμ hL ht hlam hzStar z₀ k
    have h1c : 0 ≤ 1 + Optimization.gradStepContraction μ L t := by
      linarith [Optimization.gradStepContraction_nonneg μ L t]
    exact (htri.trans (by linarith)).trans
      ((mul_le_mul_of_nonneg_left hdist h1c).trans_eq (by ring))

/-- **Global linear convergence of ISTA iterates** to the unique Lasso minimizer when `0 < μ ≤ L`
and `t ∈ (0, 2 / L)` (`0 ≤ lam`). -/
theorem tendsto_istaStep_iterate_of_isLassoOptimal {A : Matrix m n ℝ} {μ L t lam : ℝ}
    (hμ0 : 0 < μ) (hμL : μ ≤ L) (hμ : ∀ u : n → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u))
    (hL : ∀ u : n → ℝ, u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u)) (ht : 0 < t) (htL : t < 2 / L)
    (hlam : 0 ≤ lam) {b : m → ℝ} {zStar : n → ℝ} (hzStar : IsLassoOptimal A b lam zStar)
    (z₀ : n → ℝ) :
    Optimization.gradStepContraction μ L t < 1 ∧
      Tendsto (fun K : ℕ ↦ WithLp.toLp 2 ((istaStep A t lam b)^[K] z₀)) atTop
        (𝓝 (WithLp.toLp 2 zStar)) := by
  have hlt := (Optimization.gradStepContraction_lt_one_iff hμ0 hμL).mpr ⟨ht, htL⟩
  refine ⟨hlt, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun K ↦ ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Optimization.gradStepContraction_nonneg μ L t) hlt).mul_const ‖WithLp.toLp 2 (z₀ - zStar)‖))⟩
  rw [← WithLp.toLp_sub]
  exact norm_istaStep_iterate_sub_le_of_isLassoOptimal hμ hL ht hlam hzStar z₀ K

end ISTA

/-! ### 3. FISTA Beck–Teboulle Momentum, Primitive & Nesterov Encodings, and Fixed Points -/

section FISTA

section BeckTeboulle

/-- Beck–Teboulle scalar acceleration sequence `β₀ = 1`,
`β_{k + 1} = (1 + √(1 + 4 β_k²)) / 2`. -/
noncomputable def fistaBeta : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * fistaBeta k ^ 2)) / 2
@[simp, grind =] lemma fistaBeta_zero : fistaBeta 0 = 1 := rfl
@[simp, grind =] lemma fistaBeta_succ (k : ℕ) :
    fistaBeta (k + 1) = (1 + Real.sqrt (1 + 4 * fistaBeta k ^ 2)) / 2 := rfl

/-- Lower bound `1 ≤ fistaBeta k` for all `k : ℕ`. -/
theorem one_le_fistaBeta (k : ℕ) : 1 ≤ fistaBeta k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
    rw [fistaBeta_succ]
    have hnn : 0 ≤ 4 * fistaBeta k ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * fistaBeta k ^ 2) :=
      (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
    linarith

/-- Strict positivity `0 < fistaBeta k` for all `k : ℕ`, guarding division by `fistaBeta`. -/
theorem fistaBeta_pos (k : ℕ) : 0 < fistaBeta k := zero_lt_one.trans_le (one_le_fistaBeta k)

/-- Strict monotonicity `fistaBeta k < fistaBeta (k + 1)` of the Beck–Teboulle sequence. -/
theorem fistaBeta_strictMono : StrictMono fistaBeta :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [fistaBeta_succ]
    have hb1 : 1 ≤ fistaBeta k := one_le_fistaBeta k
    have hlt_sqrt : 2 * fistaBeta k - 1 < Real.sqrt (1 + 4 * fistaBeta k ^ 2) :=
      (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
    linarith

/-- Exact Beck–Teboulle quadratic identity `fistaBeta (k + 1) ^ 2 - fistaBeta (k + 1) =
fistaBeta k ^ 2`. -/
theorem fistaBeta_succ_sq_sub (k : ℕ) :
    fistaBeta (k + 1) ^ 2 - fistaBeta (k + 1) = fistaBeta k ^ 2 := by
  rw [fistaBeta_succ]
  have hsq : Real.sqrt (1 + 4 * fistaBeta k ^ 2) ^ 2 = 1 + 4 * fistaBeta k ^ 2 :=
    Real.sq_sqrt (by positivity)
  linarith

/-- Linear growth lower bound `((k : ℝ) + 2) / 2 ≤ fistaBeta k` for all `k : ℕ`. -/
theorem half_add_two_le_fistaBeta (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ fistaBeta k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [fistaBeta_succ]
    have hk2 : (k : ℝ) + 2 ≤ 2 * fistaBeta k := by linarith
    have hnn : 0 ≤ (k : ℝ) + 2 := by positivity
    have hsqrt : (k : ℝ) + 2 ≤ Real.sqrt (1 + 4 * fistaBeta k ^ 2) :=
      (Real.le_sqrt hnn (by positivity)).mpr (by nlinarith)
    push_cast; linarith

/-- FISTA momentum extrapolation coefficient `(fistaBeta k - 1) / fistaBeta (k + 1)`. -/
noncomputable def fistaMomentum (k : ℕ) : ℝ := (fistaBeta k - 1) / fistaBeta (k + 1)
lemma fistaMomentum_def (k : ℕ) :
    fistaMomentum k = (fistaBeta k - 1) / fistaBeta (k + 1) := rfl
@[simp, grind =] lemma fistaMomentum_zero : fistaMomentum 0 = 0 := by simp [fistaMomentum_def]

/-- For every `k : ℕ`, `0 ≤ fistaMomentum k` and `fistaMomentum k < 1`. -/
theorem fistaMomentum_bounds (k : ℕ) : 0 ≤ fistaMomentum k ∧ fistaMomentum k < 1 := by
  rw [fistaMomentum_def]
  have hpos : 0 < fistaBeta (k + 1) := fistaBeta_pos (k + 1)
  have hlt : fistaBeta k < fistaBeta (k + 1) := fistaBeta_strictMono (Nat.lt_succ_self k)
  exact ⟨div_nonneg (sub_nonneg.mpr (one_le_fistaBeta k)) hpos.le,
    (div_lt_one hpos).mpr (by linarith)⟩

/-- Strict positivity `0 < fistaMomentum k` for `0 < k`. -/
theorem fistaMomentum_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < fistaMomentum k := by
  rw [fistaMomentum_def]
  have hgt : 1 < fistaBeta k := fistaBeta_zero ▸ fistaBeta_strictMono hk
  exact div_pos (by linarith) (fistaBeta_pos (k + 1))

end BeckTeboulle

section FISTAOperator
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

section FISTADefs
variable (A : Matrix m n ℝ) (t lam : ℝ)

/-- One iteration `(z^k, w^k) ↦ (z^{k + 1}, w^{k + 1})` of FISTA for the Lasso problem. -/
noncomputable def fistaStep (k : ℕ) (b : m → ℝ) (zw : (n → ℝ) × (n → ℝ)) : (n → ℝ) × (n → ℝ) :=
  let z' := softThresholdMax (istaGradStep A t b zw.2) (lam * t)
  (z', z' + fistaMomentum k • (z' - zw.1))
lemma fistaStep_def (k : ℕ) (b : m → ℝ) (zw : (n → ℝ) × (n → ℝ)) :
    fistaStep A t lam k b zw = (softThresholdMax (istaGradStep A t b zw.2) (lam * t),
      softThresholdMax (istaGradStep A t b zw.2) (lam * t) +
        fistaMomentum k • (softThresholdMax (istaGradStep A t b zw.2) (lam * t) - zw.1)) := rfl
@[simp, grind =] lemma fistaStep_fst (k : ℕ) (b : m → ℝ) (zw : (n → ℝ) × (n → ℝ)) :
    (fistaStep A t lam k b zw).1 = istaStep A t lam b zw.2 := rfl
@[simp, grind =] lemma fistaStep_snd (k : ℕ) (b : m → ℝ) (zw : (n → ℝ) × (n → ℝ)) :
    (fistaStep A t lam k b zw).2 =
      istaStep A t lam b zw.2 + fistaMomentum k • (istaStep A t lam b zw.2 - zw.1) := rfl
@[simp, grind =] lemma fistaStep_zero_k (b : m → ℝ) (zw : (n → ℝ) × (n → ℝ)) :
    fistaStep A t lam 0 b zw = (istaStep A t lam b zw.2, istaStep A t lam b zw.2) := by ext <;> simp

/-- Coupled state trajectory `(z^k, w^k)` of FISTA starting from `(z₀, w₀)`. -/
noncomputable def fistaRollout (b : m → ℝ) (z₀ w₀ : n → ℝ) : ℕ → (n → ℝ) × (n → ℝ)
  | 0 => (z₀, w₀)
  | k + 1 => fistaStep A t lam k b (fistaRollout b z₀ w₀ k)
@[simp, grind =] lemma fistaRollout_zero (b : m → ℝ) (z₀ w₀ : n → ℝ) :
    fistaRollout A t lam b z₀ w₀ 0 = (z₀, w₀) := rfl
@[simp, grind =] lemma fistaRollout_succ (b : m → ℝ) (z₀ w₀ : n → ℝ) (k : ℕ) :
    fistaRollout A t lam b z₀ w₀ (k + 1) =
      fistaStep A t lam k b (fistaRollout A t lam b z₀ w₀ k) := rfl

/-- Primal iterate sequence `z^k = (fistaRollout A t lam b z₀ w₀ k).1` returned by FISTA. -/
noncomputable def fistaIter (b : m → ℝ) (z₀ w₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (fistaRollout A t lam b z₀ w₀ k).1
lemma fistaIter_def (b : m → ℝ) (z₀ w₀ : n → ℝ) (k : ℕ) :
    fistaIter A t lam b z₀ w₀ k = (fistaRollout A t lam b z₀ w₀ k).1 := rfl
@[simp, grind =] lemma fistaIter_zero (b : m → ℝ) (z₀ w₀ : n → ℝ) :
    fistaIter A t lam b z₀ w₀ 0 = z₀ := rfl
@[simp, grind =] lemma fistaIter_succ (b : m → ℝ) (z₀ w₀ : n → ℝ) (k : ℕ) :
    fistaIter A t lam b z₀ w₀ (k + 1) = istaStep A t lam b (fistaRollout A t lam b z₀ w₀ k).2 := rfl

/-- Squared Euclidean consecutive primal residual `‖z^K - z^{K - 1}‖₂²` of FISTA. -/
noncomputable def fistaResidualSq (K : ℕ) (z₀ w₀ : n → ℝ) (b : m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fistaIter A t lam b z₀ w₀ K - fistaIter A t lam b z₀ w₀ (K - 1))‖ ^ 2
lemma fistaResidualSq_def (K : ℕ) (z₀ w₀ : n → ℝ) (b : m → ℝ) :
    fistaResidualSq A t lam K z₀ w₀ b =
      ‖WithLp.toLp 2 (fistaIter A t lam b z₀ w₀ K - fistaIter A t lam b z₀ w₀ (K - 1))‖ ^ 2 := rfl

/-- Identification of `fistaResidualSq` with `vpObjExact` on consecutive FISTA primal iterates. -/
theorem fistaResidualSq_eq_vpObjExact (K : ℕ) (z₀ w₀ : n → ℝ) (b : m → ℝ) :
    fistaResidualSq A t lam K z₀ w₀ b =
      vpObjExact (fistaIter A t lam b z₀ w₀ K) (fistaIter A t lam b z₀ w₀ (K - 1)) := by
  rw [fistaResidualSq_def, vpObjExact_def]

/-- Nonnegativity of `fistaResidualSq`. -/
theorem fistaResidualSq_nonneg (K : ℕ) (z₀ w₀ : n → ℝ) (b : m → ℝ) :
    0 ≤ fistaResidualSq A t lam K z₀ w₀ b := sq_nonneg _
end FISTADefs

/-- **Unregularized (`lam = 0`) Nesterov matrix equivalence**: `(z', w') = fistaStep A t 0 k b
(z, w)` holds iff `(Sum.elim z w, Sum.elim z' w')` satisfies `IsAffineStep` with
`nesterovMatA (Aᵀ * A) t (fistaMomentum k)` and `nesterovMatB t (fistaMomentum k)`. -/
theorem eq_fistaStep_zero_lam_iff_isAffineStep_nesterov (A : Matrix m n ℝ) (t : ℝ) (k : ℕ)
    (b : m → ℝ) (z w z' w' : n → ℝ) :
    (z', w') = fistaStep A t 0 k b (z, w) ↔
      IsAffineStep 1 (nesterovMatA (Aᵀ * A) t (fistaMomentum k))
        (nesterovMatB t (fistaMomentum k)) (-(Aᵀ *ᵥ b)) (Sum.elim z w) (Sum.elim z' w') := by
  rw [Prod.ext_iff, fistaStep_fst, fistaStep_snd, istaStep_zero_lam, isAffineStep_nesterov_iff,
    istaGradStep_def]
  simp only [smul_neg, sub_neg_eq_add]
  refine ⟨fun ⟨hz', hw'⟩ ↦ ⟨hz', ?_⟩, fun ⟨hz', hw'⟩ ↦ ⟨hz', ?_⟩⟩
  · rw [hw', ← hz', add_smul, one_smul, smul_sub]; abel
  · rw [hw', hz', add_smul, one_smul, smul_sub]; abel

/-- **Primitive-step & Nesterov encoding of `fistaStep` for arbitrary `lam : ℝ`**. -/
theorem eq_fistaStep_iff_primitiveSteps (A : Matrix m n ℝ) (t lam : ℝ) (k : ℕ) (b : m → ℝ)
    (z w z' w' : n → ℝ) :
    (z', w') = fistaStep A t lam k b (z, w) ↔
      ∃ y z₁ : n → ℝ,
        IsAffineStep 1 (1 - t • (Aᵀ * A)) (-t • 1) (-(Aᵀ *ᵥ b)) w y ∧
        z' = softThresholdMax y (lam * t) ∧
        IsAffineStep 1 (nesterovMatA (0 : Matrix n n ℝ) 0 (fistaMomentum k))
          (nesterovMatB 0 (fistaMomentum k)) 0 (Sum.elim z z') (Sum.elim z₁ w') := by
  rw [Prod.ext_iff, fistaStep_fst, fistaStep_snd, istaStep_def]
  refine ⟨fun ⟨hz', hw'⟩ ↦ ?_, ?_⟩
  · dsimp only at hz' hw'
    refine ⟨istaGradStep A t b w, z', (isAffineStep_istaGradStep_iff A t b w _).mpr rfl, hz', ?_⟩
    rw [isAffineStep_nesterov_iff]
    refine ⟨by simp, ?_⟩
    rw [hw', ← hz', add_smul, one_smul, smul_sub]; abel
  · rintro ⟨y, z₁, haff, hz', hnest⟩
    have hy : y = istaGradStep A t b w := (isAffineStep_istaGradStep_iff A t b w y).mp haff
    have hz'' : z' = softThresholdMax (istaGradStep A t b w) (lam * t) := hy ▸ hz'
    obtain ⟨hz₁, hw'⟩ := (isAffineStep_nesterov_iff _ _ _ _ _ _ _ _).mp hnest
    simp only [zero_smul, sub_zero, Matrix.one_mulVec] at hz₁
    dsimp only; refine ⟨hz'', ?_⟩
    rw [hw', hz₁, hz'', add_smul, one_smul, smul_sub]; abel

/-- **SDP relaxation lift soundness for one FISTA step**: every `(z', w') = fistaStep A t lam k b
(z, w)` admits simultaneous rank-one SDP lifts into `affineRelaxSet`, `IsL1ProxRelaxed2d`,
`IsL1ProxRelaxed3d`, and Nesterov-momentum `affineRelaxSet`. -/
theorem exists_sdpLift_of_eq_fistaStep {A : Matrix m n ℝ} {t lam : ℝ} {k : ℕ} {b : m → ℝ}
    {z w z' w' : n → ℝ} (hstep : (z', w') = fistaStep A t lam k b (z, w)) :
    let y := istaGradStep A t b w; let q := -(Aᵀ *ᵥ b)
    let u_in := Sum.elim z z'; let u_out := Sum.elim z' w'
    let u_param := Sum.elim u_in (0 : n → ℝ)
    (y, w, q, Matrix.vecMulVec y y, Matrix.vecMulVec (Sum.elim w q) (Sum.elim w q)) ∈
        affineRelaxSet (1 : Matrix n n ℝ) (1 - t • (Aᵀ * A)) (-t • 1) ∧
      (∃ u v M₁ M₂ M₃ M₄, IsL1ProxRelaxed2d (lam * t) y u v z' M₁ M₂ M₃ M₄) ∧
      (∃ u v M₁ M₂ M₃ M₄, IsL1ProxRelaxed3d (lam * t) y u v z' M₁ M₂ M₃ M₄) ∧
      (u_out, u_in, (0 : n → ℝ), Matrix.vecMulVec u_out u_out,
          Matrix.vecMulVec u_param u_param) ∈
        affineRelaxSet (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)
          (nesterovMatA (0 : Matrix n n ℝ) 0 (fistaMomentum k))
          (nesterovMatB 0 (fistaMomentum k)) := by
  intro y q u_in u_out u_param
  have hz' : z' = istaStep A t lam b w := congrArg Prod.fst hstep
  obtain ⟨hgrad, hl1_2d, hl1_3d⟩ := exists_sdpLift_of_eq_istaStep hz'
  have hnest_step : IsAffineStep 1 (nesterovMatA (0 : Matrix n n ℝ) 0 (fistaMomentum k))
      (nesterovMatB 0 (fistaMomentum k)) 0 u_in u_out := by
    rw [isAffineStep_nesterov_iff]
    have hsnd := congrArg Prod.snd hstep
    dsimp only at hsnd; rw [fistaStep_snd, ← hz'] at hsnd
    refine ⟨by simp, ?_⟩
    rw [hsnd, add_smul, one_smul, smul_sub]; abel
  exact ⟨hgrad, hl1_2d, hl1_3d,
    affineExactSet_subset_affineRelaxSet _ _ _
      (mem_affineExactSet_iff.mpr ⟨isAffineStep_iff.mp hnest_step, rfl, rfl⟩)⟩

/-- **Step-1 state coincidence with ISTA**: from `(z₀, z₀)`,
`fistaRollout A t lam b z₀ z₀ 1 = (istaStep A t lam b z₀, istaStep A t lam b z₀)`. -/
theorem fistaRollout_diag_one (A : Matrix m n ℝ) (t lam : ℝ) (b : m → ℝ) (z₀ : n → ℝ) :
    fistaRollout A t lam b z₀ z₀ 1 = (istaStep A t lam b z₀, istaStep A t lam b z₀) := by simp

/-- **Step-2 primal iterate coincidence with ISTA**: from `(z₀, z₀)`, both `K = 1` and `K = 2`
primal iterates of FISTA coincide with ISTA. -/
theorem fistaIter_diag_two (A : Matrix m n ℝ) (t lam : ℝ) (b : m → ℝ) (z₀ : n → ℝ) :
    fistaIter A t lam b z₀ z₀ 1 = istaStep A t lam b z₀ ∧
      fistaIter A t lam b z₀ z₀ 2 = (istaStep A t lam b)^[2] z₀ :=
  ⟨by simp, by rw [fistaIter_succ, fistaRollout_diag_one]; rfl⟩

/-- At `K = 1` from `(z₀, z₀)`, FISTA and ISTA have identical squared residuals. -/
theorem fistaResidualSq_diag_one_eq_vpResidualSq (A : Matrix m n ℝ) (t lam : ℝ) (z₀ : n → ℝ)
    (b : m → ℝ) : fistaResidualSq A t lam 1 z₀ z₀ b = vpResidualSq (istaStep A t lam) 1 (z₀, b) :=
  by simp [fistaResidualSq_def]

/-- At `K = 2` from `(z₀, z₀)`, FISTA and ISTA also have identical squared residuals. -/
theorem fistaResidualSq_diag_two_eq_vpResidualSq (A : Matrix m n ℝ) (t lam : ℝ) (z₀ : n → ℝ)
    (b : m → ℝ) :
    fistaResidualSq A t lam 2 z₀ z₀ b = vpResidualSq (istaStep A t lam) 2 (z₀, b) := by
  obtain ⟨h1, h2⟩ := fistaIter_diag_two A t lam b z₀
  change ‖WithLp.toLp 2 (fistaIter A t lam b z₀ z₀ 2 - fistaIter A t lam b z₀ z₀ 1)‖ ^ 2 =
    ‖WithLp.toLp 2 ((istaStep A t lam b)^[2] z₀ - (istaStep A t lam b)^[1] z₀)‖ ^ 2
  rw [h1, h2, Function.iterate_one]

/-- **Exact fixed-point characterization for FISTA**: for `0 < t`, `0 ≤ lam`, and every `k : ℕ`,
`(z, w)` is a fixed point of `fistaStep A t lam k b` iff `w = z` and `IsLassoOptimal A b lam z`. -/
theorem isFixedPt_fistaStep_iff_isLassoOptimal {A : Matrix m n ℝ} {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) (k : ℕ) (b : m → ℝ) (z w : n → ℝ) :
    Function.IsFixedPt (fistaStep A t lam k b) (z, w) ↔ w = z ∧ IsLassoOptimal A b lam z := by
  rw [Function.IsFixedPt, Prod.ext_iff, fistaStep_fst, fistaStep_snd]; dsimp only
  refine ⟨fun ⟨hz, hw⟩ ↦ ?_, fun ⟨hwz, hopt⟩ ↦ ?_⟩
  · rw [hz, sub_self, smul_zero, add_zero] at hw; rw [hw.symm] at hz
    exact ⟨hw.symm, (isFixedPt_istaStep_iff_isLassoOptimal ht hlam b z).mp hz⟩
  · rcases hwz with rfl
    rw [(isFixedPt_istaStep_iff_isLassoOptimal ht hlam b w).mpr hopt, sub_self, smul_zero, add_zero]
    exact ⟨rfl, rfl⟩

/-- **Stationary-point rollout invariance for FISTA**: any Lasso minimizer `zStar` (`0 < t`,
`0 ≤ lam`) remains stationary `(zStar, zStar)` with zero residual for all `k : ℕ`. -/
theorem fistaRollout_eq_of_isLassoOptimal {A : Matrix m n ℝ} {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 ≤ lam) {b : m → ℝ} {zStar : n → ℝ} (hzStar : IsLassoOptimal A b lam zStar) (k : ℕ) :
    fistaRollout A t lam b zStar zStar k = (zStar, zStar) ∧
      fistaResidualSq A t lam k zStar zStar b = 0 := by
  have hroll : ∀ j : ℕ, fistaRollout A t lam b zStar zStar j = (zStar, zStar) := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [fistaRollout_succ, ih]; exact
        (isFixedPt_fistaStep_iff_isLassoOptimal ht hlam j b zStar zStar).mpr ⟨rfl, hzStar⟩
  refine ⟨hroll k, ?_⟩
  rw [fistaResidualSq_def, fistaIter_def, fistaIter_def, hroll k, hroll (k - 1)]; simp

end FISTAOperator
end FISTA

/-! ### 4. Least-Squares Warm Start, Solver Optimality Gap, and `Fin 2` Comparison Witnesses -/

section WarmStartAndGap

section LeastSquaresWarmStart
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Unregularized least-squares warm-start iterate `(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ bBar)`. -/
noncomputable def lassoLSWarmStart (A : Matrix m n ℝ) (bBar : m → ℝ) : n → ℝ :=
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ bBar)
lemma lassoLSWarmStart_def (A : Matrix m n ℝ) (bBar : m → ℝ) :
    lassoLSWarmStart A bBar = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ bBar) := rfl
@[simp, grind =] lemma lassoLSWarmStart_apply (A : Matrix m n ℝ) (bBar : m → ℝ) (j : n) :
    lassoLSWarmStart A bBar j = ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ bBar)) j := rfl
@[simp, grind =] lemma lassoLSWarmStart_zero (A : Matrix m n ℝ) :
    lassoLSWarmStart A (0 : m → ℝ) = 0 := by simp [lassoLSWarmStart_def]

/-- Identification of `lassoLSWarmStart A bBar` with
`Optimization.qpUnconstrainedMin (Aᵀ * A) (-(Aᵀ *ᵥ bBar))`. -/
theorem lassoLSWarmStart_eq_qpUnconstrainedMin (A : Matrix m n ℝ) (bBar : m → ℝ) :
    lassoLSWarmStart A bBar = Optimization.qpUnconstrainedMin (Aᵀ * A) (-(Aᵀ *ᵥ bBar)) := by
  rw [lassoLSWarmStart_def, Optimization.qpUnconstrainedMin_def, Matrix.mulVec_neg, neg_neg]

/-- Normal-equation identity `(Aᵀ * A) *ᵥ lassoLSWarmStart A bBar = Aᵀ *ᵥ bBar` and vanishing
smooth gradient when `(Aᵀ * A).PosDef`. -/
theorem mulVec_lassoLSWarmStart {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) (bBar : m → ℝ) :
    (Aᵀ * A) *ᵥ lassoLSWarmStart A bBar = Aᵀ *ᵥ bBar ∧
      lassoGradSmooth A bBar (lassoLSWarmStart A bBar) = 0 := by
  have hm := Optimization.mulVec_qpUnconstrainedMin hA (-(Aᵀ *ᵥ bBar))
  rw [← lassoLSWarmStart_eq_qpUnconstrainedMin, neg_neg] at hm
  exact ⟨hm, by rw [lassoGradSmooth_def, hm, sub_self]⟩

/-- **Unique global optimality of `lassoLSWarmStart`** for the unregularized (`lam = 0`) Lasso
objective when `(Aᵀ * A).PosDef`. -/
theorem isLassoOptimal_zero_iff_eq_lassoLSWarmStart {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef)
    (bBar : m → ℝ) (z : n → ℝ) :
    IsLassoOptimal A bBar 0 z ↔ z = lassoLSWarmStart A bBar := by
  rw [lassoLSWarmStart_eq_qpUnconstrainedMin, isLassoOptimal_iff]
  refine ⟨fun hmin ↦ Optimization.eq_qpUnconstrainedMin_of_isMin hA fun w _ ↦ ?_,
    fun hz w ↦ ?_⟩
  · have hw := hmin w
    simp only [lassoObj_eq_qpObj, zero_mul, add_zero] at hw
    change Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ bBar)) z ≤
      Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ bBar)) w
    linarith
  · rw [hz]; simp only [lassoObj_eq_qpObj, zero_mul, add_zero]
    linarith [Optimization.qpObj_qpUnconstrainedMin_le hA (-(Aᵀ *ᵥ bBar)) w]

/-- **Unique global least-squares optimality of `lassoLSWarmStart`** on
`w ↦ (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ w - bBar)‖ ^ 2` when `(Aᵀ * A).PosDef`. -/
theorem forall_half_norm_sub_sq_le_iff_eq_lassoLSWarmStart {A : Matrix m n ℝ}
    (hA : (Aᵀ * A).PosDef) (bBar : m → ℝ) (z : n → ℝ) :
    (∀ w : n → ℝ, (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ z - bBar)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ w - bBar)‖ ^ 2) ↔
      z = lassoLSWarmStart A bBar := by
  simpa only [isLassoOptimal_iff, lassoObj_zero_lam] using
    isLassoOptimal_zero_iff_eq_lassoLSWarmStart hA bBar z

end LeastSquaresWarmStart

section SolverGap

/-- Relative upper-bound branch-and-bound optimality gap `(ub - lb) / ub` for maximization. -/
noncomputable def lassoSolverOptGap (lb ub : ℝ) : ℝ := (ub - lb) / ub
lemma lassoSolverOptGap_def (lb ub : ℝ) : lassoSolverOptGap lb ub = (ub - lb) / ub := rfl
@[simp, grind =] lemma lassoSolverOptGap_self (x : ℝ) : lassoSolverOptGap x x = 0 := by
  simp [lassoSolverOptGap_def]

/-- For `0 < lb ≤ ub`, `0 ≤ lassoSolverOptGap lb ub < 1`. -/
theorem lassoSolverOptGap_bounds {lb ub : ℝ} (hlb : 0 < lb) (hle : lb ≤ ub) :
    0 ≤ lassoSolverOptGap lb ub ∧ lassoSolverOptGap lb ub < 1 := by
  have hub : 0 < ub := hlb.trans_le hle
  rw [lassoSolverOptGap_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hle) hub.le, (div_lt_one hub).mpr (by linarith)⟩

/-- For `0 < lb ≤ ub`, `lassoSolverOptGap lb ub = 0` holds if and only if `lb = ub`. -/
theorem lassoSolverOptGap_eq_zero_iff {lb ub : ℝ} (hlb : 0 < lb) (hle : lb ≤ ub) :
    lassoSolverOptGap lb ub = 0 ↔ lb = ub := by
  have hub : 0 < ub := hlb.trans_le hle
  rw [lassoSolverOptGap_def, div_eq_zero_iff]
  exact ⟨fun h ↦ (h.resolve_right hub.ne' |> sub_eq_zero.mp).symm,
    fun h ↦ Or.inl (sub_eq_zero.mpr h.symm)⟩

/-- **Branch-and-bound gap certificate soundness**: when `0 < lb ≤ opt ≤ ub` and
`lassoSolverOptGap lb ub ≤ ε`, both `ub - opt ≤ ε * ub` and `opt - lb ≤ ε * ub` hold, so
`(1 - ε) * ub ≤ opt`. -/
theorem lassoSolverOptGap_soundness {lb opt ub ε : ℝ} (hlb : 0 < lb) (hlo : lb ≤ opt)
    (hou : opt ≤ ub) (hgap : lassoSolverOptGap lb ub ≤ ε) :
    ub - opt ≤ ε * ub ∧ opt - lb ≤ ε * ub ∧ (1 - ε) * ub ≤ opt := by
  have hub : 0 < ub := hlb.trans_le (hlo.trans hou)
  have hdiff : ub - lb ≤ ε * ub := (div_le_iff₀ hub).mp (lassoSolverOptGap_def lb ub ▸ hgap)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Monotonicity of `lassoSolverOptGap`** under bound tightening (`0 < lb₁ ≤ lb₂ ≤ ub₂ ≤ ub₁`). -/
theorem lassoSolverOptGap_mono {lb₁ lb₂ ub₁ ub₂ : ℝ} (hlb₁ : 0 < lb₁) (hlb : lb₁ ≤ lb₂)
    (hlu : lb₂ ≤ ub₂) (hub : ub₂ ≤ ub₁) :
    lassoSolverOptGap lb₂ ub₂ ≤ lassoSolverOptGap lb₁ ub₁ := by
  have hub₂ : 0 < ub₂ := (hlb₁.trans_le hlb).trans_le hlu
  have hub₁ : 0 < ub₁ := hub₂.trans_le hub
  rw [lassoSolverOptGap_def, lassoSolverOptGap_def, sub_div, sub_div, div_self hub₂.ne',
    div_self hub₁.ne']
  linarith [div_le_div₀ (hlb₁.le.trans hlb) hlb hub₂ hub]

end SolverGap

section Witnesses

private lemma fistaBeta_succ_interval {k : ℕ} {a b lo hi : ℝ} (ha : 0 ≤ a)
    (ha_le : a ≤ fistaBeta k) (hfb_le : fistaBeta k ≤ b)
    (hlo : (2 * lo - 1) ^ 2 ≤ 1 + 4 * a ^ 2) (hhi0 : 1 / 2 ≤ hi)
    (hhi : 1 + 4 * b ^ 2 ≤ (2 * hi - 1) ^ 2) :
    lo ≤ fistaBeta (k + 1) ∧ fistaBeta (k + 1) ≤ hi := by
  rw [fistaBeta_succ]
  have hfb_nn : 0 ≤ fistaBeta k := (fistaBeta_pos k).le
  have h1 : 2 * lo - 1 ≤ Real.sqrt (1 + 4 * fistaBeta k ^ 2) := by
    rcases le_or_gt (2 * lo - 1) 0 with hneg | hpos
    · exact hneg.trans (Real.sqrt_nonneg _)
    · exact (Real.le_sqrt hpos.le (by positivity)).mpr (hlo.trans (by nlinarith))
  have h2 : Real.sqrt (1 + 4 * fistaBeta k ^ 2) ≤ 2 * hi - 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨by linarith, by linarith⟩

private lemma fistaMomentum_early_bounds :
    (4 / 15 : ℝ) ≤ fistaMomentum 1 ∧ fistaMomentum 1 ≤ 25 / 84 ∧
      (11 / 29 : ℝ) ≤ fistaMomentum 2 ∧ fistaMomentum 2 ≤ 25 / 52 ∧
      (16 / 35 : ℝ) ≤ fistaMomentum 3 ∧ fistaMomentum 3 ≤ 19 / 31 ∧
      fistaMomentum 4 ≤ 5 / 7 := by
  have hb0 : (1 : ℝ) ≤ fistaBeta 0 ∧ fistaBeta 0 ≤ 1 := ⟨by simp, by simp⟩
  have hb1 := fistaBeta_succ_interval (lo := 8 / 5) (hi := 13 / 8)
    zero_le_one hb0.1 hb0.2 (by norm_num) (by norm_num) (by norm_num)
  have hb2 := fistaBeta_succ_interval (lo := 21 / 10) (hi := 9 / 4)
    (by norm_num) hb1.1 hb1.2 (by norm_num) (by norm_num) (by norm_num)
  have hb3 := fistaBeta_succ_interval (lo := 13 / 5) (hi := 29 / 10)
    (by norm_num) hb2.1 hb2.2 (by norm_num) (by norm_num) (by norm_num)
  have hb4 := fistaBeta_succ_interval (lo := 31 / 10) (hi := 7 / 2)
    (by norm_num) hb3.1 hb3.2 (by norm_num) (by norm_num) (by norm_num)
  have hb5 : (7 / 2 : ℝ) ≤ fistaBeta 5 := by
    have h5 : (((5 : ℕ) : ℝ) + 2) / 2 = 7 / 2 := by norm_num
    exact h5 ▸ half_add_two_le_fistaBeta 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fistaMomentum_def]; exact (le_div_iff₀ (fistaBeta_pos 2)).mpr (by linarith [hb1.1, hb2.2])
  · rw [fistaMomentum_def]; exact (div_le_iff₀ (fistaBeta_pos 2)).mpr (by linarith [hb1.2, hb2.1])
  · rw [fistaMomentum_def]; exact (le_div_iff₀ (fistaBeta_pos 3)).mpr (by linarith [hb2.1, hb3.2])
  · rw [fistaMomentum_def]; exact (div_le_iff₀ (fistaBeta_pos 3)).mpr (by linarith [hb2.2, hb3.1])
  · rw [fistaMomentum_def]; exact (le_div_iff₀ (fistaBeta_pos 4)).mpr (by linarith [hb3.1, hb4.2])
  · rw [fistaMomentum_def]; exact (div_le_iff₀ (fistaBeta_pos 4)).mpr (by linarith [hb3.2, hb4.1])
  · rw [fistaMomentum_def]; exact (div_le_iff₀ (fistaBeta_pos 5)).mpr (by linarith [hb4.2, hb5])

/-- **Coupled `Fin 2` positive and negative witnesses** for `IsLassoOptimal`, `IsLassoSubgradOpt`,
epigraph `IsPQPOptimal`, ISTA/FISTA fixed points, and `lassoLSWarmStart`. -/
theorem lasso_optimality_witnesses_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let b : Fin 2 → ℝ := ![2, 0]; let xStar : Fin 2 → ℝ := ![1, 0]; let xLS : Fin 2 → ℝ := ![2, 0]
    (Aᵀ * A).PosDef ∧ IsLassoSubgradOpt A b 1 xStar ∧ IsLassoOptimal A b 1 xStar ∧
      IsPQPOptimal (lassoEpigraphP A) (lassoEpigraphQ A b 1) (lassoEpigraphA (Fin 2))
        (fun _ ↦ ⊥) 0 (Sum.elim xStar fun j ↦ |xStar j|) ∧
      (∀ t > 0, Function.IsFixedPt (istaStep A t 1 b) xStar ∧
        ∀ k : ℕ, Function.IsFixedPt (fistaStep A t 1 k b) (xStar, xStar)) ∧
      IsLassoOptimal A b 0 xLS ∧ xLS = lassoLSWarmStart A b ∧
      ¬ IsLassoSubgradOpt A b 1 xLS ∧ ¬ IsLassoOptimal A b 1 xLS := by
  intro A b xStar xLS
  have hposDef : (Aᵀ * A).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_mul_self A), fun v hv ↦ by
      have hval : star v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (v 0 + v 1) ^ 2 + (v 1) ^ 2 := by
        simp only [star_trivial, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; ring
      rw [hval]; by_contra hle; push Not at hle
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + v 1)]
      apply hv; ext i; fin_cases i <;> assumption⟩
  have hgrad_star : lassoGradSmooth A b xStar = ![-1, -1] := by
    ext i; fin_cases i <;> norm_num [lassoGradSmooth_apply, A, b, xStar, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have hsub_star : IsLassoSubgradOpt A b 1 xStar := by
    rw [isLassoSubgradOpt_iff, hgrad_star]; intro j; fin_cases j <;> simp [xStar]
  have hopt_star := (isLassoOptimal_iff_isLassoSubgradOpt zero_le_one).mpr hsub_star
  have hpqp_star := (isLassoOptimal_iff_isPQPOptimal_lassoEpigraph zero_le_one xStar).mp hopt_star
  have hgrad_ls : lassoGradSmooth A b xLS = ![0, 0] := by
    ext i; fin_cases i <;> norm_num [lassoGradSmooth_apply, A, b, xLS, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have hsub_ls0 : IsLassoSubgradOpt A b 0 xLS := by
    rw [isLassoSubgradOpt_iff, hgrad_ls]; intro j; fin_cases j <;> simp [xLS]
  have hopt_ls0 := (isLassoOptimal_iff_isLassoSubgradOpt le_rfl).mpr hsub_ls0
  have heq_warm := (isLassoOptimal_zero_iff_eq_lassoLSWarmStart hposDef b xLS).mp hopt_ls0
  have hnot_sub : ¬ IsLassoSubgradOpt A b 1 xLS := by
    rw [isLassoSubgradOpt_iff, hgrad_ls]; intro h
    have h0 := (h 0).2.1 (by simp [xLS] : (0 : ℝ) < xLS 0); norm_num at h0
  exact ⟨hposDef, hsub_star, hopt_star, hpqp_star,
    fun t ht ↦ ⟨(isFixedPt_istaStep_iff_isLassoOptimal ht zero_le_one b xStar).mpr hopt_star,
      fun k ↦ (isFixedPt_fistaStep_iff_isLassoOptimal ht zero_le_one k b xStar xStar).mpr
        ⟨rfl, hopt_star⟩⟩,
    hopt_ls0, heq_warm, hnot_sub,
    fun h ↦ hnot_sub ((isLassoOptimal_iff_isLassoSubgradOpt zero_le_one).mp h)⟩

private lemma istaStep_one_zero (t lam : ℝ) (z : Fin 2 → ℝ) (j : Fin 2) :
    istaStep (1 : Matrix (Fin 2) (Fin 2) ℝ) t lam 0 z j =
      Real.softThreshold (lam * t) ((1 - t) * z j) := by
  rw [istaStep_apply_eq_softThreshold]; congr 1
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]; ring

private lemma istaStep_fin2_eval {a₀ a₁ b₀ b₁ : ℝ}
    (h₀ : Real.softThreshold (1 / 5) ((4 / 5) * a₀) = b₀)
    (h₁ : Real.softThreshold (1 / 5) ((4 / 5) * a₁) = b₁) :
    istaStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 5) 1 0 ![a₀, a₁] = ![b₀, b₁] :=
  funext <| Fin.forall_fin_two.mpr
    ⟨(istaStep_one_zero (1 / 5) 1 ![a₀, a₁] 0).trans (by norm_num; exact h₀),
     (istaStep_one_zero (1 / 5) 1 ![a₀, a₁] 1).trans (by norm_num; exact h₁)⟩

private lemma extrap_nonpos {z z' z_lo z_hi z'_lo z'_hi m m_lo m_hi : ℝ}
    (hz_lo : z_lo ≤ z) (hz_hi : z ≤ z_hi) (hz'_lo : z'_lo ≤ z') (hz'_hi : z' ≤ z'_hi)
    (hdec : z'_hi ≤ z_lo) (hm0 : 0 ≤ m_lo) (hm_lo : m_lo ≤ m) (hm_hi : m ≤ m_hi) :
    z'_lo + m_hi * (z'_lo - z_hi) ≤ z' + m * (z' - z) ∧
      z' + m * (z' - z) ≤ z'_hi + m_lo * (z'_hi - z_lo) := by
  have h1 := mul_le_mul_of_nonneg_left (by linarith : z'_lo - z_hi ≤ z' - z) (hm0.trans hm_lo)
  have h2 := mul_le_mul_of_nonpos_right hm_hi (by linarith : z'_lo - z_hi ≤ 0)
  have h3 := mul_le_mul_of_nonpos_right hm_lo (by linarith : z' - z ≤ 0)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : z' - z ≤ z'_hi - z_lo) hm0
  exact ⟨by linarith, by linarith⟩

private lemma extrap_nonneg {z z' z_lo z_hi z'_lo z'_hi m m_lo m_hi : ℝ}
    (hz_lo : z_lo ≤ z) (hz_hi : z ≤ z_hi) (hz'_lo : z'_lo ≤ z') (hz'_hi : z' ≤ z'_hi)
    (hinc : z_hi ≤ z'_lo) (hm0 : 0 ≤ m_lo) (hm_lo : m_lo ≤ m) (hm_hi : m ≤ m_hi) :
    z'_lo + m_lo * (z'_lo - z_hi) ≤ z' + m * (z' - z) ∧
      z' + m * (z' - z) ≤ z'_hi + m_hi * (z'_hi - z_lo) := by
  have h1 := mul_le_mul_of_nonneg_right hm_lo (by linarith : 0 ≤ z'_lo - z_hi)
  have h2 := mul_le_mul_of_nonneg_left (by linarith : z'_lo - z_hi ≤ z' - z) (hm0.trans hm_lo)
  have h3 := mul_le_mul_of_nonneg_left (by linarith : z' - z ≤ z'_hi - z_lo) (hm0.trans hm_lo)
  have h4 := mul_le_mul_of_nonneg_right hm_hi (by linarith : 0 ≤ z'_hi - z_lo)
  exact ⟨by linarith, by linarith⟩

private lemma st_fifth_ge {x : ℝ} (hx : (1 / 5 : ℝ) ≤ x) :
    Real.softThreshold (1 / 5) x = x - 1 / 5 := Real.softThreshold_of_ge (by norm_num) hx
private lemma st_fifth_le {x : ℝ} (hx : x ≤ -(1 / 5 : ℝ)) :
    Real.softThreshold (1 / 5) x = x + 1 / 5 := Real.softThreshold_of_le_neg (by norm_num) hx
private lemma st_fifth_mid {x : ℝ} (h1 : -(1 / 5 : ℝ) ≤ x) (h2 : x ≤ 1 / 5) :
    Real.softThreshold (1 / 5) x = 0 := Real.softThreshold_of_abs_le (abs_le.mpr ⟨h1, h2⟩)

private lemma ista_witness_residuals :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := 0
    let z₀ : Fin 2 → ℝ := ![3, -3 / 2]
    (istaStep A (1 / 5) 1 b)^[1] z₀ = ![11 / 5, -1] ∧
      (istaStep A (1 / 5) 1 b)^[2] z₀ = ![39 / 25, -3 / 5] ∧
      vpResidualSq (istaStep A (1 / 5) 1) 2 (z₀, b) = 1424 / 2500 ∧
      vpResidualSq (istaStep A (1 / 5) 1) 3 (z₀, b) = 5696 / 15625 ∧
      0 < vpResidualSq (istaStep A (1 / 5) 1) 6 (z₀, b) ∧
      0 < vpResidualSq (istaStep A (1 / 5) 1) 7 (z₀, b) := by
  intro A b z₀
  have hi1 : (istaStep A (1 / 5) 1 b)^[1] z₀ = ![11 / 5, -1] := istaStep_fin2_eval
    (by rw [st_fifth_ge (by norm_num)]; norm_num) (by rw [st_fifth_le (by norm_num)]; norm_num)
  have hi2 : (istaStep A (1 / 5) 1 b)^[2] z₀ = ![39 / 25, -3 / 5] :=
    (Function.iterate_succ_apply' _ 1 z₀).trans <| hi1.symm ▸ istaStep_fin2_eval
      (by rw [st_fifth_ge (by norm_num)]; norm_num) (by rw [st_fifth_le (by norm_num)]; norm_num)
  have hi3 : (istaStep A (1 / 5) 1 b)^[3] z₀ = ![131 / 125, -7 / 25] :=
    (Function.iterate_succ_apply' _ 2 z₀).trans <| hi2.symm ▸ istaStep_fin2_eval
      (by rw [st_fifth_ge (by norm_num)]; norm_num) (by rw [st_fifth_le (by norm_num)]; norm_num)
  have hi4 : (istaStep A (1 / 5) 1 b)^[4] z₀ = ![399 / 625, -3 / 125] :=
    (Function.iterate_succ_apply' _ 3 z₀).trans <| hi3.symm ▸ istaStep_fin2_eval
      (by rw [st_fifth_ge (by norm_num)]; norm_num) (by rw [st_fifth_le (by norm_num)]; norm_num)
  have hi5 : (istaStep A (1 / 5) 1 b)^[5] z₀ = ![971 / 3125, 0] :=
    (Function.iterate_succ_apply' _ 4 z₀).trans <| hi4.symm ▸ istaStep_fin2_eval
      (by rw [st_fifth_ge (by norm_num)]; norm_num) (st_fifth_mid (by norm_num) (by norm_num))
  have hi6 : (istaStep A (1 / 5) 1 b)^[6] z₀ = ![759 / 15625, 0] :=
    (Function.iterate_succ_apply' _ 5 z₀).trans <| hi5.symm ▸ istaStep_fin2_eval
      (by rw [st_fifth_ge (by norm_num)]; norm_num) (st_fifth_mid (by norm_num) (by norm_num))
  have hi7 : (istaStep A (1 / 5) 1 b)^[7] z₀ = ![0, 0] :=
    (Function.iterate_succ_apply' _ 6 z₀).trans <| hi6.symm ▸ istaStep_fin2_eval
      (st_fifth_mid (by norm_num) (by norm_num)) (st_fifth_mid (by norm_num) (by norm_num))
  have hres : ∀ (K K' : ℕ) (u v : Fin 2 → ℝ), K - 1 = K' →
      (istaStep A (1 / 5) 1 b)^[K] z₀ = u → (istaStep A (1 / 5) 1 b)^[K'] z₀ = v →
      vpResidualSq (istaStep A (1 / 5) 1) K (z₀, b) = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    intro K K' u v hK hu hv; rw [vpResidualSq_mk, norm_toLp_two_sq_eq_dotProduct, hK, hu, hv]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]; ring
  exact ⟨hi1, hi2, by rw [hres 2 1 _ _ rfl hi2 hi1]; norm_num,
    by rw [hres 3 2 _ _ rfl hi3 hi2]; norm_num,
    by rw [hres 6 5 _ _ rfl hi6 hi5]; norm_num,
    by rw [hres 7 6 _ _ rfl hi7 hi6]; norm_num⟩

/-- **Concrete `Fin 2` ISTA vs. FISTA comparison witness** (`A = 1`, `b = 0`, `lam = 1`,
`t = 1 / 5`, `z₀ = ![3, -3 / 2]`):
1. At `K = 1` and `K = 2`, FISTA and ISTA have equal squared residuals.
2. At `K = 3`, FISTA exhibits both strict non-monotonicity (`fistaResidualSq 2 < fistaResidualSq 3`,
   while `vpResidualSq 3 < vpResidualSq 2`) and a larger residual than ISTA.
3. At `K = 6` and `K = 7`, FISTA achieves a strictly smaller squared residual than ISTA. -/
theorem ista_vs_fista_comparison_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := 0
    let t : ℝ := 1 / 5; let lam : ℝ := 1; let z₀ : Fin 2 → ℝ := ![3, -3 / 2]
    0 < t ∧ t < 2 ∧ 0 < lam ∧
      fistaResidualSq A t lam 1 z₀ z₀ b = vpResidualSq (istaStep A t lam) 1 (z₀, b) ∧
      fistaResidualSq A t lam 2 z₀ z₀ b = vpResidualSq (istaStep A t lam) 2 (z₀, b) ∧
      vpResidualSq (istaStep A t lam) 3 (z₀, b) < vpResidualSq (istaStep A t lam) 2 (z₀, b) ∧
      fistaResidualSq A t lam 2 z₀ z₀ b < fistaResidualSq A t lam 3 z₀ z₀ b ∧
      vpResidualSq (istaStep A t lam) 3 (z₀, b) < fistaResidualSq A t lam 3 z₀ z₀ b ∧
      fistaResidualSq A t lam 6 z₀ z₀ b < vpResidualSq (istaStep A t lam) 6 (z₀, b) ∧
      fistaResidualSq A t lam 7 z₀ z₀ b < vpResidualSq (istaStep A t lam) 7 (z₀, b) := by
  intro A b t lam z₀
  obtain ⟨hi1, hi2, hres_i2, hres_i3, hres_i6, hres_i7⟩ := ista_witness_residuals
  obtain ⟨hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm3_lo, hm3_hi, hm4_hi⟩ := fistaMomentum_early_bounds
  have hm4_lo : 0 ≤ fistaMomentum 4 := (fistaMomentum_bounds 4).1
  have hstep : ∀ (v : Fin 2 → ℝ) (j : Fin 2),
      istaStep A t lam b v j = Real.softThreshold (1 / 5) ((4 / 5) * v j) := fun v j ↦ by
    have h := istaStep_one_zero t lam v j; norm_num [t, lam] at h ⊢; exact h
  have hnext : ∀ (k k' : ℕ) {zw : (Fin 2 → ℝ) × (Fin 2 → ℝ)}, k + 1 = k' →
      fistaRollout A t lam b z₀ z₀ k = zw → ∃ zw', zw'.1 = istaStep A t lam b zw.2 ∧
        zw'.2 = zw'.1 + fistaMomentum k • (zw'.1 - zw.1) ∧
        fistaRollout A t lam b z₀ z₀ k' = zw' := fun k k' {zw} hk' hk ↦
    ⟨fistaStep A t lam k b zw, rfl, rfl, by rw [← hk', fistaRollout_succ, hk]⟩
  have hr1 : fistaRollout A t lam b z₀ z₀ 1 = (![11 / 5, -1], ![11 / 5, -1]) := by
    rw [fistaRollout_diag_one, ← Function.iterate_one (istaStep A t lam b), hi1]
  obtain ⟨zw₂, -, hs2_snd, hr2⟩ := hnext 1 2 rfl hr1
  have hz2_fst : zw₂.1 = ![39 / 25, -3 / 5] := by
    have h := (fistaIter_diag_two A t lam b z₀).2; rw [fistaIter_def, hr2, hi2] at h; exact h
  have hw2_0 := extrap_nonpos (z := 11 / 5) (z' := 39 / 25) le_rfl le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num) hm1_lo hm1_hi
  have hw2_1 := extrap_nonneg (z := -1) (z' := -3 / 5) le_rfl le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num) hm1_lo hm1_hi
  have hz2_snd : (719 / 525 : ℝ) ≤ zw₂.2 0 ∧ zw₂.2 0 ≤ 521 / 375 ∧
      -(37 / 75 : ℝ) ≤ zw₂.2 1 ∧ zw₂.2 1 ≤ -101 / 210 := by
    rw [hs2_snd, hz2_fst]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith only [hw2_0.1], by linarith only [hw2_0.2],
      by linarith only [hw2_1.1], by linarith only [hw2_1.2]⟩
  obtain ⟨zw₃, hs3_fst, hs3_snd, hr3⟩ := hnext 2 3 rfl hr2
  have hz3_fst : (2351 / 2625 : ℝ) ≤ zw₃.1 0 ∧ zw₃.1 0 ≤ 1709 / 1875 ∧
      -(73 / 375 : ℝ) ≤ zw₃.1 1 ∧ zw₃.1 1 ≤ -97 / 525 := by
    rw [hs3_fst, hstep zw₂.2 0, hstep zw₂.2 1,
      st_fifth_ge (by linarith only [hz2_snd.1]), st_fifth_le (by linarith only [hz2_snd.2.2.2])]
    exact ⟨by linarith only [hz2_snd.1], by linarith only [hz2_snd.2.1],
      by linarith only [hz2_snd.2.2.1], by linarith only [hz2_snd.2.2.2]⟩
  have hres_f3 : 1424 / 2500 < fistaResidualSq A t lam 3 z₀ z₀ b := by
    rw [fistaResidualSq_def, fistaIter_def, fistaIter_def, show (3 : ℕ) - 1 = 2 from rfl,
      hr3, hr2, hz2_fst, norm_toLp_two_sq_eq_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hd0 : 1216 / 1875 ≤ 39 / 25 - zw₃.1 0 := by linarith only [hz3_fst.2.1]
    have hd1 : 152 / 375 ≤ zw₃.1 1 - (-3 / 5) := by linarith only [hz3_fst.2.2.1]
    nlinarith only [hd0, hd1]
  have hw3_0 := extrap_nonpos (z_lo := 39 / 25) (z_hi := 39 / 25) le_rfl le_rfl
    hz3_fst.1 hz3_fst.2.1 (by norm_num) (by norm_num) hm2_lo hm2_hi
  have hw3_1 := extrap_nonneg (z_lo := -3 / 5) (z_hi := -3 / 5) le_rfl le_rfl
    hz3_fst.2.2.1 hz3_fst.2.2.2 (by norm_num) (by norm_num) hm2_lo hm2_hi
  have hz3_snd : (14 / 25 : ℝ) ≤ zw₃.2 0 ∧ zw₃.2 0 ≤ 2 / 3 ∧
      -(1 / 20 : ℝ) ≤ zw₃.2 1 ∧ zw₃.2 1 ≤ 1 / 20 := by
    rw [hs3_snd, hz2_fst]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith only [hw3_0.1], by linarith only [hw3_0.2],
      by linarith only [hw3_1.1], by linarith only [hw3_1.2]⟩
  obtain ⟨zw₄, hs4_fst, hs4_snd, hr4⟩ := hnext 3 4 rfl hr3
  have hz4_fst : (31 / 125 : ℝ) ≤ zw₄.1 0 ∧ zw₄.1 0 ≤ 1 / 3 ∧ zw₄.1 1 = 0 := by
    rw [hs4_fst, hstep zw₃.2 0, hstep zw₃.2 1, st_fifth_ge (by linarith only [hz3_snd.1]),
      st_fifth_mid (by linarith only [hz3_snd.2.2.1]) (by linarith only [hz3_snd.2.2.2])]
    exact ⟨by linarith only [hz3_snd.1], by linarith only [hz3_snd.2.1], rfl⟩
  have hw4_0 := extrap_nonpos hz3_fst.1 hz3_fst.2.1 hz4_fst.1 hz4_fst.2.1
    (by norm_num) (by norm_num) hm3_lo hm3_hi
  have hw4_1 := extrap_nonneg hz3_fst.2.2.1 hz3_fst.2.2.2 hz4_fst.2.2.ge hz4_fst.2.2.le
    (by norm_num) (by norm_num) hm3_lo hm3_hi
  have hz4_snd : -(1 / 5 : ℝ) ≤ zw₄.2 0 ∧ zw₄.2 0 ≤ 1 / 10 ∧
      (0 : ℝ) ≤ zw₄.2 1 ∧ zw₄.2 1 ≤ 1 / 8 := by
    rw [hs4_snd]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact ⟨by linarith only [hw4_0.1], by linarith only [hw4_0.2],
      by linarith only [hw4_1.1], by linarith only [hw4_1.2]⟩
  obtain ⟨zw₅, hs5_fst, hs5_snd, hr5⟩ := hnext 4 5 rfl hr4
  have hz5_fst : zw₅.1 = 0 := by
    rw [hs5_fst]; exact funext <| Fin.forall_fin_two.mpr
      ⟨(hstep zw₄.2 0).trans (st_fifth_mid (by linarith only [hz4_snd.1])
         (by linarith only [hz4_snd.2.1])),
       (hstep zw₄.2 1).trans (st_fifth_mid (by linarith only [hz4_snd.2.2.1])
         (by linarith only [hz4_snd.2.2.2]))⟩
  have hw5_0 := extrap_nonpos hz4_fst.1 hz4_fst.2.1 (le_rfl : (0 : ℝ) ≤ 0) le_rfl
    (by norm_num) le_rfl hm4_lo hm4_hi
  have hz5_snd : -(5 / 21 : ℝ) ≤ zw₅.2 0 ∧ zw₅.2 0 ≤ 0 ∧ zw₅.2 1 = 0 := by
    rw [hs5_snd, hz5_fst]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.zero_apply, smul_eq_mul]
    exact ⟨by linarith only [hw5_0.1], by linarith only [hw5_0.2], by simp [hz4_fst.2.2]⟩
  obtain ⟨zw₆, hs6_fst, hs6_snd, hr6⟩ := hnext 5 6 rfl hr5
  have hz6_fst : zw₆.1 = 0 := by
    rw [hs6_fst]; exact funext <| Fin.forall_fin_two.mpr
      ⟨(hstep zw₅.2 0).trans (st_fifth_mid (by linarith only [hz5_snd.1])
         (by linarith only [hz5_snd.2.1])),
       (hstep zw₅.2 1).trans (st_fifth_mid (by linarith only [hz5_snd.2.2])
         (by linarith only [hz5_snd.2.2]))⟩
  have hz6 : zw₆ = (0, 0) :=
    Prod.ext hz6_fst (by rw [hs6_snd, hz6_fst, hz5_fst, sub_self, smul_zero, add_zero])
  obtain ⟨zw₇, hs7_fst, -, hr7⟩ := hnext 6 7 rfl (hr6.trans hz6)
  have hz7_fst : zw₇.1 = 0 := hs7_fst.trans <| funext fun j ↦ (hstep 0 j).trans <| by
    simp only [Pi.zero_apply, mul_zero]; exact st_fifth_mid (by norm_num) (by norm_num)
  have hres_f6 : fistaResidualSq A t lam 6 z₀ z₀ b = 0 := by
    rw [fistaResidualSq_def, fistaIter_def, fistaIter_def, show (6 : ℕ) - 1 = 5 from rfl,
      hr6, hr5, hz6_fst, hz5_fst]; simp
  have hres_f7 : fistaResidualSq A t lam 7 z₀ z₀ b = 0 := by
    rw [fistaResidualSq_def, fistaIter_def, fistaIter_def, show (7 : ℕ) - 1 = 6 from rfl,
      hr7, hr6, hz7_fst, hz6_fst]; simp
  have h1 := fistaResidualSq_diag_one_eq_vpResidualSq A t lam z₀ b
  have h2 := fistaResidualSq_diag_two_eq_vpResidualSq A t lam z₀ b
  exact ⟨by norm_num [t], by norm_num [t], by norm_num [lam], h1, h2,
    by rw [hres_i3, hres_i2]; norm_num, by rw [h2, hres_i2]; exact hres_f3,
    by rw [hres_i3]; exact lt_trans (by norm_num) hres_f3, by rw [hres_f6]; exact hres_i6,
    by rw [hres_f7]; exact hres_i7⟩

end Witnesses
end WarmStartAndGap
end Papers.arxiv_2403_03331
