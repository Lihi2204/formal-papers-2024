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

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2412_17230.DiscountedDARE
public import Papers.arxiv_2412_17230.DualSDP
public import Papers.arxiv_2412_17230.StochasticSystem

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Primal Reformulation and Lagrangian Dual Derivation for Discounted SLQ Control

Formalization of Section 3.1 (Problem 2, Proposition 1) and Section 3.2 (Theorem 1) of
Guo–Jiang–Zhang (`arXiv:2412.17230`) on canonical real `Matrix` carriers, in Lean with standard
axioms:
1. **Augmented feedback lift & stability**: `augmentedFeedbackLift` ($\bar{L}$),
   `augmentedClosedLoop` ($A_L$), and Schur/MSS equivalences
   (`isSchurStable_augmentedClosedLoop_iff`, `isMSS_augmentedClosedLoop_iff`).
2. **Primal Problem 2 & Proposition 1**: literal $S \succ 0$ infeasibility
   (`not_problem2LiteralFeasible`), repaired $S \succeq 0$ (`Problem2Feasible`), equivalence
   `proposition1_problem2_equiv`, and near-unit admissibility `proposition1_admissible_near_one`.
3. **Lagrangian dual derivation (Theorem 1)**: `primalLagrangian1`/`primalLagrangian2`,
   `primalDualFunc1`/`primalDualFunc2`, $F_0$ elimination (`primalDualFunc1_eq`), three-situation
   analysis (`theorem1_situation1`, `theorem1_situation2`, `theorem1_situation3`), slack
   equivalence (`theorem1_slack_equivalence`), and strong duality
   (`theorem1_primalDual_strong_duality`).
4. **Source discrepancy & non-vacuity witnesses**: `witness_problem2_fin_two` and
   `witness_situation2_extension_violates_lmi`.

## Main declarations

`augmentedFeedbackLift`, `augmentedClosedLoop`, `augmentedClosedLoop_eq_fromBlocks`,
`isSchurStable_augmentedClosedLoop_iff`, `isSchurStable_smul_augmentedClosedLoop_iff`,
`isMSS_augmentedClosedLoop_iff`, `Problem2LiteralFeasible`, `Problem2Feasible`, `primalObjective`,
`discountedPrimalSStar`, `discountedPrimalSStar_eq_G₁Hat`, `not_problem2LiteralFeasible`,
`primalObjective_eq_slqCostStein`, `primalObjective_eq_slqCostFunctional`,
`proposition1_problem2_equiv`, `proposition1_admissible_near_one`, `primalLagrangian1`,
`primalLagrangian1_eq`, `primalLagrangian2`, `primalLagrangian2_eq_blocks`, `primalDualFunc1`,
`primalDualFunc2`, `primalDualFunc1_eq`, `exists_posSemidef_sub_bellmanLMI_iff`,
`theorem1_situation1`, `theorem1_situation2_extension`, `primalDualFunc2_le_dualObjective`,
`theorem1_situation2`, `theorem1_situation3`, `Problem3ReducedFeasible`,
`theorem1_slack_equivalence`, `theorem1_primalDual_strong_duality`, `witness_problem2_fin_two`,
`witness_situation2_extension_violates_lmi`.

## Source correspondence

- Augmented system (6): `augmentedFeedbackLift`, `augmentedClosedLoop`,
  `isSchurStable_augmentedClosedLoop_iff`, `isMSS_augmentedClosedLoop_iff`.
- Problem 2 & Proposition 1: `Problem2LiteralFeasible`, `Problem2Feasible`,
  `primalObjective`, `discountedPrimalSStar`, `not_problem2LiteralFeasible`,
  `proposition1_problem2_equiv`, `proposition1_admissible_near_one`.
- Theorem 1 (Problem 3 derivation): `primalLagrangian1`, `primalDualFunc1`, `primalLagrangian2`,
  `primalDualFunc2`, `primalDualFunc1_eq`, `theorem1_situation1`, `theorem1_situation2`,
  `theorem1_situation3`, `theorem1_slack_equivalence`.

## Formalization notes

1. **Problem 2 strict-definiteness constraint $S \succ 0$**: In `arXiv:2412.17230v1` (Section 3.1,
   Problem 2 and Proposition 1), Problem 2 requires $S \succ 0$ alongside
   $r A_L S A_L^\top + \bar{L} M_0 \bar{L}^\top = S$, claiming $\bar{L} M_0 \bar{L}^\top \succ 0$.
   Whenever `Nonempty m`, $\bar{L} \in \mathbb{R}^{(n+m) \times n}$ has rank $\le n < n + m$, so
   $\bar{L} K \bar{L}^\top$ is singular (`not_problem2LiteralFeasible`). Relaxing $S \succ 0$ to
   $S \succeq 0$ (`Problem2Feasible`) restores Proposition 1 (`proposition1_problem2_equiv`).
2. **Theorem 1 Situation 2 singular-pivot extension**: In `arXiv:2412.17230v1` (Section 3.2,
   Theorem 1, Situation 2), extending singular $F_{22} \succeq 0$ to $\bar{F}_{22} \succ 0$
   preserves the Schur complement (`theorem1_situation2_extension`) and its dual objective, while
   the claim that $\bar{F}$ stays feasible for the Bellman LMI is false in general because $-F$
   enters negatively (`witness_situation2_extension_violates_lmi`). Evaluating $\mathscr{L}_2$ at
   $L^*$ yields the global dual upper bound unconditionally (`theorem1_situation2`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2412_17230

/-! ### Private matrix block, trace, and Stein helpers -/

section PrivateHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma smul_transpose_mul_smul {n m : Type*} [Fintype n] (c : ℝ)
    (X : Matrix n m ℝ) (P : Matrix n n ℝ) {k : Type*} (Y : Matrix n k ℝ) :
    (c • X)ᵀ * P * (c • Y) = (c * c) • (Xᵀ * P * Y) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma toBlocks₂₂_isSymm {n m : Type*} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) : F.toBlocks₂₂.IsSymm := by
  ext i j; exact congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inr i) (Sum.inr j)) hF.eq

private lemma fromBlocks_of_isSymm {n m : Type*} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF : F.IsSymm) :
    F = Matrix.fromBlocks F.toBlocks₁₁ F.toBlocks₁₂ F.toBlocks₁₂ᵀ F.toBlocks₂₂ := by
  have h21 : F.toBlocks₂₁ = F.toBlocks₁₂ᵀ := by
    ext i j; exact congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inr i) (Sum.inl j)) hF.eq.symm
  rw [← h21, Matrix.fromBlocks_toBlocks]

private lemma conj_fromCols_fromRows_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) (L : Matrix m n ℝ) :
    (Matrix.fromRows 1 L)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
        Matrix.fromRows 1 L = (A + B * L)ᵀ * P * (A + B * L) := by
  have h1 : Matrix.fromCols A B * Matrix.fromRows 1 L = A + B * L := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  have h2 : (Matrix.fromRows 1 L)ᵀ * (Matrix.fromCols A B)ᵀ = (A + B * L)ᵀ := by
    rw [← h1, Matrix.transpose_mul]
  calc (Matrix.fromRows 1 L)ᵀ * ((Matrix.fromCols A B)ᵀ * P * Matrix.fromCols A B) *
        Matrix.fromRows 1 L
    _ = ((Matrix.fromRows 1 L)ᵀ * (Matrix.fromCols A B)ᵀ) * P *
          (Matrix.fromCols A B * Matrix.fromRows 1 L) := by simp only [Matrix.mul_assoc]
    _ = (A + B * L)ᵀ * P * (A + B * L) := by rw [h1, h2]

private lemma trace_augmentedWeight_lift_mul {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (L : Matrix m n ℝ) (K : Matrix n n ℝ) :
    (augmentedWeightMatrix Q R * (Matrix.fromRows 1 L * K * (Matrix.fromRows 1 L)ᵀ)).trace =
      ((Q + Lᵀ * R * L) * K).trace := by
  rw [← Matrix.mul_assoc (augmentedWeightMatrix Q R), Matrix.trace_mul_comm,
    ← Matrix.mul_assoc ((Matrix.fromRows 1 L)ᵀ), ← Matrix.mul_assoc _ (Matrix.fromRows 1 L),
    fromRows_one_transpose_mul_augmentedWeightMatrix]

private lemma steinLinearMap_discountedPStar {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    let Lstar := discountedLStar A B Q R r
    Matrix.steinLinearMap (√r • (A + B * Lstar)) (discountedPStar A B Q R r) =
      Q + Lstarᵀ * R * Lstar := by
  intro Lstar; have hr_icc := Set.Ioc_subset_Icc_self hr
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab hr_icc
  have hP_symm := hP_psd.isHermitian.isSymm
  have hH_symm := discountedHStar_isSymm A B r hQ.isHermitian.isSymm hR.isHermitian.isSymm hP_symm
  have hH22 := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  let J := Matrix.fromRows (1 : Matrix n n ℝ) Lstar
  have hJ_H_J : Jᵀ * discountedHStar A B Q R r * J = discountedPStar A B Q R r := by
    rw [show J = Matrix.fromRows 1 (-(discountedHStar A B Q R r).toBlocks₂₂⁻¹ *
        (discountedHStar A B Q R r).toBlocks₁₂ᵀ) from by
      dsimp only [J]; rw [← discountedLStar_eq_neg_inv_mul_transpose A B Q R r hP_symm],
      schurElim_eq_fromRows_one_gain hH_symm hH22, schurElim_def,
      discountedHStar_schur_eq_discountedPStar hQ hR hstab hr_icc]
  have hbell := congrArg (fun X ↦ Jᵀ * X * J) (discountedHStar_bellman_eq_zero A B Q R r)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_zero,
    Matrix.zero_mul, ← augmentedWeightMatrix_def,
    fromRows_one_transpose_mul_augmentedWeightMatrix Q R Lstar, hJ_H_J, Matrix.mul_smul,
    Matrix.smul_mul, conj_fromCols_fromRows_one,
    ← show (√r • (A + B * Lstar))ᵀ * discountedPStar A B Q R r * (√r • (A + B * Lstar)) =
      r • ((A + B * Lstar)ᵀ * discountedPStar A B Q R r * (A + B * Lstar)) by
      rw [smul_transpose_mul_smul, Real.mul_self_sqrt hr.1.le]] at hbell
  have hneg := congrArg (-·) hbell; rw [neg_zero] at hneg; rw [Matrix.steinLinearMap_apply]
  exact eq_of_sub_eq_zero (by rw [← hneg]; abel)

private lemma range_toEuclideanLin_le_of_range_mulVecLin_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
  rintro _ ⟨x, rfl⟩; obtain ⟨y, hy⟩ := h ⟨x.ofLp, rfl⟩
  exact ⟨WithLp.toLp 2 y, by ext i; exact congrFun hy i⟩

private lemma trace_mul_vecMulVec_quad {n m : Type*} [Fintype n] [Fintype m]
    (M₀ : Matrix n n ℝ) (A₂₂ : Matrix m m ℝ) (v : m → ℝ) (x : n → ℝ) :
    (M₀ * ((Matrix.vecMulVec v x)ᵀ * A₂₂ * Matrix.vecMulVec v x)).trace =
      (x ⬝ᵥ (M₀ *ᵥ x)) * (v ⬝ᵥ (A₂₂ *ᵥ v)) := by
  let L₀ := Matrix.vecMulVec v x
  have hL : L₀ * M₀ * L₀ᵀ = (x ⬝ᵥ (M₀ *ᵥ x)) • Matrix.vecMulVec v v := by
    ext j k; simp only [L₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      ring
  have htr : (A₂₂ * Matrix.vecMulVec v v).trace = v ⬝ᵥ (A₂₂ *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  calc (M₀ * (L₀ᵀ * A₂₂ * L₀)).trace
    _ = ((M₀ * L₀ᵀ) * (A₂₂ * L₀)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A₂₂ * L₀) * (M₀ * L₀ᵀ)).trace := Matrix.trace_mul_comm _ _
    _ = (A₂₂ * (L₀ * M₀ * L₀ᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (x ⬝ᵥ (M₀ *ᵥ x)) * (v ⬝ᵥ (A₂₂ *ᵥ v)) := by
        rw [hL, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr]

end PrivateHelpers

/-! ### 1. Augmented feedback lift, closed-loop matrix, and stability equivalences -/

section AugmentedClosedLoop

variable {n m : Type*}

/-- Augmented feedback lift matrix $\bar{L} = \begin{bmatrix} I_n \\ L \end{bmatrix}$. -/
@[expose] def augmentedFeedbackLift [DecidableEq n] (L : Matrix m n ℝ) : Matrix (n ⊕ m) n ℝ :=
  Matrix.fromRows 1 L

/-- Definitional formula for `augmentedFeedbackLift`. -/
theorem augmentedFeedbackLift_def [DecidableEq n] (L : Matrix m n ℝ) :
    augmentedFeedbackLift L = Matrix.fromRows 1 L := rfl

/-- Entrywise evaluation of `augmentedFeedbackLift`. -/
@[simp, grind =]
lemma augmentedFeedbackLift_apply [DecidableEq n] (L : Matrix m n ℝ) (i : n ⊕ m) (j : n) :
    augmentedFeedbackLift L i j = Matrix.fromRows (1 : Matrix n n ℝ) L i j := rfl

/-- Augmented closed-loop transition matrix $A_L = \bar{L} \begin{bmatrix} A & B \end{bmatrix}$.
-/
@[expose] def augmentedClosedLoop [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (L : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromRows 1 L * Matrix.fromCols A B

/-- Definitional formula for `augmentedClosedLoop`. -/
theorem augmentedClosedLoop_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    augmentedClosedLoop A B L = Matrix.fromRows 1 L * Matrix.fromCols A B := rfl

/-- Entrywise evaluation of `augmentedClosedLoop`. -/
@[simp, grind =]
lemma augmentedClosedLoop_apply [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (L : Matrix m n ℝ) (i j : n ⊕ m) :
    augmentedClosedLoop A B L i j = (Matrix.fromRows 1 L * Matrix.fromCols A B) i j := rfl

/-- Factorization `augmentedClosedLoop A B L = augmentedFeedbackLift L * Matrix.fromCols A B`. -/
theorem augmentedClosedLoop_eq_lift_mul [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    augmentedClosedLoop A B L = augmentedFeedbackLift L * Matrix.fromCols A B := rfl

/-- Block-matrix formula `augmentedClosedLoop A B L = Matrix.fromBlocks A B (L * A) (L * B)`. -/
theorem augmentedClosedLoop_eq_fromBlocks [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    augmentedClosedLoop A B L = Matrix.fromBlocks A B (L * A) (L * B) := by
  rw [augmentedClosedLoop_def, Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul]

/-- Scaling invariance: `c • augmentedClosedLoop A B L = augmentedClosedLoop (c • A) (c • B) L`.
-/
theorem smul_augmentedClosedLoop [Fintype n] [DecidableEq n] (c : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    c • augmentedClosedLoop A B L = augmentedClosedLoop (c • A) (c • B) L := by
  rw [augmentedClosedLoop_def, augmentedClosedLoop_def, ← Matrix.mul_smul]
  congr 1; ext i (_ | _) <;> simp

private lemma augmentedClosedLoop_pow_succ [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) (k : ℕ) :
    augmentedClosedLoop A B L ^ (k + 1) =
      augmentedFeedbackLift L * (A + B * L) ^ k * Matrix.fromCols A B := by
  induction k with
  | zero => rw [zero_add, pow_one, pow_zero, Matrix.mul_one, augmentedClosedLoop_eq_lift_mul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ (A + B * L) k, augmentedClosedLoop_eq_lift_mul]
    have hABL : Matrix.fromCols A B * augmentedFeedbackLift L = A + B * L := by
      rw [augmentedFeedbackLift_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
    calc (augmentedFeedbackLift L * (A + B * L) ^ k * Matrix.fromCols A B) *
          (augmentedFeedbackLift L * Matrix.fromCols A B)
      _ = augmentedFeedbackLift L *
            ((A + B * L) ^ k * (Matrix.fromCols A B * augmentedFeedbackLift L)) *
            Matrix.fromCols A B := by simp only [Matrix.mul_assoc]
      _ = augmentedFeedbackLift L * ((A + B * L) ^ k * (A + B * L)) * Matrix.fromCols A B := by
          rw [hABL]

/-- **Augmented Schur stability equivalence**: `augmentedClosedLoop A B L` is Schur stable iff
`A + B * L` is Schur stable. -/
theorem isSchurStable_augmentedClosedLoop_iff [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    (augmentedClosedLoop A B L).IsSchurStable ↔ (A + B * L).IsSchurStable := by
  rw [Matrix.isSchurStable_iff, Matrix.isSchurStable_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hproj : Continuous fun X : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦
        Matrix.fromCols (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) * X *
          augmentedFeedbackLift L := by fun_prop
    have hlim := (hproj.tendsto 0).comp h
    simp only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] at hlim
    rw [← tendsto_add_atTop_iff_nat 1] at hlim ⊢
    refine hlim.congr fun k ↦ ?_; rw [augmentedClosedLoop_pow_succ]
    have hE1L : Matrix.fromCols (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) *
        augmentedFeedbackLift L = 1 := by
      rw [augmentedFeedbackLift_def, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
        Matrix.zero_mul, add_zero]
    have hABL : Matrix.fromCols A B * augmentedFeedbackLift L = A + B * L := by
      rw [augmentedFeedbackLift_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
    calc Matrix.fromCols (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) *
          (augmentedFeedbackLift L * (A + B * L) ^ k * Matrix.fromCols A B) *
          augmentedFeedbackLift L
      _ = (Matrix.fromCols (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) * augmentedFeedbackLift L) *
            (A + B * L) ^ k * (Matrix.fromCols A B * augmentedFeedbackLift L) := by
          simp only [Matrix.mul_assoc]
      _ = (A + B * L) ^ (k + 1) := by rw [hE1L, Matrix.one_mul, hABL, ← pow_succ]
  · have hcont : Continuous fun X : Matrix n n ℝ ↦
        augmentedFeedbackLift L * X * Matrix.fromCols A B := by fun_prop
    have hlim := (hcont.tendsto 0).comp h
    simp only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] at hlim
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hlim.congr fun k ↦ (augmentedClosedLoop_pow_succ A B L k).symm

/-- **Discounted augmented Schur stability equivalence**: `√r • augmentedClosedLoop A B L` is Schur
stable iff `√r • (A + B * L)` is Schur stable. -/
theorem isSchurStable_smul_augmentedClosedLoop_iff [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (r : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    (√r • augmentedClosedLoop A B L).IsSchurStable ↔ (√r • (A + B * L)).IsSchurStable := by
  rw [smul_augmentedClosedLoop, isSchurStable_augmentedClosedLoop_iff, Matrix.smul_mul, smul_add]

/-- Characterization of discount admissibility via the discounted augmented transition matrix. -/
theorem isDiscountAdmissibleGain_iff_isSchurStable_smul_augmentedClosedLoop [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (r : ℝ) (L : Matrix m n ℝ) :
    IsDiscountAdmissibleGain A B r L ↔ (√r • augmentedClosedLoop A B L).IsSchurStable := by
  rw [isDiscountAdmissibleGain_iff, isSchurStable_smul_augmentedClosedLoop_iff]

/-- **Augmented mean-square stability equivalence**: the augmented system with transition matrix
`augmentedClosedLoop A B L` is MSS iff `A + B * L` is MSS. -/
theorem isMSS_augmentedClosedLoop_iff [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (L : Matrix m n ℝ) :
    IsMSS (augmentedClosedLoop A B L) ↔ IsMSS (A + B * L) := by
  rw [isMSS_iff_isSchurStable, isMSS_iff_isSchurStable, isSchurStable_augmentedClosedLoop_iff]

end AugmentedClosedLoop

/-! ### 2. Primal Augmented SLQ Formulation -/

section PrimalProblem2

variable {n m : Type*}

private lemma augmentedSteinLHS_eq [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (L : Matrix m n ℝ) (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
        augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ =
      augmentedFeedbackLift L *
          (r • (Matrix.fromCols A B * S * (Matrix.fromCols A B)ᵀ) + M₀) *
        (augmentedFeedbackLift L)ᵀ := by
  let Lbar := augmentedFeedbackLift L; let AB := Matrix.fromCols A B
  rw [augmentedClosedLoop_eq_lift_mul, Matrix.transpose_mul]
  have h1 : r • (Lbar * AB * S * (ABᵀ * Lbarᵀ)) = Lbar * (r • (AB * S * ABᵀ)) * Lbarᵀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_add, Matrix.add_mul]

/-- Literal feasibility predicate for the augmented primal SLQ formulation with `S.PosDef`. -/
@[expose] def Problem2LiteralFeasible [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ) (L : Matrix m n ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  S.PosDef ∧ r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
    augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ = S

/-- Definitional unfolding of `Problem2LiteralFeasible`. -/
theorem problem2LiteralFeasible_def [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ) (L : Matrix m n ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    Problem2LiteralFeasible A B M₀ r L S = (S.PosDef ∧
      r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
        augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ = S) := rfl

/-- Characterization of `Problem2LiteralFeasible`. -/
@[simp, grind =]
lemma problem2LiteralFeasible_iff [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {M₀ : Matrix n n ℝ} {r : ℝ} {L : Matrix m n ℝ}
    {S : Matrix (n ⊕ m) (n ⊕ m) ℝ} :
    Problem2LiteralFeasible A B M₀ r L S ↔ S.PosDef ∧
      r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
        augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ = S := Iff.rfl

/-- Repaired feasibility predicate for the augmented primal SLQ formulation with `S.PosSemidef`. -/
@[expose] def Problem2Feasible [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ) (L : Matrix m n ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  S.PosSemidef ∧ r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
    augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ = S

/-- Definitional unfolding of `Problem2Feasible`. -/
theorem problem2Feasible_def [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ) (L : Matrix m n ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    Problem2Feasible A B M₀ r L S = (S.PosSemidef ∧
      r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
        augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ = S) := rfl

/-- Characterization of `Problem2Feasible`. -/
@[simp, grind =]
lemma problem2Feasible_iff [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {M₀ : Matrix n n ℝ} {r : ℝ} {L : Matrix m n ℝ}
    {S : Matrix (n ⊕ m) (n ⊕ m) ℝ} :
    Problem2Feasible A B M₀ r L S ↔ S.PosSemidef ∧
      r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
        augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ = S := Iff.rfl

/-- Primal augmented objective `tr(W * S)` where `W = augmentedWeightMatrix Q R`. -/
@[expose] def primalObjective [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) : ℝ := (augmentedWeightMatrix Q R * S).trace

/-- Definitional formula for `primalObjective`. -/
theorem primalObjective_def [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    primalObjective Q R S = (augmentedWeightMatrix Q R * S).trace := rfl

/-- Optimal augmented primal matrix `S* = Lbar* * steinSeries (√r • (A + B * L*))ᵀ M₀ * Lbar*ᵀ`.
-/
@[expose] noncomputable def discountedPrimalSStar [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (M₀ : Matrix n n ℝ) (r : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  let Lstar := discountedLStar A B Q R r
  augmentedFeedbackLift Lstar * Matrix.steinSeries (√r • (A + B * Lstar))ᵀ M₀ *
    (augmentedFeedbackLift Lstar)ᵀ

/-- Definitional formula for `discountedPrimalSStar`. -/
theorem discountedPrimalSStar_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (M₀ : Matrix n n ℝ) (r : ℝ) :
    discountedPrimalSStar A B Q R M₀ r =
      augmentedFeedbackLift (discountedLStar A B Q R r) *
        Matrix.steinSeries (√r • (A + B * discountedLStar A B Q R r))ᵀ M₀ *
        (augmentedFeedbackLift (discountedLStar A B Q R r))ᵀ := rfl

/-- Entrywise evaluation of `discountedPrimalSStar`. -/
@[simp, grind =]
lemma discountedPrimalSStar_apply [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (M₀ : Matrix n n ℝ) (r : ℝ) (i j : n ⊕ m) :
    discountedPrimalSStar A B Q R M₀ r i j =
      (augmentedFeedbackLift (discountedLStar A B Q R r) *
        Matrix.steinSeries (√r • (A + B * discountedLStar A B Q R r))ᵀ M₀ *
        (augmentedFeedbackLift (discountedLStar A B Q R r))ᵀ) i j := rfl

/-- `discountedPrimalSStar` coincides with the first KKT multiplier `G₁Hat` of the dual SDP. -/
theorem discountedPrimalSStar_eq_G₁Hat [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (M₀ : Matrix n n ℝ) (r : ℝ) :
    discountedPrimalSStar A B Q R M₀ r = G₁Hat A B Q R r M₀ := by
  rw [discountedPrimalSStar_def, G₁Hat_def, augmentedFeedbackLift_def]

/-- `augmentedFeedbackLift L * K * (augmentedFeedbackLift L)ᵀ` annihilates
`Sum.elim (-(Lᵀ *ᵥ y)) y`. -/
theorem lift_mul_transpose_mulVec_sumElim_neg [Fintype n] [DecidableEq n] [Fintype m]
    (L : Matrix m n ℝ) (K : Matrix n n ℝ) (y : m → ℝ) :
    (augmentedFeedbackLift L * K * (augmentedFeedbackLift L)ᵀ) *ᵥ
        Sum.elim (-(Lᵀ *ᵥ y)) y = 0 := by
  have hL_ker : (augmentedFeedbackLift L)ᵀ *ᵥ Sum.elim (-(Lᵀ *ᵥ y)) y = 0 := by
    rw [augmentedFeedbackLift_def, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, neg_add_cancel]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL_ker,
    Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **Infeasibility of literal strict-definite primal formulation**: whenever `m` is nonempty, no
pair `(L, S)` satisfies `Problem2LiteralFeasible A B M₀ r L S`. -/
theorem not_problem2LiteralFeasible [Fintype n] [DecidableEq n] [Fintype m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (L : Matrix m n ℝ) (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    ¬ Problem2LiteralFeasible A B M₀ r L S := by
  classical
  rintro ⟨hS_pd, hstein⟩
  let K := r • (Matrix.fromCols A B * S * (Matrix.fromCols A B)ᵀ) + M₀
  have hS_eq : S = augmentedFeedbackLift L * K * (augmentedFeedbackLift L)ᵀ := by
    rw [← hstein, augmentedSteinLHS_eq]
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let y : m → ℝ := Pi.single i₀ 1; let v : n ⊕ m → ℝ := Sum.elim (-(Lᵀ *ᵥ y)) y
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 := congrFun hv0 (Sum.inr i₀); simp [v, y] at h0
  have hpos := hS_pd.dotProduct_mulVec_pos hv_ne
  rw [show S *ᵥ v = 0 from hS_eq ▸ lift_mul_transpose_mulVec_sumElim_neg L K y, dotProduct_zero]
    at hpos
  exact lt_irrefl 0 hpos

/-- For `r ∈ (0, 1]` and `M₀.PosDef`, every `Problem2Feasible` pair `(L, S)` factors as
`S = Lbar * S₁₁ * Lbarᵀ` with `S₁₁ = S.toBlocks₁₁.PosDef`, forces
`IsDiscountAdmissibleGain A B r L`, recovers `S₁₁ = Matrix.steinSeries (√r • (A + B * L))ᵀ M₀`,
and equates `primalObjective Q R S` with `slqCostStein A B r M₀ Q R L`. -/
theorem primalObjective_eq_slqCostStein [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {M₀ : Matrix n n ℝ} {r : ℝ} {L : Matrix m n ℝ} {S : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hM₀ : M₀.PosDef)
    (hfeas : Problem2Feasible A B M₀ r L S) :
    S = augmentedFeedbackLift L * S.toBlocks₁₁ * (augmentedFeedbackLift L)ᵀ ∧
      S.toBlocks₁₁.PosDef ∧ IsDiscountAdmissibleGain A B r L ∧
      S.toBlocks₁₁ = Matrix.steinSeries (√r • (A + B * L))ᵀ M₀ ∧
      primalObjective Q R S = slqCostStein A B r M₀ Q R L := by
  obtain ⟨hS_psd, hstein⟩ := problem2Feasible_iff.mp hfeas
  let AB := Matrix.fromCols A B; let Lbar := augmentedFeedbackLift L
  let K := r • (AB * S * ABᵀ) + M₀
  have hS_eq_K : S = Lbar * K * Lbarᵀ := by rw [← hstein, augmentedSteinLHS_eq]
  have hS11_eq_K : S.toBlocks₁₁ = K := by
    conv_lhs => rw [hS_eq_K]
    rw [show Lbar = Matrix.fromRows 1 L from rfl, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.mul_one,
      Matrix.toBlocks_fromBlocks₁₁]
  have hS_lift : S = Lbar * S.toBlocks₁₁ * Lbarᵀ := hS11_eq_K ▸ hS_eq_K
  have hS11_pd : S.toBlocks₁₁.PosDef := by
    have hAB_S : (AB * S * ABᵀ).PosSemidef := by
      simpa only [Matrix.transpose_transpose] using posSemidef_transpose_mul_mul ABᵀ hS_psd
    rw [hS11_eq_K, show K = M₀ + r • (AB * S * ABᵀ) from add_comm _ _]
    exact hM₀.add_posSemidef (hAB_S.smul hr.1.le)
  have hABL : AB * Lbar = A + B * L := by
    rw [show Lbar = Matrix.fromRows 1 L from rfl, show AB = Matrix.fromCols A B from rfl,
      Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  have hstein11 : Matrix.steinLinearMap (√r • (A + B * L))ᵀ S.toBlocks₁₁ = M₀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hr.1.le]
    have hK_eq : K = r • ((A + B * L) * S.toBlocks₁₁ * (A + B * L)ᵀ) + M₀ := by
      dsimp only [K]; congr 1; nth_rw 1 [hS_lift]
      have hL_AB : Lbarᵀ * ABᵀ = (A + B * L)ᵀ := by rw [← hABL, Matrix.transpose_mul]
      calc r • (AB * (Lbar * S.toBlocks₁₁ * Lbarᵀ) * ABᵀ)
        _ = r • ((AB * Lbar) * S.toBlocks₁₁ * (Lbarᵀ * ABᵀ)) := by simp only [Matrix.mul_assoc]
        _ = r • ((A + B * L) * S.toBlocks₁₁ * (A + B * L)ᵀ) := by rw [hABL, hL_AB]
    rw [← hS11_eq_K] at hK_eq; exact eq_of_sub_eq_zero (by nth_rw 1 [hK_eq]; abel)
  have hAcl_T_stab : (√r • (A + B * L))ᵀ.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨S.toBlocks₁₁, M₀, hS11_pd, hM₀, hstein11⟩
  have hS11_series := hAcl_T_stab.eq_steinSeries_of_steinLinearMap_eq hstein11
  have hobj : primalObjective Q R S = slqCostStein A B r M₀ Q R L := by
    rw [primalObjective_def, hS_lift]; dsimp only [Lbar]
    rw [augmentedFeedbackLift_def, trace_augmentedWeight_lift_mul, slqCostStein_def, hS11_series]
  exact ⟨hS_lift, hS11_pd, isDiscountAdmissibleGain_iff.mpr
    (Matrix.isSchurStable_transpose_iff.mp hAcl_T_stab), hS11_series, hobj⟩

/-- Under `Assumption1` and `r ∈ (0, 1)` with `M₀ = vecSecondMoment P x₀ + (r / (1 - r)) • Sw`,
`Problem2Feasible` equates `primalObjective Q R S` with `slqCostFunctional P A B r Q R x₀ w L`. -/
theorem primalObjective_eq_slqCostFunctional {Ω n m : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {μ₀ : n → ℝ} {S₀ Sw : Matrix n n ℝ} {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    {L : Matrix m n ℝ} {S : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hA1 : Assumption1 P μ₀ S₀ Sw x₀ w) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hfeas : Problem2Feasible A B (vecSecondMoment P x₀ + (r / (1 - r)) • Sw) r L S) :
    primalObjective Q R S = slqCostFunctional P A B r Q R x₀ w L := by
  have hM₀_pd : (vecSecondMoment P x₀ + (r / (1 - r)) • Sw).PosDef :=
    (posDef_vecSecondMoment_x₀ hA1).add_posSemidef
      (hA1.posSemidef_Sw.smul (div_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)))
  obtain ⟨_, _, hL_adm, _, hobj⟩ :=
    primalObjective_eq_slqCostStein (Set.Ioo_subset_Ioc_self hr) hM₀_pd hfeas
  rw [hobj, slqCostFunctional_eq_slqCostStein hA1 hr hL_adm hQ hR]

/-- `(discountedLStar A B Q R r, discountedPrimalSStar A B Q R M₀ r)` satisfies `Problem2Feasible`
whenever `r ∈ (0, 1]` and `M₀.PosSemidef`. -/
theorem problem2Feasible_discountedLStar_discountedPrimalSStar [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {M₀ : Matrix n n ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) :
    Problem2Feasible A B M₀ r (discountedLStar A B Q R r) (discountedPrimalSStar A B Q R M₀ r) := by
  let Lstar := discountedLStar A B Q R r; let Acl := √r • (A + B * Lstar)
  let S₁₁ := Matrix.steinSeries Aclᵀ M₀; let Lbar := augmentedFeedbackLift Lstar
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  have hAcl_stab : Acl.IsSchurStable := by
    rw [show discountedGain A B R r (discountedPStar A B Q R r) = Lstar from
      (discountedLStar_def A B Q R r).symm, isDiscountAdmissibleGain_iff] at hL_stab; exact hL_stab
  have hS11_psd := hAcl_stab.transpose.posSemidef_steinSeries hM₀
  have hS_psd : (discountedPrimalSStar A B Q R M₀ r).PosSemidef := by
    rw [discountedPrimalSStar_def]
    simpa only [Matrix.transpose_transpose] using posSemidef_transpose_mul_mul Lbarᵀ hS11_psd
  have hS11_stein : r • ((A + B * Lstar) * S₁₁ * (A + B * Lstar)ᵀ) + M₀ = S₁₁ := by
    have hs := hAcl_stab.transpose.steinLinearMap_steinSeries M₀
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose,
      show Acl * S₁₁ * Aclᵀ = r • ((A + B * Lstar) * S₁₁ * (A + B * Lstar)ᵀ) by
        dsimp only [Acl]; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hr.1.le]] at hs
    exact eq_of_sub_eq_zero (by rw [← hs]; abel)
  have hAB_L : Matrix.fromCols A B * Lbar = A + B * Lstar := by
    dsimp only [Lbar]; rw [augmentedFeedbackLift_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  refine problem2Feasible_iff.mpr ⟨hS_psd, ?_⟩
  rw [discountedPrimalSStar_def, augmentedSteinLHS_eq]; congr 1; congr 1
  calc r • (Matrix.fromCols A B * (Lbar * S₁₁ * Lbarᵀ) * (Matrix.fromCols A B)ᵀ) + M₀
    _ = r • ((Matrix.fromCols A B * Lbar) * S₁₁ * (Lbarᵀ * (Matrix.fromCols A B)ᵀ)) + M₀ := by
        simp only [Matrix.mul_assoc]
    _ = S₁₁ := by rw [hAB_L, show Lbarᵀ * (Matrix.fromCols A B)ᵀ = (A + B * Lstar)ᵀ by
          rw [← hAB_L, Matrix.transpose_mul], hS11_stein]

/-- **Primal problem equivalence and optimality**: characterizes every `Problem2Feasible` pair
`(L, S)`, equates `primalObjective` with the Stein and stochastic SLQ costs, and shows
`(discountedLStar A B Q R r, discountedPrimalSStar A B Q R M₀ r)` is the unique minimizer. -/
theorem proposition1_problem2_equiv {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {M₀ : Matrix n n ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hM₀ : M₀.PosDef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    (∀ L S, Problem2Feasible A B M₀ r L S →
      S = augmentedFeedbackLift L * S.toBlocks₁₁ * (augmentedFeedbackLift L)ᵀ ∧
        S.toBlocks₁₁.PosDef ∧ IsDiscountAdmissibleGain A B r L ∧
        primalObjective Q R S = slqCostStein A B r M₀ Q R L) ∧
      (r < 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (μ₀ : n → ℝ) (S₀ Sw : Matrix n n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ),
          Assumption1 P μ₀ S₀ Sw x₀ w →
          M₀ = vecSecondMoment P x₀ + (r / (1 - r)) • Sw →
          ∀ L S, Problem2Feasible A B M₀ r L S →
            primalObjective Q R S = slqCostFunctional P A B r Q R x₀ w L) ∧
      (Problem2Feasible A B M₀ r
          (discountedLStar A B Q R r) (discountedPrimalSStar A B Q R M₀ r) ∧
        primalObjective Q R (discountedPrimalSStar A B Q R M₀ r) =
          (discountedPStar A B Q R r * M₀).trace ∧
        ∀ L S, Problem2Feasible A B M₀ r L S →
          (discountedPStar A B Q R r * M₀).trace ≤ primalObjective Q R S ∧
          (primalObjective Q R S = (discountedPStar A B Q R r * M₀).trace ↔
            L = discountedLStar A B Q R r ∧ S = discountedPrimalSStar A B Q R M₀ r)) := by
  have hstar_feas := problem2Feasible_discountedLStar_discountedPrimalSStar hr hQ hR hstab hdet
    hM₀.posSemidef
  obtain ⟨_, _, hLstar_adm, _, hstar_obj⟩ := primalObjective_eq_slqCostStein hr hM₀ hstar_feas
  have hstar_val : primalObjective Q R (discountedPrimalSStar A B Q R M₀ r) =
      (discountedPStar A B Q R r * M₀).trace :=
    hstar_obj.trans ((slqCostStein_eq_iff hr hQ hR hstab hdet hM₀ hLstar_adm).mpr rfl)
  refine ⟨fun L S hfeas ↦ ?_, fun hr1 Ω _ P _ μ₀ S₀ Sw x₀ w hA1 hM₀_eq L S hfeas ↦ ?_,
    hstar_feas, hstar_val, fun L S hfeas ↦ ?_⟩
  · obtain ⟨h1, h2, h3, _, h5⟩ := primalObjective_eq_slqCostStein hr hM₀ hfeas
    exact ⟨h1, h2, h3, h5⟩
  · subst hM₀_eq; exact primalObjective_eq_slqCostFunctional hA1 ⟨hr.1, hr1⟩ hQ hR hfeas
  · obtain ⟨hS_lift, _, hL_adm, hS11_series, hobj⟩ := primalObjective_eq_slqCostStein hr hM₀ hfeas
    have hle : (discountedPStar A B Q R r * M₀).trace ≤ primalObjective Q R S :=
      hobj ▸ discountedPStar_trace_le_slqCostStein hr hQ hR hstab hdet hM₀.posSemidef hL_adm
    refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨_, hSeq⟩ ↦ by rw [hSeq, hstar_val]⟩⟩
    have hLeq := (slqCostStein_eq_iff hr hQ hR hstab hdet hM₀ hL_adm).mp (by rwa [← hobj])
    exact ⟨hLeq, by rw [hS_lift, hS11_series, hLeq, discountedPrimalSStar_def]⟩

/-- **Near-unit admissibility and optimality for the primal problem**: for `r` sufficiently close
to `1`, `discountedLStar A B Q R r` is mean-square stabilizing (`IsAdmissibleGain A B`) and
`(L*, S*)` uniquely minimizes `primalObjective` over `Problem2Feasible`. -/
theorem proposition1_admissible_near_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    ∃ r₀ < (1 : ℝ), ∀ r ∈ Set.Ioo r₀ 1,
      0 < r ∧ IsAdmissibleGain A B (discountedLStar A B Q R r) ∧
      ∀ M₀ : Matrix n n ℝ, M₀.PosDef →
        Problem2Feasible A B M₀ r (discountedLStar A B Q R r)
          (discountedPrimalSStar A B Q R M₀ r) ∧
        (∀ L S, Problem2Feasible A B M₀ r L S →
          (discountedPStar A B Q R r * M₀).trace ≤ primalObjective Q R S ∧
          (primalObjective Q R S = (discountedPStar A B Q R r * M₀).trace ↔
            L = discountedLStar A B Q R r ∧ S = discountedPrimalSStar A B Q R M₀ r)) := by
  obtain ⟨r₁, hr₁_lt, hr₁⟩ := eventually_isAdmissibleGain_discountedLStar hQ hR hstab hdet
  refine ⟨max r₁ 0, max_lt hr₁_lt zero_lt_one, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
  refine ⟨hr_pos, hr₁ r ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩, fun M₀ hM₀ ↦ ?_⟩
  have h22 := (proposition1_problem2_equiv ⟨hr_pos, hr.2.le⟩ hM₀ hQ hR hstab hdet).2.2
  exact ⟨h22.1, h22.2.2⟩

end PrimalProblem2

/-! ### 3. Lagrangian Dual Derivation -/

section LagrangianDual

variable {n m : Type*}

/-- Primal Lagrangian `L₁(S, L, F₀, F)` associating multipliers `F₀` and `F` with
`Problem2Feasible`. -/
@[expose] def primalLagrangian1 [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) (L : Matrix m n ℝ) (F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : ℝ :=
  (augmentedWeightMatrix Q R * S).trace - (F₀ * S).trace +
    ((r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
      augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ - S) * F).trace

/-- Definitional formula for `primalLagrangian1`. -/
theorem primalLagrangian1_def [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) (L : Matrix m n ℝ) (F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    primalLagrangian1 A B Q R M₀ r S L F₀ F = (augmentedWeightMatrix Q R * S).trace -
      (F₀ * S).trace + ((r • (augmentedClosedLoop A B L * S * (augmentedClosedLoop A B L)ᵀ) +
        augmentedFeedbackLift L * M₀ * (augmentedFeedbackLift L)ᵀ - S) * F).trace := rfl

/-- Reduced Lagrangian `L₂(L, F) = tr(M₀ * Lbarᵀ * F * Lbar)` after eliminating `S succeq 0`. -/
@[expose] def primalLagrangian2 [Fintype n] [DecidableEq n] [Fintype m] (M₀ : Matrix n n ℝ)
    (L : Matrix m n ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : ℝ :=
  (M₀ * ((augmentedFeedbackLift L)ᵀ * F * augmentedFeedbackLift L)).trace

/-- Definitional formula for `primalLagrangian2`. -/
theorem primalLagrangian2_def [Fintype n] [DecidableEq n] [Fintype m] (M₀ : Matrix n n ℝ)
    (L : Matrix m n ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    primalLagrangian2 M₀ L F =
      (M₀ * ((augmentedFeedbackLift L)ᵀ * F * augmentedFeedbackLift L)).trace := rfl

/-- Algebraic rearrangement of `primalLagrangian1` isolating the pairing against `S` and
`primalLagrangian2`. -/
theorem primalLagrangian1_eq [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (S : Matrix (n ⊕ m) (n ⊕ m) ℝ) (L : Matrix m n ℝ) (F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    primalLagrangian1 A B Q R M₀ r S L F₀ F =
      ((r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
          augmentedWeightMatrix Q R) * S).trace + primalLagrangian2 M₀ L F := by
  let AL := augmentedClosedLoop A B L; let Lbar := augmentedFeedbackLift L
  have htr1 : (r • (AL * S * ALᵀ) * F).trace = (r • (ALᵀ * F * AL) * S).trace := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]; congr 1
    calc (AL * S * ALᵀ * F).trace
      _ = ((AL * S) * (ALᵀ * F)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ALᵀ * F) * (AL * S)).trace := Matrix.trace_mul_comm _ _
      _ = (ALᵀ * F * AL * S).trace := by simp only [Matrix.mul_assoc]
  have htr2 : (Lbar * M₀ * Lbarᵀ * F).trace = (M₀ * (Lbarᵀ * F * Lbar)).trace := by
    calc (Lbar * M₀ * Lbarᵀ * F).trace
      _ = ((Lbar * M₀) * (Lbarᵀ * F)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Lbarᵀ * F) * (Lbar * M₀)).trace := Matrix.trace_mul_comm _ _
      _ = ((Lbarᵀ * F * Lbar) * M₀).trace := by simp only [Matrix.mul_assoc]
      _ = (M₀ * (Lbarᵀ * F * Lbar)).trace := Matrix.trace_mul_comm _ _
  rw [primalLagrangian1_def, primalLagrangian2_def]
  change (augmentedWeightMatrix Q R * S).trace - (F₀ * S).trace +
      ((r • (AL * S * ALᵀ) + Lbar * M₀ * Lbarᵀ - S) * F).trace =
    ((r • (ALᵀ * F * AL) - F - F₀ + augmentedWeightMatrix Q R) * S).trace +
      (M₀ * (Lbarᵀ * F * Lbar)).trace
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, htr1, htr2,
    Matrix.trace_mul_comm S F, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub]; ring

/-- Block expansion of `primalLagrangian2 M₀ L F` when `F` is symmetric. -/
theorem primalLagrangian2_eq_blocks [Fintype n] [DecidableEq n] [Fintype m]
    (M₀ : Matrix n n ℝ) (L : Matrix m n ℝ) {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF : F.IsSymm) :
    primalLagrangian2 M₀ L F =
      (M₀ * (Lᵀ * F.toBlocks₂₂ * L + Lᵀ * F.toBlocks₁₂ᵀ + F.toBlocks₁₂ * L +
        F.toBlocks₁₁)).trace := by
  rw [primalLagrangian2_def, augmentedFeedbackLift_def]; congr 2
  conv_lhs => rw [fromBlocks_of_isSymm hF]
  rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]; abel

/-- Extended-real primal dual function `D₁(F₀, F) = inf_L inf_{S succeq 0} L₁(S, L, F₀, F)`. -/
@[expose] noncomputable def primalDualFunc1 [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : EReal :=
  sInf (Set.range fun L : Matrix m n ℝ ↦ sInf ((fun S : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦
    (primalLagrangian1 A B Q R M₀ r S L F₀ F : EReal)) '' {S | S.PosSemidef}))

/-- Definitional formula for `primalDualFunc1`. -/
theorem primalDualFunc1_def [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (M₀ : Matrix n n ℝ) (r : ℝ)
    (F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    primalDualFunc1 A B Q R M₀ r F₀ F =
      sInf (Set.range fun L : Matrix m n ℝ ↦ sInf ((fun S : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦
        (primalLagrangian1 A B Q R M₀ r S L F₀ F : EReal)) '' {S | S.PosSemidef})) := rfl

/-- Reduced extended-real dual function `D₂(F) = inf_L L₂(L, F)`. -/
@[expose] noncomputable def primalDualFunc2 [Fintype n] [DecidableEq n] [Fintype m]
    (M₀ : Matrix n n ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : EReal :=
  sInf (Set.range fun L : Matrix m n ℝ ↦ (primalLagrangian2 M₀ L F : EReal))

/-- Definitional formula for `primalDualFunc2`. -/
theorem primalDualFunc2_def [Fintype n] [DecidableEq n] [Fintype m] (M₀ : Matrix n n ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    primalDualFunc2 M₀ F =
      sInf (Set.range fun L : Matrix m n ℝ ↦ (primalLagrangian2 M₀ L F : EReal)) := rfl

/-- Characterization of `primalDualFunc1`: equals `primalDualFunc2 M₀ F` when
`r • (A_Lᵀ * F * A_L) - F - F₀ + W` is PSD for all `L`, and `⊥` otherwise. -/
theorem primalDualFunc1_eq [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (M₀ : Matrix n n ℝ) (r : ℝ) {F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hF₀ : F₀.IsSymm) (hF : F.IsSymm) :
    ((∀ L : Matrix m n ℝ,
        (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
          augmentedWeightMatrix Q R).PosSemidef) →
        primalDualFunc1 A B Q R M₀ r F₀ F = primalDualFunc2 M₀ F) ∧
      ((¬ ∀ L : Matrix m n ℝ,
        (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
          augmentedWeightMatrix Q R).PosSemidef) →
        primalDualFunc1 A B Q R M₀ r F₀ F = ⊥) := by
  let H : Matrix m n ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ := fun L ↦
    r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
      augmentedWeightMatrix Q R
  have hH_symm : ∀ L, (H L).IsSymm := fun L ↦
    (((isSymm_transpose_mul_mul (augmentedClosedLoop A B L) hF).smul r).sub hF).sub hF₀ |>.add
      (augmentedWeightMatrix_isSymm hQ hR)
  refine ⟨fun hpos ↦ ?_, fun hnot_all ↦ ?_⟩
  · have h_inner : ∀ L : Matrix m n ℝ,
        sInf ((fun S : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦
            (primalLagrangian1 A B Q R M₀ r S L F₀ F : EReal)) '' {S | S.PosSemidef}) =
          (primalLagrangian2 M₀ L F : EReal) := fun L ↦ le_antisymm
      (sInf_le ⟨0, Matrix.PosSemidef.zero, by
        dsimp only; rw [primalLagrangian1_eq, Matrix.mul_zero, Matrix.trace_zero, zero_add]⟩)
      (le_sInf <| by
        rintro _ ⟨S, hS_psd, rfl⟩; rw [EReal.coe_le_coe_iff, primalLagrangian1_eq]
        exact le_add_of_nonneg_left ((hpos L).trace_mul_nonneg hS_psd))
    rw [primalDualFunc1_def, primalDualFunc2_def]; simp_rw [h_inner]
  · push Not at hnot_all; obtain ⟨L₀, hnot⟩ := hnot_all
    obtain ⟨S₀, hS₀_psd, htr_neg⟩ :
        ∃ S₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ, S₀.PosSemidef ∧ (H L₀ * S₀).trace < 0 := by
      by_contra! hnonneg
      exact hnot ((hH_symm L₀).posSemidef_iff_forall_trace_mul_nonneg.mpr hnonneg)
    rw [EReal.eq_bot_iff_forall_lt]; intro y
    let a := (H L₀ * S₀).trace; let c := primalLagrangian2 M₀ L₀ F
    let t := max 0 ((y - 1 - c) / a)
    have hta : t * a ≤ y - 1 - c :=
      (mul_le_mul_of_nonpos_right (le_max_right 0 _) htr_neg.le).trans_eq
        (div_mul_cancel₀ _ htr_neg.ne)
    have hval : primalLagrangian1 A B Q R M₀ r (t • S₀) L₀ F₀ F < y := by
      rw [primalLagrangian1_eq]; change (H L₀ * (t • S₀)).trace + c < y
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]; linarith
    have h1 : primalDualFunc1 A B Q R M₀ r F₀ F ≤
        sInf ((fun S : Matrix (n ⊕ m) (n ⊕ m) ℝ ↦
          (primalLagrangian1 A B Q R M₀ r S L₀ F₀ F : EReal)) '' {S | S.PosSemidef}) := by
      rw [primalDualFunc1_def]; exact sInf_le ⟨L₀, rfl⟩
    exact (h1.trans (sInf_le ⟨t • S₀, hS₀_psd.smul (le_max_left 0 _), rfl⟩)).trans_lt
      (EReal.coe_lt_coe_iff.mpr hval)

/-- Factoring `r • A_Lᵀ * F * A_L - F - F₀ + W` via `[A B]ᵀ * (Lbarᵀ * F * Lbar) * [A B]`. -/
theorem bellmanLMI_eq_fromCols_fromRows [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (L : Matrix m n ℝ) (F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
        augmentedWeightMatrix Q R =
      r • ((Matrix.fromCols A B)ᵀ * ((augmentedFeedbackLift L)ᵀ * F * augmentedFeedbackLift L) *
        Matrix.fromCols A B) - F - F₀ + augmentedWeightMatrix Q R := by
  rw [augmentedClosedLoop_eq_lift_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Pointwise `F₀` elimination:
`(∃ F₀ succeq 0, r • A_Lᵀ F A_L - F - F₀ + W succeq 0) ↔ r • A_Lᵀ F A_L - F + W succeq 0`. -/
theorem exists_posSemidef_sub_bellmanLMI_iff [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (L : Matrix m n ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    (∃ F₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ, F₀.PosSemidef ∧
        (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
          augmentedWeightMatrix Q R).PosSemidef) ↔
      (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
        augmentedWeightMatrix Q R).PosSemidef := by
  refine ⟨fun ⟨F₀, hF₀, hpsd⟩ ↦ ?_, fun hpsd ↦ ⟨0, Matrix.PosSemidef.zero, by simpa using hpsd⟩⟩
  rw [show r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
      augmentedWeightMatrix Q R =
    (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
      augmentedWeightMatrix Q R) + F₀ from by abel]
  exact hpsd.add hF₀

/-- Uniform-in-`L` elimination of `F₀`: `(∃ F₀ succeq 0, ∀ L, ...)` iff
`∀ L, r • A_Lᵀ F A_L - F + W succeq 0`. -/
theorem exists_posSemidef_forall_sub_bellmanLMI_iff [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    (∃ F₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ, F₀.PosSemidef ∧
        ∀ L : Matrix m n ℝ,
          (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
            augmentedWeightMatrix Q R).PosSemidef) ↔
      ∀ L : Matrix m n ℝ,
        (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
          augmentedWeightMatrix Q R).PosSemidef :=
  ⟨fun ⟨F₀, hF₀, hL⟩ L ↦ (exists_posSemidef_sub_bellmanLMI_iff A B Q R r L F).mp ⟨F₀, hF₀, hL L⟩,
    fun hL ↦ ⟨0, Matrix.PosSemidef.zero, fun L ↦ by simpa using hL L⟩⟩

/-- **Situation 1 (positive-definite lower-right pivot)**: when `M₀.PosSemidef`, `F.IsSymm`, and
`F.toBlocks₂₂.PosDef`, `primalDualFunc2 M₀ F = (dualObjective M₀ (schurElim F) : EReal)` attained at
`-F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ`, and the Bellman LMI matches `Problem3Feasible` when `0 ≤ r`. -/
theorem theorem1_situation1 [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    {M₀ : Matrix n n ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hr : 0 ≤ r) (hM₀ : M₀.PosSemidef) (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosDef) :
    let Lopt := -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ
    primalDualFunc2 M₀ F = (dualObjective M₀ (schurElim F) : EReal) ∧
      primalLagrangian2 M₀ Lopt F = dualObjective M₀ (schurElim F) ∧
      r • ((augmentedClosedLoop A B Lopt)ᵀ * F * augmentedClosedLoop A B Lopt) - F +
          augmentedWeightMatrix Q R =
        r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
          augmentedWeightMatrix Q R ∧
      ((∀ L : Matrix m n ℝ,
          (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
            augmentedWeightMatrix Q R).PosSemidef) ↔
        Problem3Feasible A B Q R r F (schurElim F)) := by
  intro Lopt; obtain ⟨hle, heq⟩ := dualObjective_schurElim_le_trace_fromRows hM₀ hF hF22
  have hD2 : primalDualFunc2 M₀ F = (dualObjective M₀ (schurElim F) : EReal) := by
    rw [primalDualFunc2_def]; refine le_antisymm (sInf_le ⟨Lopt, by
        change (primalLagrangian2 M₀ Lopt F : EReal) = (dualObjective M₀ (schurElim F) : EReal)
        rw [primalLagrangian2_def, augmentedFeedbackLift_def]; exact congrArg Real.toEReal heq⟩)
      (le_sInf <| by rintro _ ⟨L, rfl⟩; rw [EReal.coe_le_coe_iff, primalLagrangian2_def,
        augmentedFeedbackLift_def]; exact hle L)
  have hbell_opt :
      r • ((augmentedClosedLoop A B Lopt)ᵀ * F * augmentedClosedLoop A B Lopt) - F +
          augmentedWeightMatrix Q R =
        r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
          augmentedWeightMatrix Q R := by
    have h0 := bellmanLMI_eq_fromCols_fromRows A B Q R r Lopt 0 F; simp only [sub_zero] at h0
    rw [h0, augmentedFeedbackLift_def]; dsimp only [Lopt]
    rw [schurElim_eq_fromRows_one_gain hF hF22]
  refine ⟨hD2, by rw [primalLagrangian2_def, augmentedFeedbackLift_def]; exact heq, hbell_opt, ?_⟩
  rw [problem3Feasible_iff]
  refine ⟨fun hL ↦ ⟨hF, schurElim_isSymm hF, hF22, by rw [← hbell_opt]; exact hL Lopt,
      by rw [sub_self]; exact .zero⟩, fun ⟨_, _, _, h1, _⟩ L ↦ ?_⟩
  have h0 := bellmanLMI_eq_fromCols_fromRows A B Q R r L 0 F; simp only [sub_zero] at h0; rw [h0]
  rw [show r • ((Matrix.fromCols A B)ᵀ * ((augmentedFeedbackLift L)ᵀ * F *
          augmentedFeedbackLift L) * Matrix.fromCols A B) - F + augmentedWeightMatrix Q R =
      (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R) +
      r • ((Matrix.fromCols A B)ᵀ *
        ((augmentedFeedbackLift L)ᵀ * F * augmentedFeedbackLift L - schurElim F) *
        Matrix.fromCols A B) from by rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel]
  exact h1.add ((posSemidef_transpose_mul_mul (Matrix.fromCols A B)
    (posSemidef_fromRows_one_transpose_mul_sub_schurElim hF hF22 L)).smul hr)

/-- **Situation 2 Moore–Penrose extension identity**: whenever `F.toBlocks₂₂.PosSemidef` and
`LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin`, replacing the
zero eigenvalues of `F.toBlocks₂₂` with `1` yields `Fbar₂₂.PosDef` with
`F₁₂ * Fbar₂₂⁻¹ * F₁₂ᵀ = F₁₂ * F₂₂⁺ * F₁₂ᵀ`. -/
theorem theorem1_situation2_extension [Fintype n] [Fintype m] [DecidableEq m]
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF22 : F.toBlocks₂₂.PosSemidef)
    (hrange : LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤
      LinearMap.range F.toBlocks₂₂.mulVecLin) :
    ∃ Fbar₂₂ : Matrix m m ℝ, Fbar₂₂.PosDef ∧
      F.toBlocks₁₂ * Fbar₂₂⁻¹ * F.toBlocks₁₂ᵀ =
        F.toBlocks₁₂ * F.toBlocks₂₂.hermitianPseudoInverse * F.toBlocks₁₂ᵀ := by
  classical
  let F₂₂ := F.toBlocks₂₂; let P : Matrix m m ℝ := 1 - F₂₂.hermitianRangeProj
  let Fbar₂₂ : Matrix m m ℝ := F₂₂ + P
  have hP_symm : P.IsSymm := Matrix.isSymm_one.sub
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_hermitianRangeProj F₂₂))
  have hP_idem : P * P = P := by
    dsimp only [P]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.hermitianRangeProj_mul_self]; abel
  have hP_psd : P.PosSemidef := by
    rw [show P = Pᵀ * P from by rw [hP_symm.eq, hP_idem]]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  have hFbar_pd : Fbar₂₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hF22.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr hP_symm)) fun x hx ↦ ?_
    have h1 : 0 ≤ x ⬝ᵥ (F₂₂ *ᵥ x) := by simpa using hF22.dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by simpa using hP_psd.dotProduct_mulVec_nonneg x
    rw [show star x ⬝ᵥ (Fbar₂₂ *ᵥ x) = x ⬝ᵥ (F₂₂ *ᵥ x) + x ⬝ᵥ (P *ᵥ x) from by
      simp only [star_trivial, Fbar₂₂, Matrix.add_mulVec, dotProduct_add]]
    by_contra! hle
    have hFx : F₂₂ *ᵥ x = 0 := by
      simpa using hF22.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using
        (by linarith : x ⬝ᵥ (F₂₂ *ᵥ x) = 0))
    have hPx : P *ᵥ x = x := by
      dsimp only [P]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.hermitianRangeProj_def,
        (Matrix.commute_hermitianPseudoInverse F₂₂).eq, ← Matrix.mulVec_mulVec, hFx,
        Matrix.mulVec_zero, sub_zero]
    have hxP : x ⬝ᵥ (P *ᵥ x) = 0 := by linarith
    rw [hPx] at hxP; exact hx (dotProduct_self_eq_zero.mp hxP)
  have hFG : Fbar₂₂ * (F₂₂.hermitianPseudoInverse + P) = 1 := by
    have hF_P : F₂₂ * P = 0 := by dsimp only [P]; rw [Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_hermitianRangeProj_eq hF22.isHermitian, sub_self]
    have hP_pinv : P * F₂₂.hermitianPseudoInverse = 0 := by
      dsimp only [P]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.hermitianRangeProj_def,
        (Matrix.commute_hermitianPseudoInverse F₂₂).eq,
        Matrix.hermitianPseudoInverse_mul_self_mul, sub_self]
    dsimp only [Fbar₂₂]; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hF_P, hP_pinv,
      hP_idem, add_zero, zero_add, ← Matrix.hermitianRangeProj_def]; dsimp only [P]; abel
  have hker : P * F.toBlocks₁₂ᵀ = 0 := by
    dsimp only [P]; rw [Matrix.hermitianRangeProj_def]
    exact (Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hF22.isHermitian).mp (range_toEuclideanLin_le_of_range_mulVecLin_le hrange)
  refine ⟨Fbar₂₂, hFbar_pd, ?_⟩
  rw [Matrix.inv_eq_right_inv hFG, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc F.toBlocks₁₂ P F.toBlocks₁₂ᵀ, hker, Matrix.mul_zero, add_zero]

/-- **Situation 2 evaluation**: when `M₀.PosSemidef`, `F.IsSymm`, `F.toBlocks₂₂.PosSemidef`, and
`LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin`,
`primalDualFunc2 M₀ F` equals `dualObjective M₀ (F₁₁ - F₁₂ * F₂₂⁺ * F₁₂ᵀ)` attained at
`-F₂₂⁺ * F₁₂ᵀ`. -/
theorem primalDualFunc2_eq_hermitianPseudoInverse [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {M₀ : Matrix n n ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM₀ : M₀.PosSemidef) (hF : F.IsSymm) (hF22 : F.toBlocks₂₂.PosSemidef)
    (hrange : LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤
      LinearMap.range F.toBlocks₂₂.mulVecLin) :
    let S_gen := F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂.hermitianPseudoInverse * F.toBlocks₁₂ᵀ
    let Lopt := -F.toBlocks₂₂.hermitianPseudoInverse * F.toBlocks₁₂ᵀ
    primalDualFunc2 M₀ F = (dualObjective M₀ S_gen : EReal) ∧
      primalLagrangian2 M₀ Lopt F = dualObjective M₀ S_gen := by
  intro S_gen Lopt
  let F₁₂ := F.toBlocks₁₂; let F₂₂ := F.toBlocks₂₂; let F₂₂p := F₂₂.hermitianPseudoInverse
  let K := F₂₂p * F₁₂ᵀ
  have hF22K : F₂₂ * K = F₁₂ᵀ := by
    have hker := (Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hF22.isHermitian).mp (range_toEuclideanLin_le_of_range_mulVecLin_le hrange)
    dsimp only [K]; rw [Matrix.sub_mul, Matrix.one_mul] at hker; rw [← Matrix.mul_assoc]
    exact (sub_eq_zero.mp hker).symm
  have hKTF22 : Kᵀ * F₂₂ = F₁₂ := by
    have htr := congrArg Matrix.transpose hF22K
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, (toBlocks₂₂_isSymm hF).eq] at htr
  have hquad : ∀ L : Matrix m n ℝ,
      (augmentedFeedbackLift L)ᵀ * F * augmentedFeedbackLift L =
        S_gen + (L + K)ᵀ * F₂₂ * (L + K) := fun L ↦ by
    have hL_expand : (augmentedFeedbackLift L)ᵀ * F * augmentedFeedbackLift L =
        F.toBlocks₁₁ + F₁₂ * L + Lᵀ * F₁₂ᵀ + Lᵀ * F₂₂ * L := by
      rw [augmentedFeedbackLift_def]; conv_lhs => rw [fromBlocks_of_isSymm hF]
      rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
        Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]; abel
    have hLK : (L + K)ᵀ * F₂₂ * (L + K) =
        Lᵀ * F₂₂ * L + F₁₂ * L + Lᵀ * F₁₂ᵀ + F₁₂ * F₂₂p * F₁₂ᵀ := by
      rw [Matrix.transpose_add, Matrix.add_mul, hKTF22, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_mul, Matrix.mul_assoc (Lᵀ) F₂₂ K, hF22K,
        show F₁₂ * K = F₁₂ * F₂₂p * F₁₂ᵀ from by dsimp only [K]; rw [← Matrix.mul_assoc]]
      abel
    rw [hL_expand, hLK]; dsimp only [S_gen]; abel
  have hLopt_val : primalLagrangian2 M₀ Lopt F = dualObjective M₀ S_gen := by
    rw [primalLagrangian2_def, hquad Lopt, show Lopt + K = 0 from by
        dsimp only [Lopt, K]; rw [Matrix.neg_mul, neg_add_cancel],
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, dualObjective_def]
  have hle : ∀ L, dualObjective M₀ S_gen ≤ primalLagrangian2 M₀ L F := fun L ↦ by
    have htr := hM₀.trace_mul_nonneg (posSemidef_transpose_mul_mul (L + K) hF22)
    rw [primalLagrangian2_def, hquad L, Matrix.mul_add, Matrix.trace_add, dualObjective_def]
    linarith
  rw [primalDualFunc2_def]; exact ⟨le_antisymm (sInf_le ⟨Lopt, congrArg Real.toEReal hLopt_val⟩)
    (le_sInf <| by rintro _ ⟨L, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hle L)), hLopt_val⟩

/-- **Sharp global dual bound under the Bellman LMI**: for ANY matrix `F` satisfying
`∀ L, (r • (A_Lᵀ * F * A_L) - F + W).PosSemidef`, `primalDualFunc2 M₀ F` is bounded above by
`(dualObjective M₀ (discountedPStar A B Q R r) : EReal)`. -/
theorem primalDualFunc2_le_dualObjective [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {M₀ : Matrix n n ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) (hLMI : ∀ L : Matrix m n ℝ,
      (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
        augmentedWeightMatrix Q R).PosSemidef) :
    primalDualFunc2 M₀ F ≤ (dualObjective M₀ (discountedPStar A B Q R r) : EReal) := by
  let Lstar := discountedLStar A B Q R r; let Pstar := discountedPStar A B Q R r
  let J := augmentedFeedbackLift Lstar; let FL := Jᵀ * F * J
  let Acl₀ := A + B * Lstar; let Acl := √r • Acl₀
  obtain ⟨_, _, hL_stab⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  have hAcl_stab : Acl.IsSchurStable := by
    rw [show discountedGain A B R r Pstar = Lstar from (discountedLStar_def A B Q R r).symm]
      at hL_stab; exact isDiscountAdmissibleGain_iff.mp hL_stab
  have hABJ : Matrix.fromCols A B * J = Acl₀ := by
    dsimp only [J, Acl₀]
    rw [augmentedFeedbackLift_def, Matrix.fromCols_mul_fromRows, Matrix.mul_one]
  have hJ_AL_J : Jᵀ * (r • ((augmentedClosedLoop A B Lstar)ᵀ * F *
        augmentedClosedLoop A B Lstar)) * J = Aclᵀ * FL * Acl := by
    rw [Matrix.mul_smul, Matrix.smul_mul, augmentedClosedLoop_eq_lift_mul, Matrix.transpose_mul]
    have hT : Jᵀ * (Matrix.fromCols A B)ᵀ = Acl₀ᵀ := by rw [← hABJ, Matrix.transpose_mul]
    have h1 : Jᵀ * ((Matrix.fromCols A B)ᵀ * Jᵀ * F * (J * Matrix.fromCols A B)) * J =
        Acl₀ᵀ * FL * Acl₀ := by
      calc Jᵀ * ((Matrix.fromCols A B)ᵀ * Jᵀ * F * (J * Matrix.fromCols A B)) * J
        _ = (Jᵀ * (Matrix.fromCols A B)ᵀ) * (Jᵀ * F * J) * (Matrix.fromCols A B * J) := by
            simp only [Matrix.mul_assoc]
        _ = Acl₀ᵀ * FL * Acl₀ := by rw [hT, hABJ]
    rw [h1]; dsimp only [Acl]; rw [smul_transpose_mul_smul, Real.mul_self_sqrt hr.1.le]
  have hstein_diff : Matrix.steinLinearMap Acl (Pstar - FL) =
      Jᵀ * (r • ((augmentedClosedLoop A B Lstar)ᵀ * F * augmentedClosedLoop A B Lstar) - F +
        augmentedWeightMatrix Q R) * J := by
    have hJWJ : Jᵀ * augmentedWeightMatrix Q R * J = Q + Lstarᵀ * R * Lstar := by
      dsimp only [J]
      rw [augmentedFeedbackLift_def, fromRows_one_transpose_mul_augmentedWeightMatrix]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hJ_AL_J, hJWJ,
      show Jᵀ * F * J = FL from rfl, ← steinLinearMap_discountedPStar hr hQ hR hstab,
      map_sub, Matrix.steinLinearMap_apply, Matrix.steinLinearMap_apply]; abel
  have hP_FL_psd : (Pstar - FL).PosSemidef := by
    rw [hAcl_stab.eq_steinSeries_of_steinLinearMap_eq hstein_diff]
    exact hAcl_stab.posSemidef_steinSeries (posSemidef_transpose_mul_mul J (hLMI Lstar))
  have htr : primalLagrangian2 M₀ Lstar F ≤ dualObjective M₀ Pstar := by
    have h0 := hM₀.trace_mul_nonneg hP_FL_psd
    rw [Matrix.mul_sub, Matrix.trace_sub] at h0; rw [primalLagrangian2_def, dualObjective_def]
    linarith
  exact (show primalDualFunc2 M₀ F ≤ _ from sInf_le ⟨Lstar, rfl⟩).trans
    (EReal.coe_le_coe_iff.mpr htr)

/-- **Situation 2 combined theorem**: under `F.IsSymm` and `M₀.PosSemidef`, gives the exact
Moore–Penrose evaluation and PD replacement identity when `F.toBlocks₂₂.PosSemidef` and
`range F₁₂ᵀ ≤ range F₂₂`, and the sharp global dual upper bound under the Bellman LMI. -/
theorem theorem1_situation2 [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {M₀ : Matrix n n ℝ} {r : ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) (hF : F.IsSymm) :
    (F.toBlocks₂₂.PosSemidef →
      LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin →
        (primalDualFunc2 M₀ F =
          (dualObjective M₀
            (F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂.hermitianPseudoInverse *
              F.toBlocks₁₂ᵀ) : EReal) ∧
        ∃ Fbar₂₂ : Matrix m m ℝ, Fbar₂₂.PosDef ∧
          F.toBlocks₁₂ * Fbar₂₂⁻¹ * F.toBlocks₁₂ᵀ =
            F.toBlocks₁₂ * F.toBlocks₂₂.hermitianPseudoInverse * F.toBlocks₁₂ᵀ)) ∧
      ((∀ L : Matrix m n ℝ,
          (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
            augmentedWeightMatrix Q R).PosSemidef) →
        primalDualFunc2 M₀ F ≤ (dualObjective M₀ (discountedPStar A B Q R r) : EReal)) :=
  ⟨fun hF22 hrange ↦ ⟨(primalDualFunc2_eq_hermitianPseudoInverse hM₀ hF hF22 hrange).1,
      theorem1_situation2_extension hF22 hrange⟩,
    primalDualFunc2_le_dualObjective hr hQ hR hstab hdet hM₀⟩

private lemma situation3_neg_hess [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    {M₀ : Matrix n n ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM₀ : M₀.PosDef) (hF : F.IsSymm) (hnot : ¬ F.toBlocks₂₂.PosSemidef) :
    primalDualFunc2 M₀ F = ⊥ := by
  obtain ⟨v, hv_neg⟩ : ∃ v : m → ℝ, v ⬝ᵥ (F.toBlocks₂₂ *ᵥ v) < 0 := by
    by_contra! hnonneg
    exact hnot (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (toBlocks₂₂_isSymm hF)) fun v ↦ by simpa using hnonneg v)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : n → ℝ := fun j ↦ if j = i₀ then 1 else 0
  have he_pos : 0 < e ⬝ᵥ (M₀ *ᵥ e) := hM₀.dotProduct_mulVec_pos fun h0 ↦ by
    have h : (if i₀ = i₀ then (1 : ℝ) else 0) = 0 := congrFun h0 i₀
    split_ifs at h with heq <;> [exact one_ne_zero h; exact heq rfl]
  let L₀ := Matrix.vecMulVec v e; let a := (M₀ * (L₀ᵀ * F.toBlocks₂₂ * L₀)).trace
  have ha_neg : a < 0 := by
    rw [show a = _ from trace_mul_vecMulVec_quad M₀ F.toBlocks₂₂ v e]
    exact mul_neg_of_pos_of_neg he_pos hv_neg
  let b := (M₀ * (L₀ᵀ * F.toBlocks₁₂ᵀ + F.toBlocks₁₂ * L₀)).trace
  let d := (M₀ * F.toBlocks₁₁).trace
  rw [EReal.eq_bot_iff_forall_lt]; intro y
  let t := max 1 ((|b| + |d - y| + 1) / (-a))
  have ht1 : 1 ≤ t := le_max_left 1 _; have hma_pos : 0 < -a := neg_pos.mpr ha_neg
  have hbound : |b| + |d - y| + 1 ≤ t * (-a) :=
    (div_mul_cancel₀ _ hma_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) hma_pos.le)
  have hval : primalLagrangian2 M₀ (t • L₀) F < y := by
    rw [primalLagrangian2_eq_blocks M₀ (t • L₀) hF, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have hsq : t * (|b| + |d - y| + 1) ≤ t ^ 2 * (-a) := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hbound ht0
    have hb1 : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht0
    have hd1 : d - y + 1 ≤ t * (|d - y| + 1) :=
      (by linarith [le_abs_self (d - y)] : d - y + 1 ≤ |d - y| + 1).trans
        (by simpa using mul_le_mul_of_nonneg_right ht1 (by positivity : 0 ≤ |d - y| + 1))
    have hsum : (M₀ * (L₀ᵀ * F.toBlocks₁₂ᵀ)).trace + (M₀ * (F.toBlocks₁₂ * L₀)).trace = b := by
      simp only [b, Matrix.mul_add, Matrix.trace_add]
    change t ^ 2 * a + t * (M₀ * (L₀ᵀ * F.toBlocks₁₂ᵀ)).trace +
        t * (M₀ * (F.toBlocks₁₂ * L₀)).trace + d < y; nlinarith
  exact (show primalDualFunc2 M₀ F ≤ _ from sInf_le ⟨t • L₀, rfl⟩).trans_lt
    (EReal.coe_lt_coe_iff.mpr hval)

private lemma situation3_range_fail [Fintype n] [DecidableEq n] [Fintype m]
    {M₀ : Matrix n n ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM₀ : M₀.PosDef) (hF : F.IsSymm) (h22 : F.toBlocks₂₂.PosSemidef)
    (hnot_range : ¬ (LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤
      LinearMap.range F.toBlocks₂₂.mulVecLin)) :
    primalDualFunc2 M₀ F = ⊥ := by
  classical
  let F₂₂ := F.toBlocks₂₂; let P : Matrix m m ℝ := 1 - F₂₂ * F₂₂.hermitianPseudoInverse
  have hP_ne : P * F.toBlocks₁₂ᵀ ≠ 0 := fun h0 ↦ hnot_range fun _ ⟨x, hx⟩ ↦ by
    obtain ⟨u, hu⟩ :=
      ((Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
        h22.isHermitian).mpr h0) ⟨WithLp.toLp 2 x, rfl⟩
    exact ⟨u.ofLp, by rw [← hx]; exact congrArg WithLp.ofLp hu⟩
  obtain ⟨i₀, j₀, hij⟩ : ∃ (i₀ : m) (j₀ : n), (P * F.toBlocks₁₂ᵀ) i₀ j₀ ≠ 0 := by
    by_contra! hzero; exact hP_ne (Matrix.ext fun i j ↦ hzero i j)
  let e : n → ℝ := fun j ↦ if j = j₀ then 1 else 0
  let v : m → ℝ := (P * F.toBlocks₁₂ᵀ) *ᵥ e
  let x : n → ℝ := M₀⁻¹ *ᵥ e; let L₀ : Matrix m n ℝ := Matrix.vecMulVec v x
  have hvi₀ : v i₀ ≠ 0 := by
    rwa [show v i₀ = (P * F.toBlocks₁₂ᵀ) i₀ j₀ by simp [v, e, Matrix.mulVec, dotProduct]]
  have hvv_pos : 0 < v ⬝ᵥ v :=
    lt_of_lt_of_le (mul_self_pos.mpr hvi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀))
  have hFP : F₂₂ * P = 0 := by
    dsimp only [P]; rw [Matrix.mul_sub, Matrix.mul_one,
      (Matrix.commute_hermitianPseudoInverse F₂₂).eq, ← Matrix.mul_assoc,
      Matrix.mul_hermitianPseudoInverse_mul h22.isHermitian, sub_self]
  have hFL₀ : F₂₂ * L₀ = 0 := by
    have hFv : F₂₂ *ᵥ v = 0 := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hFP, Matrix.zero_mul, Matrix.zero_mulVec]
    ext i j; rw [show (F₂₂ * L₀) i j = (F₂₂ *ᵥ v) i * x j by
      simp only [Matrix.mul_apply, L₀, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, mul_assoc], hFv, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  have hquad0 : (M₀ * (L₀ᵀ * F₂₂ * L₀)).trace = 0 := by
    rw [Matrix.mul_assoc (L₀ᵀ) F₂₂ L₀, hFL₀, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
  have hMLT : M₀ * L₀ᵀ = Matrix.vecMulVec e v := by
    have hMx : M₀ *ᵥ x = e := by
      dsimp only [x]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₀.isUnit),
        Matrix.one_mulVec]
    ext a k; have hMa := congrFun hMx a
    calc (M₀ * L₀ᵀ) a k = (∑ b, M₀ a b * x b) * v k := by
          simp only [L₀, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
            Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = e a * v k := by simpa [Matrix.mulVec, dotProduct] using congrArg (· * v k) hMa
  have hP_symm : P.IsSymm := Matrix.isSymm_one.sub
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_hermitianPseudoInverse F₂₂))
  have hP_idem : P * P = P := by
    dsimp only [P]; rw [← Matrix.hermitianRangeProj_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.hermitianRangeProj_mul_self]; abel
  have hv_dot : v ⬝ᵥ (F.toBlocks₁₂ᵀ *ᵥ e) = v ⬝ᵥ v := by
    let u := F.toBlocks₁₂ᵀ *ᵥ e; have hv_u : v = P *ᵥ u := by simp [v, u, Matrix.mulVec_mulVec]
    have hPPu : Pᵀ *ᵥ (P *ᵥ u) = P *ᵥ u := by rw [hP_symm.eq, Matrix.mulVec_mulVec, hP_idem]
    calc v ⬝ᵥ u = u ⬝ᵥ (P *ᵥ u) := by rw [hv_u, dotProduct_comm]
      _ = u ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ u)) := by rw [hPPu]
      _ = (u ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ u) := Matrix.dotProduct_mulVec u Pᵀ (P *ᵥ u)
      _ = v ⬝ᵥ v := by rw [Matrix.vecMul_transpose, ← hv_u]
  have htr_lin1 : (M₀ * (L₀ᵀ * F.toBlocks₁₂ᵀ)).trace = v ⬝ᵥ v := by
    rw [← Matrix.mul_assoc, hMLT, ← hv_dot]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have htr_lin2 : (M₀ * (F.toBlocks₁₂ * L₀)).trace = v ⬝ᵥ v := by
    rw [← htr_lin1, ← Matrix.trace_transpose (M₀ * (F.toBlocks₁₂ * L₀)), Matrix.transpose_mul,
      Matrix.transpose_mul, hM₀.isHermitian.isSymm.eq, Matrix.trace_mul_comm _ M₀]
  rw [EReal.eq_bot_iff_forall_lt]; intro y
  let d := (M₀ * F.toBlocks₁₁).trace; let s := (|d - y| + 1) / (2 * (v ⬝ᵥ v))
  have hval : primalLagrangian2 M₀ ((-s) • L₀) F < y := by
    rw [primalLagrangian2_eq_blocks M₀ ((-s) • L₀) hF, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [hquad0, htr_lin1, htr_lin2, mul_zero, zero_add]
    have h2vv : 0 < 2 * (v ⬝ᵥ v) := by linarith
    have hs_mul : s * (2 * (v ⬝ᵥ v)) = |d - y| + 1 := div_mul_cancel₀ _ h2vv.ne'
    have hdy : d - y ≤ |d - y| := le_abs_self _
    change (-s) * (v ⬝ᵥ v) + (-s) * (v ⬝ᵥ v) + d < y; nlinarith
  exact (show primalDualFunc2 M₀ F ≤ _ from sInf_le ⟨(-s) • L₀, rfl⟩).trans_lt
    (EReal.coe_lt_coe_iff.mpr hval)

/-- **Situation 3 (unboundedness below)**: when `n` is nonempty, `M₀.PosDef`, `F.IsSymm`, and
either `¬ F.toBlocks₂₂.PosSemidef` or
`¬ (LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin)`,
`primalDualFunc2 M₀ F = ⊥`. -/
theorem theorem1_situation3 [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    {M₀ : Matrix n n ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hM₀ : M₀.PosDef) (hF : F.IsSymm)
    (hbad : ¬ F.toBlocks₂₂.PosSemidef ∨
      ¬ (LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin)) :
    primalDualFunc2 M₀ F = ⊥ := by
  by_cases h22 : F.toBlocks₂₂.PosSemidef
  · exact situation3_range_fail hM₀ hF h22 (hbad.elim (fun h ↦ False.elim (h h22)) id)
  · exact situation3_neg_hess hM₀ hF h22

/-- Reduced Schur-complement dual SDP feasibility before introducing the slack matrix `M`. -/
@[expose] def Problem3ReducedFeasible [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  F.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
    (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
      augmentedWeightMatrix Q R).PosSemidef

/-- Definitional unfolding of `Problem3ReducedFeasible`. -/
theorem problem3ReducedFeasible_def [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    Problem3ReducedFeasible A B Q R r F = (F.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
      (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R).PosSemidef) := rfl

/-- Characterization of `Problem3ReducedFeasible`. -/
@[simp, grind =]
lemma problem3ReducedFeasible_iff [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} :
    Problem3ReducedFeasible A B Q R r F ↔ F.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
      (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R).PosSemidef := Iff.rfl

/-- **Slack-variable equivalence between the reduced dual SDP and Problem 3**: equal `EReal`
suprema, exact maximizer correspondence `(F, schurElim F)`, and `M = schurElim F` when
`M₀.PosDef`. -/
theorem theorem1_slack_equivalence [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    {M₀ : Matrix n n ℝ} (r : ℝ) (hM₀ : M₀.PosSemidef) :
    sSup ((fun F ↦ (dualObjective M₀ (schurElim F) : EReal)) ''
        {F | Problem3ReducedFeasible A B Q R r F}) =
      sSup ((fun p : Matrix (n ⊕ m) (n ⊕ m) ℝ × Matrix n n ℝ ↦
        (dualObjective M₀ p.2 : EReal)) '' {p | Problem3Feasible A B Q R r p.1 p.2}) ∧
      (∀ F, (Problem3ReducedFeasible A B Q R r F ∧
          ∀ F', Problem3ReducedFeasible A B Q R r F' →
            dualObjective M₀ (schurElim F') ≤ dualObjective M₀ (schurElim F)) ↔
          (Problem3Feasible A B Q R r F (schurElim F) ∧
          ∀ F' M', Problem3Feasible A B Q R r F' M' →
            dualObjective M₀ M' ≤ dualObjective M₀ (schurElim F))) ∧
      (M₀.PosDef → ∀ F M, Problem3Feasible A B Q R r F M →
        (∀ F' M', Problem3Feasible A B Q R r F' M' →
          dualObjective M₀ M' ≤ dualObjective M₀ M) →
        M = schurElim F ∧ Problem3ReducedFeasible A B Q R r F ∧
          ∀ F', Problem3ReducedFeasible A B Q R r F' →
            dualObjective M₀ (schurElim F') ≤ dualObjective M₀ (schurElim F)) := by
  classical
  have hred : ∀ F, Problem3ReducedFeasible A B Q R r F →
      Problem3Feasible A B Q R r F (schurElim F) := fun F ⟨hFs, hF22, h1⟩ ↦
    problem3Feasible_iff.mpr ⟨hFs, schurElim_isSymm hFs, hF22, h1, by rw [sub_self]; exact .zero⟩
  have hp3 : ∀ F M, Problem3Feasible A B Q R r F M →
      Problem3ReducedFeasible A B Q R r F ∧
        dualObjective M₀ M ≤ dualObjective M₀ (schurElim F) := fun F M hfeas ↦ by
    obtain ⟨hFs, _, hF22, h1, h2⟩ := problem3Feasible_iff.mp hfeas
    have htr := hM₀.trace_mul_nonneg h2
    rw [Matrix.mul_sub, Matrix.trace_sub] at htr; rw [dualObjective_def, dualObjective_def]
    exact ⟨⟨hFs, hF22, h1⟩, by linarith⟩
  refine ⟨le_antisymm (sSup_le ?_) (sSup_le ?_), fun F ↦ ⟨fun ⟨hF, hmax⟩ ↦ ?_, fun ⟨hF, hmax⟩ ↦ ?_⟩,
    fun hM₀_pd F M hfeas hmax ↦ ?_⟩
  · rintro _ ⟨F, hF, rfl⟩; exact le_sSup ⟨(F, schurElim F), hred F hF, rfl⟩
  · rintro _ ⟨⟨F, M⟩, hFM, rfl⟩; obtain ⟨hFred, hle⟩ := hp3 F M hFM
    exact (EReal.coe_le_coe_iff.mpr hle).trans (le_sSup ⟨F, hFred, rfl⟩)
  · exact ⟨hred F hF, fun F' M' hFM' ↦ (hp3 F' M' hFM').2.trans (hmax F' (hp3 F' M' hFM').1)⟩
  · exact ⟨(hp3 F (schurElim F) hF).1, fun F' hF' ↦ hmax F' (schurElim F') (hred F' hF')⟩
  · obtain ⟨hFred, hle⟩ := hp3 F M hfeas; have hge := hmax F (schurElim F) (hred F hFred)
    have h2 := (problem3Feasible_iff.mp hfeas).2.2.2.2
    have htr0 : (M₀ * (schurElim F - M)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub]; rw [dualObjective_def, dualObjective_def] at hle hge
      linarith
    have hzero : schurElim F - M = 0 := by
      have hinv := congrArg (M₀⁻¹ * ·) ((hM₀_pd.posSemidef.trace_mul_eq_zero_iff h2).mp htr0)
      rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hM₀_pd.isUnit),
        Matrix.one_mul, Matrix.mul_zero] at hinv
    have hEq : M = schurElim F := (sub_eq_zero.mp hzero).symm
    exact ⟨hEq, hFred, fun F' hF' ↦ hEq ▸ hmax F' (schurElim F') (hred F' hF')⟩

/-- **Lagrangian strong duality**: for `r ∈ (0, 1]`, `Q.PosSemidef`, `R.PosDef`, stabilizable
`(A, B)`, detectable `(A, CFC.sqrt Q)`, and `M₀.PosSemidef`, `primalDualFunc1` is bounded above by
`dualObjective M₀ (discountedPStar A B Q R r)` and achieves equality at `(0, discountedHStar)`
and at `discountedPrimalSStar`. -/
theorem theorem1_primalDual_strong_duality [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {M₀ : Matrix n n ℝ} {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) :
    (∀ F₀ F : Matrix (n ⊕ m) (n ⊕ m) ℝ, F₀.PosSemidef → F.IsSymm →
      primalDualFunc1 A B Q R M₀ r F₀ F ≤ (dualObjective M₀ (discountedPStar A B Q R r) : EReal)) ∧
      primalDualFunc1 A B Q R M₀ r 0 (discountedHStar A B Q R r) =
        (dualObjective M₀ (discountedPStar A B Q R r) : EReal) ∧
      primalObjective Q R (discountedPrimalSStar A B Q R M₀ r) =
        dualObjective M₀ (discountedPStar A B Q R r) := by
  have hcert := problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet
  obtain ⟨hHs, _, hH22, _, _⟩ := problem3Feasible_iff.mp hcert
  have hH_schur : schurElim (discountedHStar A B Q R r) = discountedPStar A B Q R r := by
    rw [schurElim_def]
    exact discountedHStar_schur_eq_discountedPStar hQ hR hstab (Set.Ioc_subset_Icc_self hr)
  have hsit := theorem1_situation1 A B Q R hr.1.le hM₀ hHs hH22
  have hD1_star : primalDualFunc1 A B Q R M₀ r 0 (discountedHStar A B Q R r) =
      (dualObjective M₀ (discountedPStar A B Q R r) : EReal) := by
    have h1 := (primalDualFunc1_eq A B M₀ r hQ.isHermitian.isSymm hR.isHermitian.isSymm
      Matrix.isSymm_zero hHs).1 fun L ↦ by
        simpa [sub_zero] using hsit.2.2.2.mpr (by rwa [hH_schur]) L
    rw [h1, hsit.1, hH_schur]
  have hprimal_star : primalObjective Q R (discountedPrimalSStar A B Q R M₀ r) =
      dualObjective M₀ (discountedPStar A B Q R r) := by
    obtain ⟨_, _, hLstar_adm⟩ := isStabilizingDiscountedDARE_iff.mp
      (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
    rw [show discountedGain A B R r (discountedPStar A B Q R r) = discountedLStar A B Q R r from
      (discountedLStar_def A B Q R r).symm] at hLstar_adm
    rw [primalObjective_def, discountedPrimalSStar_def, augmentedFeedbackLift_def,
      trace_augmentedWeight_lift_mul, ← slqCostStein_def,
      slqCostStein_eq_completion_of_squares hr hQ hR hstab hdet hLstar_adm, sub_self,
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero,
      add_zero, dualObjective_def, Matrix.trace_mul_comm]
  refine ⟨fun F₀ F hF₀ hF ↦ ?_, hD1_star, hprimal_star⟩
  have h1 := primalDualFunc1_eq A B M₀ r hQ.isHermitian.isSymm hR.isHermitian.isSymm
    hF₀.isHermitian.isSymm hF
  by_cases hL : ∀ L : Matrix m n ℝ,
      (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F - F₀ +
        augmentedWeightMatrix Q R).PosSemidef
  · rw [h1.1 hL]
    exact primalDualFunc2_le_dualObjective hr hQ hR hstab hdet hM₀ fun L ↦
      (exists_posSemidef_sub_bellmanLMI_iff A B Q R r L F).mp ⟨F₀, hF₀, hL L⟩
  · rw [h1.2 hL]; exact bot_le

end LagrangianDual

/-! ### 4. Concrete `Fin` non-vacuity and errata witnesses -/

section Witnesses

private lemma posDef_witnessCoupled : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [show star x ⬝ᵥ !![2, 1; 1, 2] *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 from by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Coupled open-loop unstable `Fin 2` witness certifying joint satisfiability of
`Problem2Feasible`, `proposition1_problem2_equiv`, `theorem1_primalDual_strong_duality`, and
infeasibility of `Problem2LiteralFeasible`. -/
theorem witness_problem2_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let r : ℝ := 1 / 2
    ¬ A.IsSchurStable ∧ (∀ L S, ¬ Problem2LiteralFeasible A B M₀ r L S) ∧
      Problem2Feasible A B M₀ r
        (discountedLStar A B Q R r) (discountedPrimalSStar A B Q R M₀ r) ∧
      primalObjective Q R (discountedPrimalSStar A B Q R M₀ r) =
        dualObjective M₀ (discountedPStar A B Q R r) ∧
      primalDualFunc1 A B Q R M₀ r 0 (discountedHStar A B Q R r) =
        (dualObjective M₀ (discountedPStar A B Q R r) : EReal) := by
  intro A B Q R M₀ r
  have hr : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hQ := posDef_witnessCoupled; have hR := posDef_witnessCoupled
  have hM₀ := posDef_witnessCoupled
  have hstab : Matrix.IsStabilizable A B :=
    ⟨A, by simpa [B] using Matrix.isSchurStable_zero (n := Fin 2)⟩
  have hdet := isDetectable_cfc_sqrt_of_posDef A hQ
  have hA_unstab : ¬ A.IsSchurStable := fun hm ↦ by
    have h11 : Tendsto (fun k : ℕ ↦ (A ^ k) 1 1) atTop (𝓝 0) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hm) 1)) 1
    have hpow : ∀ k : ℕ, (A ^ k) 1 0 = 0 ∧ (A ^ k) 1 1 = 2 ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => simp [A, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
    have hlt := (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one (x := (2 : ℝ))).mp
      (h11.congr fun k ↦ (hpow k).2); norm_num at hlt
  have hP2 := (proposition1_problem2_equiv hr hM₀ hQ.posSemidef hR hstab hdet).2.2
  have hSD := theorem1_primalDual_strong_duality hr hQ.posSemidef hR hstab hdet hM₀.posSemidef
  exact ⟨hA_unstab, not_problem2LiteralFeasible A B M₀ r, hP2.1, hSD.2.2, hSD.2.1⟩

/-- Concrete `Fin 1`/`Fin 2` Situation 2 witness on a valid stabilizable/detectable system
(`Q ≻ 0`, `R ≻ 0`, `r = 1 / 2`): `F` satisfies `F₂₂ succeq 0`, `range F₁₂ᵀ ≤ range F₂₂`, and the
Bellman LMI for all `L`, yet no positive-definite `Fbar₂₂` preserving `F₁₁ - F₁₂ * F₂₂⁺ * F₁₂ᵀ`
satisfies the Bellman LMI of Problem 3. -/
theorem witness_situation2_extension_violates_lmi :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![10]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let r : ℝ := 1 / 2
    let F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks (Matrix.of ![![2]]) (Matrix.of ![![2, 0]]) (Matrix.of ![![2], ![0]])
        (Matrix.diagonal ![1, 0])
    r ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.PosDef ∧ R.PosDef ∧ Matrix.IsStabilizable A B ∧
      Matrix.IsDetectable A (CFC.sqrt Q) ∧ F.IsSymm ∧ F.toBlocks₂₂.PosSemidef ∧
      ¬ F.toBlocks₂₂.PosDef ∧
      LinearMap.range F.toBlocks₁₂ᵀ.mulVecLin ≤ LinearMap.range F.toBlocks₂₂.mulVecLin ∧
      (∀ L : Matrix (Fin 2) (Fin 1) ℝ,
        (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
          augmentedWeightMatrix Q R).PosSemidef) ∧
      ∀ Fbar₂₂ : Matrix (Fin 2) (Fin 2) ℝ, Fbar₂₂.PosDef →
        F.toBlocks₁₂ * Fbar₂₂⁻¹ * F.toBlocks₁₂ᵀ =
          F.toBlocks₁₂ * F.toBlocks₂₂.hermitianPseudoInverse * F.toBlocks₁₂ᵀ →
        let Fbar := Matrix.fromBlocks F.toBlocks₁₁ F.toBlocks₁₂ F.toBlocks₁₂ᵀ Fbar₂₂
        ¬ (r • ((Matrix.fromCols A B)ᵀ * schurElim Fbar * Matrix.fromCols A B) - Fbar +
            augmentedWeightMatrix Q R).PosSemidef := by
  intro A B Q R r F
  have hQ_pd : Q.PosDef := by
    rw [show Q = Matrix.diagonal ![10] by ext i j; fin_cases i; fin_cases j; rfl]
    exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hR_pd : R.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hF_symm : F.IsSymm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [F]
  have hF22_eq : F.toBlocks₂₂ = Matrix.diagonal ![1, 0] := Matrix.toBlocks_fromBlocks₂₂ _ _ _ _
  have hF22_idem : F.toBlocks₂₂ * F.toBlocks₂₂ = F.toBlocks₂₂ := by
    rw [hF22_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hF22_psd : F.toBlocks₂₂.PosSemidef := by
    rw [show F.toBlocks₂₂ = F.toBlocks₂₂ᴴ * F.toBlocks₂₂ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (toBlocks₂₂_isSymm hF_symm).eq, hF22_idem]]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hpinv : F.toBlocks₂₂.hermitianPseudoInverse = F.toBlocks₂₂ :=
    (Matrix.eq_hermitianPseudoInverse_of_penrose hF22_psd.isHermitian
      (by rw [hF22_idem, hF22_idem]) (by rw [hF22_idem, hF22_idem])
      (by rw [hF22_idem]; exact hF22_psd.isHermitian)
      (by rw [hF22_idem]; exact hF22_psd.isHermitian)).symm
  have hLMI : ∀ L : Matrix (Fin 2) (Fin 1) ℝ,
      (r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
        augmentedWeightMatrix Q R).PosSemidef := fun L ↦ by
    let M := r • ((augmentedClosedLoop A B L)ᵀ * F * augmentedClosedLoop A B L) - F +
      augmentedWeightMatrix Q R
    have hM_symm : M.IsSymm := ((isSymm_transpose_mul_mul (augmentedClosedLoop A B L)
      hF_symm).smul r).sub hF_symm |>.add (augmentedWeightMatrix_isSymm
        hQ_pd.isHermitian.isSymm hR_pd.isHermitian.isSymm)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hM_symm)
      fun z ↦ ?_
    rw [show star z ⬝ᵥ M *ᵥ z = 4 * z (Sum.inl 0) ^ 2 + (2 * z (Sum.inl 0) - z (Sum.inr 0)) ^ 2 +
        (1 / 2 : ℝ) * (L 0 0 + 2) ^ 2 * z (Sum.inr 1) ^ 2 from by
      simp only [M, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one,
        Fintype.sum_sum_type, augmentedClosedLoop_eq_fromBlocks, augmentedWeightMatrix_def,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, A, B, Q, R, F, r, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.isValue, Matrix.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]; norm_num; ring]; positivity
  refine ⟨⟨by norm_num, by norm_num⟩, hQ_pd, hR_pd, ⟨0, by simpa [A] using
      Matrix.isSchurStable_zero⟩, isDetectable_cfc_sqrt_of_posDef A hQ_pd, hF_symm, hF22_psd,
    fun hpd ↦ by have h11 := hpd.diag_pos (i := (1 : Fin 2)); rw [hF22_eq] at h11; simp at h11,
    by rintro _ ⟨x, rfl⟩; refine ⟨![2 * x 0, 0], ?_⟩; ext i; fin_cases i <;>
       simp [F, hF22_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm],
    hLMI, fun Fbar₂₂ hFbar_pd hschur_eq hC1 ↦ ?_⟩
  let Fbar := Matrix.fromBlocks F.toBlocks₁₁ F.toBlocks₁₂ F.toBlocks₁₂ᵀ Fbar₂₂
  have hS_eq : schurElim Fbar = Matrix.of ![![-2]] := by
    rw [schurElim_def]; change F.toBlocks₁₁ - F.toBlocks₁₂ * Fbar₂₂⁻¹ * F.toBlocks₁₂ᵀ = _
    rw [hschur_eq, hpinv]; ext i j; fin_cases i; fin_cases j
    simp [F, hF22_eq, Matrix.vecMul, dotProduct]; norm_num
  have hdiag_val : (r • ((Matrix.fromCols A B)ᵀ * schurElim Fbar * Matrix.fromCols A B) -
      Fbar + augmentedWeightMatrix Q R) (Sum.inr 1) (Sum.inr 1) = -Fbar₂₂ 1 1 := by
    rw [hS_eq]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, augmentedWeightMatrix_def, Matrix.fromBlocks_apply₂₂, Fbar,
      Matrix.fromCols_apply_inr, A, B, Q, R, r, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_one, smul_eq_mul]; norm_num; ring
  linarith [hC1.diag_nonneg (i := Sum.inr 1), hdiag_val, hFbar_pd.diag_pos (i := (1 : Fin 2))]

end Witnesses

end Papers.arxiv_2412_17230
