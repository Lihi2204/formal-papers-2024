module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Optimal Basis Identification, Candidate Recovery, and Indicator Inequalities

Linear-algebraic and combinatorial foundations for finite termination in Nesterov's greedy
parabolic target-following methods (`arXiv:2412.14934v1`, Section 7):

1. Unique strictly complementary optimal solutions (`IsPrimalDualOptimal`,
   `IsUniqueStrictCompOpt`), optimal basis `optBasis`, linear independence of optimal-basis columns
   and rows, `(optBasis xStar).card = Fintype.card m`, and `isUnit_submatrix_optBasis`.
2. Top-`m` trial bases (`IsTrialBasis`), antitone permutation characterization
   (`isTrialBasis_iff_exists_perm`), and uniqueness under strict separation
   (`isTrialBasis_eq_of_strict_sep`).
3. Candidate primal–dual recovery (`basisCandX`, `basisCandY`, `basisCandS`), optimality test,
   re-indexing invariance, and exact recovery at `optBasis xStar`.
4. Symmetric Cholesky-based recovery (`basisSigma`, positive definiteness, closed-form inverse,
   `cholesky_candX_eq`, `cholesky_candY_eq`).
5. Finite-sum harmonic and inverse-square inequalities (`card_sq_le_sum_mul_sum_inv`,
   `card_cube_le_sum_sq_mul_sum_inv_sq`) and a concrete `Fin 1 × Fin 2` non-vacuity witness.

## Main declarations

- `IsPrimalDualOptimal`, `IsUniqueStrictCompOpt`, `optBasis`, `linearIndependent_cols_optBasis`,
  `linearIndependent_rows_optBasis`, `card_optBasis_eq`, `isUnit_submatrix_optBasis`.
- `IsTrialBasis`, `isTrialBasis_iff_exists_perm`, `isTrialBasis_eq_of_strict_sep`.
- `basisCandX`, `basisCandY`, `basisCandS`, `isPrimalDualOptimal_basisCand_of_nonneg`,
  `basisCandX_congr_equiv`, `basisCandY_congr_equiv`, `basisCandS_congr_equiv`,
  `basisCandX_optBasis_eq`, `basisCandY_optBasis_eq`, `basisCandS_optBasis_eq`.
- `basisSigma`, `isSymm_basisSigma`, `posDef_basisSigma`, `isUnit_basisSigma`, `basisSigma_inv_eq`,
  `cholesky_candX_eq`, `cholesky_candY_eq`.
- `card_sq_le_sum_mul_sum_inv`, `card_cube_le_sum_sq_mul_sum_inv_sq`,
  `exists_isUniqueStrictCompOpt_fin1_fin2`.

## Source correspondence

Compiled source `arXiv:2412.14934v1` (`sc-Fin`):
- `\label{eq-Cand}`: `IsTrialBasis`, `isTrialBasis_iff_exists_perm`, `basisCandX`, `basisCandY`,
  `basisCandS`, `mulVec_basisCandX`, `basisCandS_eq_dualSlack`,
  `isPrimalDualOptimal_basisCand_of_nonneg`.
- `\label{eq-NonDG}`, `\label{th-Fin}`: `IsPrimalDualOptimal`, `IsUniqueStrictCompOpt`, `optBasis`,
  `card_optBasis_eq`, `isUnit_submatrix_optBasis`, `isTrialBasis_eq_of_strict_sep`,
  `basisCandX_optBasis_eq`, `basisCandY_optBasis_eq`, `basisCandS_optBasis_eq`.
- `\label{th-Awake}`: `card_sq_le_sum_mul_sum_inv`, `card_cube_le_sum_sq_mul_sum_inv_sq`.
- `\label{eq-Cand1}`: `basisSigma`, `isSymm_basisSigma`, `posDef_basisSigma`, `isUnit_basisSigma`,
  `basisSigma_inv_eq`, `cholesky_candX_eq`, `cholesky_candY_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_14934

open scoped Matrix

/-! ### Unique strictly complementary optimal solution and optimal basis -/

section OptBasisDef
variable {n : Type*} [Fintype n]

/-- The optimal basis associated with a primal vector `xStar`, consisting of the indices where
`0 < xStar i`. -/
noncomputable def optBasis (xStar : n → ℝ) : Finset n :=
  Finset.univ.filter (fun i ↦ 0 < xStar i)

lemma optBasis_def (xStar : n → ℝ) :
    optBasis xStar = Finset.univ.filter (fun i ↦ 0 < xStar i) := rfl

@[simp, grind =] lemma mem_optBasis_iff {xStar : n → ℝ} {i : n} :
    i ∈ optBasis xStar ↔ 0 < xStar i := by simp [optBasis]

end OptBasisDef

section OptimalBasis
variable {m n : Type*} [Fintype m] [Fintype n]

/-- A primal–dual triple `(x, s, y)` is optimal for the standard-form linear program `(A, b, c)` if
`x` is primal optimal, `y` is dual optimal, and `s` equals the dual slack `c - Aᵀ *ᵥ y`. -/
def IsPrimalDualOptimal (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x s : n → ℝ) (y : m → ℝ) : Prop :=
  LinearProgramming.IsPrimalOptimal A b c x ∧
    LinearProgramming.IsDualOptimal A b c y ∧
    s = LinearProgramming.dualSlack A c y

lemma isPrimalDualOptimal_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (x s : n → ℝ)
    (y : m → ℝ) :
    IsPrimalDualOptimal A b c x s y = (LinearProgramming.IsPrimalOptimal A b c x ∧
      LinearProgramming.IsDualOptimal A b c y ∧ s = LinearProgramming.dualSlack A c y) := rfl

/-- A primal–dual triple `(xStar, sStar, yStar)` is the unique strictly complementary optimal
solution of `(A, b, c)` if it is primal–dual optimal, is the unique optimal primal–dual triple, and
satisfies `0 < xStar i + sStar i` for every coordinate `i`. -/
def IsUniqueStrictCompOpt (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xStar sStar : n → ℝ) (yStar : m → ℝ) : Prop :=
  IsPrimalDualOptimal A b c xStar sStar yStar ∧
    (∀ x' s' y', IsPrimalDualOptimal A b c x' s' y' → x' = xStar ∧ s' = sStar ∧ y' = yStar) ∧
    (∀ i, 0 < xStar i + sStar i)

lemma isUniqueStrictCompOpt_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (xStar sStar : n → ℝ)
    (yStar : m → ℝ) :
    IsUniqueStrictCompOpt A b c xStar sStar yStar =
      (IsPrimalDualOptimal A b c xStar sStar yStar ∧
        (∀ x' s' y', IsPrimalDualOptimal A b c x' s' y' → x' = xStar ∧ s' = sStar ∧ y' = yStar) ∧
        (∀ i, 0 < xStar i + sStar i)) := rfl

variable {A : Matrix m n ℝ} {b : m → ℝ} {c x s xStar sStar : n → ℝ} {y yStar : m → ℝ}

@[simp, grind =] lemma isPrimalDualOptimal_iff :
    IsPrimalDualOptimal A b c x s y ↔ LinearProgramming.IsPrimalOptimal A b c x ∧
      LinearProgramming.IsDualOptimal A b c y ∧ s = LinearProgramming.dualSlack A c y := .rfl
/-- The primal component of an optimal primal–dual triple is primal optimal. -/
theorem IsPrimalDualOptimal.isPrimalOptimal (h : IsPrimalDualOptimal A b c x s y) :
    LinearProgramming.IsPrimalOptimal A b c x := h.1
/-- The dual component of an optimal primal–dual triple is dual optimal. -/
theorem IsPrimalDualOptimal.isDualOptimal (h : IsPrimalDualOptimal A b c x s y) :
    LinearProgramming.IsDualOptimal A b c y := h.2.1
/-- The slack component of an optimal primal–dual triple equals `LinearProgramming.dualSlack`. -/
theorem IsPrimalDualOptimal.dualSlack_eq (h : IsPrimalDualOptimal A b c x s y) :
    s = LinearProgramming.dualSlack A c y := h.2.2
/-- Every coordinate of the primal component of an optimal primal–dual triple is nonnegative. -/
theorem IsPrimalDualOptimal.primal_nonneg (h : IsPrimalDualOptimal A b c x s y) (i : n) :
    0 ≤ x i := h.isPrimalOptimal.isPrimalFeasible.nonneg i
/-- Every coordinate of the slack component of an optimal primal–dual triple is nonnegative. -/
theorem IsPrimalDualOptimal.slack_nonneg (h : IsPrimalDualOptimal A b c x s y) (i : n) :
    0 ≤ s i := by rw [h.dualSlack_eq]; exact h.isDualOptimal.isDualFeasible.dualSlack_nonneg i

@[simp, grind =] lemma isUniqueStrictCompOpt_iff :
    IsUniqueStrictCompOpt A b c xStar sStar yStar ↔
      IsPrimalDualOptimal A b c xStar sStar yStar ∧
        (∀ x' s' y', IsPrimalDualOptimal A b c x' s' y' → x' = xStar ∧ s' = sStar ∧ y' = yStar) ∧
        (∀ i, 0 < xStar i + sStar i) := .rfl

/-- The primal–dual optimality component of `IsUniqueStrictCompOpt`. -/
theorem IsUniqueStrictCompOpt.isPrimalDualOptimal
    (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) :
    IsPrimalDualOptimal A b c xStar sStar yStar := h.1
/-- Uniqueness of the primal–dual optimal triple under `IsUniqueStrictCompOpt`. -/
theorem IsUniqueStrictCompOpt.unique (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    {x' s' : n → ℝ} {y' : m → ℝ} (h' : IsPrimalDualOptimal A b c x' s' y') :
    x' = xStar ∧ s' = sStar ∧ y' = yStar := h.2.1 x' s' y' h'
/-- Strict positivity of `xStar i + sStar i` under `IsUniqueStrictCompOpt`. -/
theorem IsUniqueStrictCompOpt.strict_comp (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (i : n) : 0 < xStar i + sStar i := h.2.2 i

/-- Under unique strict complementarity, the columns of `A` indexed by `optBasis xStar` are
linearly independent over `ℝ`. -/
theorem linearIndependent_cols_optBasis (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) :
    LinearIndependent ℝ (fun j : {i // i ∈ optBasis xStar} ↦ fun r : m ↦ A r j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro d hd
  by_cases hB : (optBasis xStar).Nonempty
  · let dFull : n → ℝ := fun i ↦ if hi : i ∈ optBasis xStar then d ⟨i, hi⟩ else 0
    have hd_mem : ∀ j : {i // i ∈ optBasis xStar}, dFull j.1 = d j := fun j ↦ dite_eq_left j.2
    have hd_notMem : ∀ i ∉ optBasis xStar, dFull i = 0 := fun _ hi ↦ dite_eq_right hi
    have hAd : A *ᵥ dFull = 0 := by
      ext r
      have hr := congrFun hd r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      calc ∑ i : n, A r i * dFull i
          = ∑ i ∈ optBasis xStar, A r i * dFull i := (Finset.sum_subset (Finset.subset_univ _)
              fun i _ hi ↦ by rw [hd_notMem i hi, mul_zero]).symm
        _ = ∑ j : {i // i ∈ optBasis xStar}, d j * A r j.1 := by
            rw [← Finset.sum_attach (optBasis xStar)]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hd_mem j, mul_comm]
        _ = 0 := hr
    let xMin : ℝ := (optBasis xStar).inf' hB xStar
    have hxMin_pos : 0 < xMin := (Finset.lt_inf'_iff hB).mpr fun _ hi ↦ mem_optBasis_iff.mp hi
    let M : ℝ := (∑ j : {i // i ∈ optBasis xStar}, |d j|) + 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    let ε : ℝ := xMin / M
    have hε_pos : 0 < ε := div_pos hxMin_pos hM_pos
    have hbound : ∀ i : n, ε * |dFull i| ≤ xStar i := fun i ↦ by
      by_cases hi : i ∈ optBasis xStar
      · have hle_M : |dFull i| ≤ M := by
          have hmem : |d ⟨i, hi⟩| ≤ ∑ j : {i // i ∈ optBasis xStar}, |d j| :=
            Finset.single_le_sum (f := fun j ↦ |d j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
          rw [hd_mem ⟨i, hi⟩]; linarith
        calc ε * |dFull i| ≤ ε * M := mul_le_mul_of_nonneg_left hle_M hε_pos.le
          _ = xMin := div_mul_cancel₀ xMin hM_pos.ne'
          _ ≤ xStar i := Finset.inf'_le xStar hi
      · rw [hd_notMem i hi, abs_zero, mul_zero]; exact h.isPrimalDualOptimal.primal_nonneg i
    have hfeas_pos : LinearProgramming.IsPrimalFeasible A b (xStar + ε • dFull) :=
      ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd, smul_zero, add_zero]
          exact h.isPrimalDualOptimal.isPrimalOptimal.isPrimalFeasible.mulVec_eq,
        fun i ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                   nlinarith [hbound i, neg_abs_le (dFull i)]⟩
    have hfeas_neg : LinearProgramming.IsPrimalFeasible A b (xStar - ε • dFull) :=
      ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAd, smul_zero, sub_zero]
          exact h.isPrimalDualOptimal.isPrimalOptimal.isPrimalFeasible.mulVec_eq,
        fun i ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                   nlinarith [hbound i, le_abs_self (dFull i)]⟩
    have hle1 := h.isPrimalDualOptimal.isPrimalOptimal.le_dotProduct hfeas_pos
    have hle2 := h.isPrimalDualOptimal.isPrimalOptimal.le_dotProduct hfeas_neg
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle1
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle2
    have hcd : ε * (c ⬝ᵥ dFull) = 0 := by linarith
    have hopt_pos : LinearProgramming.IsPrimalOptimal A b c (xStar + ε • dFull) :=
      ⟨hfeas_pos, fun x' hx' ↦ by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcd, add_zero]
        exact h.isPrimalDualOptimal.isPrimalOptimal.le_dotProduct hx'⟩
    have huniq := (h.unique ⟨hopt_pos, h.isPrimalDualOptimal.isDualOptimal,
      h.isPrimalDualOptimal.dualSlack_eq⟩).1
    intro j
    have hj := congrFun huniq j.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_mem j] at hj
    exact (mul_eq_zero.mp (show ε * d j = 0 by linarith)).resolve_left hε_pos.ne'
  · intro j; exact False.elim (hB ⟨j.1, j.2⟩)

private lemma row_vanish_zero_on_slack_zero (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    {w : m → ℝ} (hw : ∀ i, sStar i = 0 → (Aᵀ *ᵥ w) i = 0) : w = 0 := by
  classical
  let N : Finset n := Finset.univ.filter (fun i ↦ sStar i ≠ 0)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ i : n, ε * |(Aᵀ *ᵥ w) i| ≤ sStar i := by
    by_cases hN : N.Nonempty
    · let sMin : ℝ := N.inf' hN sStar
      have hsMin_pos : 0 < sMin := (Finset.lt_inf'_iff hN).mpr fun i hi ↦
        lt_of_le_of_ne (h.isPrimalDualOptimal.slack_nonneg i) (Finset.mem_filter.mp hi).2.symm
      let M : ℝ := (∑ i : n, |(Aᵀ *ᵥ w) i|) + 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      refine ⟨sMin / M, div_pos hsMin_pos hM_pos, fun i ↦ ?_⟩
      by_cases hi : sStar i = 0
      · rw [hw i hi, abs_zero, mul_zero, hi]
      · have hle_M : |(Aᵀ *ᵥ w) i| ≤ M := by
          have hmem : |(Aᵀ *ᵥ w) i| ≤ ∑ k : n, |(Aᵀ *ᵥ w) k| :=
            Finset.single_le_sum (f := fun k ↦ |(Aᵀ *ᵥ w) k|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          linarith
        calc (sMin / M) * |(Aᵀ *ᵥ w) i|
            ≤ (sMin / M) * M := mul_le_mul_of_nonneg_left hle_M (div_pos hsMin_pos hM_pos).le
          _ = sMin := div_mul_cancel₀ sMin hM_pos.ne'
          _ ≤ sStar i := Finset.inf'_le sStar (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    · refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
      have hi : sStar i = 0 := by
        by_contra hne; exact hN ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      rw [hw i hi, abs_zero, mul_zero, hi]
  obtain ⟨ε, hε_pos, hbound⟩ := hε_ex
  have hslack_pos : ∀ i, LinearProgramming.dualSlack A c (yStar + ε • w) i =
      sStar i - ε * (Aᵀ *ᵥ w) i := fun i ↦ by
    rw [LinearProgramming.dualSlack_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.isPrimalDualOptimal.dualSlack_eq,
      LinearProgramming.dualSlack_apply]; ring
  have hslack_neg : ∀ i, LinearProgramming.dualSlack A c (yStar - ε • w) i =
      sStar i + ε * (Aᵀ *ᵥ w) i := fun i ↦ by
    rw [LinearProgramming.dualSlack_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.isPrimalDualOptimal.dualSlack_eq,
      LinearProgramming.dualSlack_apply]; ring
  have hdual_pos : LinearProgramming.IsDualFeasible A c (yStar + ε • w) :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun i ↦ by
      rw [hslack_pos i]; nlinarith [hbound i, le_abs_self ((Aᵀ *ᵥ w) i)]
  have hdual_neg : LinearProgramming.IsDualFeasible A c (yStar - ε • w) :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun i ↦ by
      rw [hslack_neg i]; nlinarith [hbound i, neg_abs_le ((Aᵀ *ᵥ w) i)]
  have hle1 := h.isPrimalDualOptimal.isDualOptimal.dotProduct_le hdual_pos
  have hle2 := h.isPrimalDualOptimal.isDualOptimal.dotProduct_le hdual_neg
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle1
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle2
  have hbw : ε * (b ⬝ᵥ w) = 0 := by linarith
  have hopt_pos : LinearProgramming.IsDualOptimal A b c (yStar + ε • w) :=
    ⟨hdual_pos, fun y' hy' ↦ by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hbw, add_zero]
      exact h.isPrimalDualOptimal.isDualOptimal.dotProduct_le hy'⟩
  have huniq := (h.unique ⟨h.isPrimalDualOptimal.isPrimalOptimal, hopt_pos, rfl⟩).2.2
  ext r; have hr := congrFun huniq r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
  exact (mul_eq_zero.mp (show ε * w r = 0 by linarith)).resolve_left hε_pos.ne'

private lemma slackZero_eq_optBasis (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) :
    Finset.univ.filter (fun i ↦ sStar i = 0) = optBasis xStar ∧
      (optBasis xStar).card = Fintype.card m := by
  classical
  let Z : Finset n := Finset.univ.filter (fun i ↦ sStar i = 0)
  have hsub : Z ⊆ optBasis xStar := fun i hi ↦ by
    have hs0 : sStar i = 0 := (Finset.mem_filter.mp hi).2
    have hpos : 0 < xStar i + sStar i := h.strict_comp i
    rw [hs0, add_zero] at hpos; exact mem_optBasis_iff.mpr hpos
  have hcol_le : (optBasis xStar).card ≤ Fintype.card m := by
    have hle := (linearIndependent_cols_optBasis h).fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  have hrow_le : Fintype.card m ≤ Z.card := by
    let R : (m → ℝ) →ₗ[ℝ] ({i // i ∈ Z} → ℝ) :=
      { toFun := fun w j ↦ (Aᵀ *ᵥ w) j.1
        map_add' := fun _ _ ↦ by ext; simp [Matrix.mulVec_add]
        map_smul' := fun _ _ ↦ by ext; simp [Matrix.mulVec_smul] }
    have hR_inj : Function.Injective R := (injective_iff_map_eq_zero R).mpr fun w hw ↦
      row_vanish_zero_on_slack_zero h fun i hi ↦
        congrFun hw ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hle := LinearMap.finrank_le_finrank_of_injective hR_inj
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hle
  have hcard_eq : (optBasis xStar).card = Fintype.card m :=
    le_antisymm hcol_le (hrow_le.trans (Finset.card_le_card hsub))
  exact ⟨Finset.eq_of_subset_of_card_le hsub (hcard_eq.symm ▸ hrow_le), hcard_eq⟩

/-- Under unique strict complementarity, the optimal basis has cardinality `Fintype.card m`. -/
theorem card_optBasis_eq (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) :
    (optBasis xStar).card = Fintype.card m := (slackZero_eq_optBasis h).2
/-- Under unique strict complementarity, every index in `optBasis xStar` has zero dual slack. -/
theorem slack_eq_zero_of_mem_optBasis (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    {i : n} (hi : i ∈ optBasis xStar) : sStar i = 0 := by
  have hZ := (slackZero_eq_optBasis h).1; rw [← hZ, Finset.mem_filter] at hi; exact hi.2
/-- Under unique strict complementarity, every index outside `optBasis xStar` has zero primal
coordinate. -/
theorem primal_eq_zero_of_notMem_optBasis (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    {i : n} (hi : i ∉ optBasis xStar) : xStar i = 0 := by
  rw [mem_optBasis_iff, not_lt] at hi; exact le_antisymm hi (h.isPrimalDualOptimal.primal_nonneg i)
/-- Under unique strict complementarity, an index lies outside `optBasis xStar` if and only if its
dual slack is strictly positive. -/
theorem notMem_optBasis_iff (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) {i : n} :
    i ∉ optBasis xStar ↔ 0 < sStar i := by
  have hZ := (slackZero_eq_optBasis h).1
  refine ⟨fun hi ↦ ?_, fun hpos hi ↦ hpos.ne' (slack_eq_zero_of_mem_optBasis h hi)⟩
  rw [← hZ, Finset.mem_filter] at hi
  exact lt_of_le_of_ne (h.isPrimalDualOptimal.slack_nonneg i)
    (fun hs0 ↦ hi ⟨Finset.mem_univ i, hs0.symm⟩)
/-- Complementary slackness `xStar i * sStar i = 0` under unique strict complementarity. -/
theorem comp_slack_of_isUniqueStrictCompOpt (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (i : n) : xStar i * sStar i = 0 := by
  by_cases hi : i ∈ optBasis xStar
  · rw [slack_eq_zero_of_mem_optBasis h hi, mul_zero]
  · rw [primal_eq_zero_of_notMem_optBasis h hi, zero_mul]

/-- Under unique strict complementarity, the rows of `A` restricted to `optBasis xStar` are
linearly independent over `ℝ`. -/
theorem linearIndependent_rows_optBasis (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) :
    LinearIndependent ℝ (fun r : m ↦ fun j : {i // i ∈ optBasis xStar} ↦ A r j.1) := by
  rw [Fintype.linearIndependent_iff]; intro w hw r
  refine congrFun (row_vanish_zero_on_slack_zero h fun i hi ↦ ?_) r
  have hiB : i ∈ optBasis xStar := by
    have hpos : 0 < xStar i + sStar i := h.strict_comp i
    rw [hi, add_zero] at hpos; exact mem_optBasis_iff.mpr hpos
  have hval := congrFun hw ⟨i, hiB⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; simpa [mul_comm] using hval

/-- Under unique strict complementarity, for any bijection `e : m ≃ {i // i ∈ optBasis xStar}`,
the square optimal-basis submatrix `A.submatrix id (fun j ↦ (e j).1)` is invertible. -/
theorem isUnit_submatrix_optBasis [DecidableEq m]
    (h : IsUniqueStrictCompOpt A b c xStar sStar yStar) (e : m ≃ {i // i ∈ optBasis xStar}) :
    IsUnit (A.submatrix id (fun j ↦ (e j).1)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_cols_optBasis h)
  intro v₁ v₂ hv
  have hdiff : (A.submatrix id (fun j ↦ (e j).1)) *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  have hsum : ∑ j : {i // i ∈ optBasis xStar},
      (v₁ - v₂) (e.symm j) • (fun r : m ↦ A r j.1) = 0 := by
    ext r; have hr := congrFun hdiff r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hr
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← e.sum_comp (fun j ↦ (v₁ - v₂) (e.symm j) * A r j.1)]; simpa [mul_comm] using hr
  have hzero := hli (fun j ↦ (v₁ - v₂) (e.symm j)) hsum
  ext j; have hj := hzero (e j); rwa [Equiv.symm_apply_apply, Pi.sub_apply, sub_eq_zero] at hj

end OptimalBasis

/-! ### Top-`m` trial bases from decreasing indicator permutations -/

section TrialBasis

/-- A subset `B : Finset n` is a top-`m_card` trial basis for an indicator vector `a : n → ℝ` if
`B` has cardinality `m_card` and every entry of `a` on `B` is at least every entry outside `B`. -/
def IsTrialBasis {n : Type*} (m_card : ℕ) (a : n → ℝ) (B : Finset n) : Prop :=
  B.card = m_card ∧ ∀ i ∈ B, ∀ j ∉ B, a j ≤ a i

lemma isTrialBasis_def {n : Type*} (m_card : ℕ) (a : n → ℝ) (B : Finset n) :
    IsTrialBasis m_card a B = (B.card = m_card ∧ ∀ i ∈ B, ∀ j ∉ B, a j ≤ a i) := rfl

@[simp, grind =] lemma isTrialBasis_iff {n : Type*} {m_card : ℕ} {a : n → ℝ} {B : Finset n} :
    IsTrialBasis m_card a B ↔ B.card = m_card ∧ ∀ i ∈ B, ∀ j ∉ B, a j ≤ a i := .rfl

/-- Characterization of top-`m_card` trial bases as the first `m_card` indices of a permutation
ordering the indicator vector `a` in nonincreasing order. -/
theorem isTrialBasis_iff_exists_perm {n : Type*} [Fintype n] [DecidableEq n]
    {m_card : ℕ} (hm : m_card ≤ Fintype.card n) (a : n → ℝ) (B : Finset n) :
    IsTrialBasis m_card a B ↔
      ∃ π : Fin (Fintype.card n) ≃ n,
        Antitone (a ∘ π) ∧
        B = (Finset.univ.filter (fun t : Fin (Fintype.card n) ↦ t.1 < m_card)).image π := by
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter (fun t : Fin (Fintype.card n) ↦ t.1 < m_card)
  have hScard : S.card = m_card := by
    have hbij : S = Finset.univ.image (Fin.castLE hm) := by
      ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.2⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
  constructor
  · rintro ⟨hBcard, hsep⟩
    let eB₀ : Fin B.card ≃ {i // i ∈ B} := B.equivFin.symm
    let eB : Fin B.card ≃ {i // i ∈ B} := (Tuple.sortDesc (fun k ↦ a (eB₀ k).1)).trans eB₀
    have hB_anti : Antitone (fun k ↦ a (eB k).1) := fun _ _ hle ↦
      Tuple.antitone_sortDesc (fun k ↦ a (eB₀ k).1) hle
    let eC₀ : Fin Bᶜ.card ≃ {i // i ∈ Bᶜ} := Bᶜ.equivFin.symm
    let eC : Fin Bᶜ.card ≃ {i // i ∈ Bᶜ} := (Tuple.sortDesc (fun k ↦ a (eC₀ k).1)).trans eC₀
    have hC_anti : Antitone (fun k ↦ a (eC k).1) := fun _ _ hle ↦
      Tuple.antitone_sortDesc (fun k ↦ a (eC₀ k).1) hle
    have hsum_card : B.card + Bᶜ.card = Fintype.card n := Finset.card_add_card_compl B
    let π : Fin (Fintype.card n) ≃ n :=
      { toFun := fun t ↦ if h : t.1 < B.card then (eB ⟨t.1, h⟩).1
          else (eC ⟨t.1 - B.card, by omega⟩).1
        invFun := fun i ↦ if h : i ∈ B then ⟨(eB.symm ⟨i, h⟩).1, by omega⟩
          else ⟨B.card + (eC.symm ⟨i, Finset.mem_compl.mpr h⟩).1, by omega⟩
        left_inv := fun t ↦ by
          ext; dsimp only
          split_ifs with h1 h2 h3
          · simp
          · exact False.elim (h2 (eB ⟨t.1, h1⟩).2)
          · exact False.elim ((Finset.mem_compl.mp (eC ⟨t.1 - B.card, by omega⟩).2) h3)
          · simp only [Subtype.coe_eta, Equiv.symm_apply_apply]; omega
        right_inv := fun i ↦ by
          dsimp only
          by_cases h1 : i ∈ B
          · rw [dite_eq_left h1]
            have hlt : (eB.symm ⟨i, h1⟩).1 < B.card := (eB.symm ⟨i, h1⟩).2
            rw [dite_eq_left hlt]; simp
          · rw [dite_eq_right h1]
            have hnot : ¬ B.card + (eC.symm ⟨i, Finset.mem_compl.mpr h1⟩).1 < B.card := by omega
            rw [dite_eq_right hnot]
            have hfin : (⟨B.card + (eC.symm ⟨i, Finset.mem_compl.mpr h1⟩).1 - B.card,
                by omega⟩ : Fin Bᶜ.card) = eC.symm ⟨i, Finset.mem_compl.mpr h1⟩ :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rw [hfin]
            exact congrArg Subtype.val (eC.apply_symm_apply ⟨i, Finset.mem_compl.mpr h1⟩) }
    have hπ_lt : ∀ (t : Fin (Fintype.card n)) (ht : t.1 < B.card), π t = (eB ⟨t.1, ht⟩).1 :=
      fun _ ht ↦ dite_eq_left ht
    have hπ_ge : ∀ (t : Fin (Fintype.card n)) (ht : B.card ≤ t.1),
        π t = (eC ⟨t.1 - B.card, by omega⟩).1 := fun _ ht ↦ dite_eq_right (not_lt.mpr ht)
    refine ⟨π, fun t₁ t₂ ht ↦ ?_, ?_⟩
    · dsimp [Function.comp_def]
      by_cases h1 : t₁.1 < B.card <;> by_cases h2 : t₂.1 < B.card
      · rw [hπ_lt t₁ h1, hπ_lt t₂ h2]
        exact hB_anti (show (⟨t₁.1, h1⟩ : Fin B.card) ≤ ⟨t₂.1, h2⟩ from ht)
      · rw [hπ_lt t₁ h1, hπ_ge t₂ (not_lt.mp h2)]
        exact hsep _ (eB _).2 _ (Finset.mem_compl.mp (eC _).2)
      · exact False.elim (h1 (lt_of_le_of_lt ht h2))
      · rw [hπ_ge t₁ (not_lt.mp h1), hπ_ge t₂ (not_lt.mp h2)]
        exact hC_anti (Nat.sub_le_sub_right ht B.card)
    · ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hi ↦ ?_, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
      · let k : Fin B.card := eB.symm ⟨i, hi⟩
        refine ⟨⟨k.1, lt_of_lt_of_le k.2 (hBcard.le.trans hm)⟩, hBcard ▸ k.2, ?_⟩
        rw [hπ_lt _ k.2]; simp [k]
      · rw [← hEq, hπ_lt t (hBcard.symm ▸ ht)]; exact (eB _).2
  · rintro ⟨π, hAnti, rfl⟩
    refine ⟨by rw [Finset.card_image_of_injective _ π.injective, hScard], fun i hi j hj ↦ ?_⟩
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hi
    have ht₁' : t₁.1 < m_card := (Finset.mem_filter.mp ht₁).2
    let t₂ : Fin (Fintype.card n) := π.symm j
    have ht₂_not : t₂ ∉ S := fun ht₂ ↦
      hj (Finset.mem_image.mpr ⟨t₂, ht₂, π.apply_symm_apply j⟩)
    have ht₂' : m_card ≤ t₂.1 := not_lt.mp fun hlt ↦
      ht₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, hlt⟩)
    simpa [t₂] using hAnti (Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le ht₁' ht₂')))

/-- If `B₀` has cardinality `m_card` and strictly separates `a` from its complement, then `B₀` is
the unique top-`m_card` trial basis for `a`. -/
theorem isTrialBasis_eq_of_strict_sep {n : Type*} {m_card : ℕ} {a : n → ℝ} {B₀ B : Finset n}
    (hcard : B₀.card = m_card) (hsep : ∀ i ∈ B₀, ∀ j ∉ B₀, a j < a i)
    (hB : IsTrialBasis m_card a B) : B = B₀ := by
  have hsub : B ⊆ B₀ := by
    by_contra hnot
    obtain ⟨j, hjB, hj0⟩ := Finset.not_subset.mp hnot
    have hnot0 : ¬ B₀ ⊆ B := fun h0B ↦
      hj0 ((Finset.eq_of_subset_of_card_le h0B (by rw [hB.1, hcard])) ▸ hjB)
    obtain ⟨i, hi0, hiB⟩ := Finset.not_subset.mp hnot0
    exact (not_le_of_gt (hsep i hi0 j hj0)) (hB.2 j hjB i hiB)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hB.1, hcard])

end TrialBasis

/-! ### Candidate primal–dual point from a trial basis -/

section BasisCandidate

private lemma mulVec_eq_submatrix_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (B : Finset n) (e : m ≃ {i // i ∈ B}) {x : n → ℝ} (hx : ∀ i ∉ B, x i = 0) :
    A *ᵥ x = (A.submatrix id (fun j ↦ (e j).1)) *ᵥ (fun j ↦ x (e j).1) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  calc ∑ i : n, A r i * x i
      = ∑ i ∈ B, A r i * x i := by
        symm; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hx i hi, mul_zero]
    _ = ∑ j : {i // i ∈ B}, A r j.1 * x j.1 := (Finset.sum_attach B _).symm
    _ = ∑ j : m, A r (e j).1 * x (e j).1 := (e.sum_comp (fun j ↦ A r j.1 * x j.1)).symm

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- Candidate primal vector constructed from a trial basis `B` with indexing equivalence
`e : m ≃ {i // i ∈ B}`, setting basic coordinates to `A_B⁻¹ b` and nonbasic coordinates to `0`. -/
noncomputable def basisCandX (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) : n → ℝ :=
  fun i ↦ @dite ℝ (i ∈ B) (Classical.dec (i ∈ B))
    (fun h ↦ ((A.submatrix id (fun j ↦ (e j).1))⁻¹ *ᵥ b) (e.symm ⟨i, h⟩)) (fun _ ↦ 0)

lemma basisCandX_def [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) (i : n) :
    basisCandX A b B e i =
      if h : i ∈ B then ((A.submatrix id (fun j ↦ (e j).1))⁻¹ *ᵥ b) (e.symm ⟨i, h⟩) else 0 := by
  by_cases h : i ∈ B <;> simp [basisCandX, h]
@[simp, grind =] lemma basisCandX_apply_mem (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) {i : n} (h : i ∈ B) :
    basisCandX A b B e i = ((A.submatrix id (fun j ↦ (e j).1))⁻¹ *ᵥ b) (e.symm ⟨i, h⟩) := by
  simp [basisCandX, h]
@[simp, grind =] lemma basisCandX_apply_notMem (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) {i : n} (h : i ∉ B) : basisCandX A b B e i = 0 := by simp [basisCandX, h]

/-- Candidate dual multiplier vector `(A_Bᵀ)⁻¹ c_B` constructed from a trial basis `B` with
indexing equivalence `e : m ≃ {i // i ∈ B}`. -/
noncomputable def basisCandY (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) : m → ℝ :=
  ((A.submatrix id (fun j ↦ (e j).1))ᵀ)⁻¹ *ᵥ (fun j ↦ c (e j).1)

lemma basisCandY_def (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n) (e : m ≃ {i // i ∈ B}) :
    basisCandY A c B e = ((A.submatrix id (fun j ↦ (e j).1))ᵀ)⁻¹ *ᵥ (fun j ↦ c (e j).1) := rfl

/-- Candidate dual slack vector constructed from a trial basis `B` with indexing equivalence
`e : m ≃ {i // i ∈ B}`, setting basic coordinates to `0` and nonbasic coordinates to
`c i - (Aᵀ *ᵥ basisCandY A c B e) i`. -/
noncomputable def basisCandS (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) : n → ℝ :=
  fun i ↦ @ite ℝ (i ∈ B) (Classical.dec (i ∈ B)) 0 (c i - (Aᵀ *ᵥ basisCandY A c B e) i)

lemma basisCandS_def [DecidableEq n] (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) (i : n) :
    basisCandS A c B e i = if i ∈ B then 0 else c i - (Aᵀ *ᵥ basisCandY A c B e) i := by
  by_cases h : i ∈ B <;> simp [basisCandS, h]
@[simp, grind =] lemma basisCandS_apply_mem (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) {i : n} (h : i ∈ B) : basisCandS A c B e i = 0 := by simp [basisCandS, h]
@[simp, grind =] lemma basisCandS_apply_notMem (A : Matrix m n ℝ) (c : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) {i : n} (h : i ∉ B) :
    basisCandS A c B e i = c i - (Aᵀ *ᵥ basisCandY A c B e) i := by simp [basisCandS, h]

/-- Complementary slackness holds pointwise for any candidate pair `(basisCandX, basisCandS)`. -/
theorem basisCandX_mul_basisCandS (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) (i : n) : basisCandX A b B e i * basisCandS A c B e i = 0 := by
  by_cases hi : i ∈ B
  · rw [basisCandS_apply_mem A c B e hi, mul_zero]
  · rw [basisCandX_apply_notMem A b B e hi, zero_mul]

/-- Whenever the basis submatrix `A_B` is invertible, the candidate primal vector satisfies
`A *ᵥ basisCandX A b B e = b`. -/
theorem mulVec_basisCandX [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1))) :
    A *ᵥ basisCandX A b B e = b := by
  let AB := A.submatrix id (fun j ↦ (e j).1)
  rw [mulVec_eq_submatrix_mulVec A B e (fun i hi ↦ basisCandX_apply_notMem A b B e hi)]
  have hcoord : (fun j ↦ basisCandX A b B e (e j).1) = AB⁻¹ *ᵥ b := by
    ext j; rw [basisCandX_apply_mem A b B e (e j).2, Equiv.symm_apply_apply]
  change AB *ᵥ (fun j ↦ basisCandX A b B e (e j).1) = b
  rw [hcoord, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv AB ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Whenever the basis submatrix `A_B` is invertible, `basisCandS A c B e` agrees with
`LinearProgramming.dualSlack A c (basisCandY A c B e)` on all coordinates. -/
theorem basisCandS_eq_dualSlack {A : Matrix m n ℝ} {c : n → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1))) :
    basisCandS A c B e = LinearProgramming.dualSlack A c (basisCandY A c B e) := by
  let AB := A.submatrix id (fun j ↦ (e j).1)
  have hUT : IsUnit ABᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hU
  ext i; rw [LinearProgramming.dualSlack_apply]
  by_cases hi : i ∈ B
  · rw [basisCandS_apply_mem A c B e hi]
    let j : m := e.symm ⟨i, hi⟩
    have hj : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have hmul : (Aᵀ *ᵥ basisCandY A c B e) i = (ABᵀ *ᵥ basisCandY A c B e) j := by
      simp [Matrix.mulVec, dotProduct, AB, hj]
    rw [hmul, basisCandY_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv ABᵀ hUT,
      Matrix.one_mulVec, hj, sub_self]
  · rw [basisCandS_apply_notMem A c B e hi]

/-- Optimality test criterion: if the basis submatrix `A_B` is invertible and both `basisCandX` and
`basisCandS` are coordinatewise nonnegative, then the candidate triple is primal–dual optimal. -/
theorem isPrimalDualOptimal_basisCand_of_nonneg [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {B : Finset n} {e : m ≃ {i // i ∈ B}}
    (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1)))
    (hx : ∀ i, 0 ≤ basisCandX A b B e i) (hs : ∀ i, 0 ≤ basisCandS A c B e i) :
    IsPrimalDualOptimal A b c (basisCandX A b B e) (basisCandS A c B e) (basisCandY A c B e) := by
  have hS := basisCandS_eq_dualSlack (c := c) hU
  have hxFeas : LinearProgramming.IsPrimalFeasible A b (basisCandX A b B e) :=
    ⟨mulVec_basisCandX hU, hx⟩
  have hyFeas : LinearProgramming.IsDualFeasible A c (basisCandY A c B e) :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun i ↦ by rw [← hS]; exact hs i
  have hcs : ∀ i,
      LinearProgramming.dualSlack A c (basisCandY A c B e) i * basisCandX A b B e i = 0 :=
    fun i ↦ by rw [← hS, mul_comm]; exact basisCandX_mul_basisCandS A b c B e i
  exact ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hcs,
    LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hcs, hS⟩

/-- Invertibility of the basis submatrix depends only on the subset `B`, not on the choice of
bijection `e : m ≃ {i // i ∈ B}`. -/
theorem isUnit_submatrix_of_equiv {A : Matrix m n ℝ} {B : Finset n}
    {e₁ e₂ : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e₁ j).1))) :
    IsUnit (A.submatrix id (fun j ↦ (e₂ j).1)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit] at hU ⊢
  let σ : m ≃ m := e₁.trans e₂.symm
  have he : ∀ j : m, e₂ (σ j) = e₁ j := fun j ↦ e₂.apply_symm_apply (e₁ j)
  intro v₁ v₂ hv
  have hv' : (A.submatrix id (fun j ↦ (e₁ j).1)) *ᵥ (v₁ ∘ σ) =
      (A.submatrix id (fun j ↦ (e₁ j).1)) *ᵥ (v₂ ∘ σ) := by
    ext r; have hr := congrFun hv r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hr ⊢
    rw [← Equiv.sum_comp σ (fun j ↦ A r (e₂ j).1 * v₁ j),
      ← Equiv.sum_comp σ (fun j ↦ A r (e₂ j).1 * v₂ j)] at hr
    simpa [he] using hr
  have heq := hU hv'
  ext j; simpa using congrFun heq (σ.symm j)

/-- Whenever `A_B` is invertible, `basisCandX` is independent of the choice of ordering
`e : m ≃ {i // i ∈ B}`. -/
theorem basisCandX_congr_equiv {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    {e₁ e₂ : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e₁ j).1))) :
    basisCandX A b B e₁ = basisCandX A b B e₂ := by
  have hU₂ := isUnit_submatrix_of_equiv (e₂ := e₂) hU
  let AB₁ := A.submatrix id (fun j ↦ (e₁ j).1)
  let AB₂ := A.submatrix id (fun j ↦ (e₂ j).1)
  let v₂ : m → ℝ := AB₂⁻¹ *ᵥ b
  let σ : m ≃ m := e₁.trans e₂.symm
  have he : ∀ j : m, e₂ (σ j) = e₁ j := fun j ↦ e₂.apply_symm_apply (e₁ j)
  have hmul : AB₁ *ᵥ (AB₁⁻¹ *ᵥ b) = AB₁ *ᵥ (v₂ ∘ σ) := by
    calc AB₁ *ᵥ (AB₁⁻¹ *ᵥ b)
        = b := by
          rw [Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv AB₁ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]
      _ = AB₂ *ᵥ v₂ := by
          rw [show v₂ = AB₂⁻¹ *ᵥ b from rfl, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv AB₂ ((Matrix.isUnit_iff_isUnit_det _).mp hU₂),
            Matrix.one_mulVec]
      _ = AB₁ *ᵥ (v₂ ∘ σ) := by
          ext r
          change ∑ j : m, A r (e₂ j).1 * v₂ j = ∑ j : m, A r (e₁ j).1 * v₂ (σ j)
          rw [← Equiv.sum_comp σ (fun j ↦ A r (e₂ j).1 * v₂ j)]
          simp [he]
  have hcoord := Matrix.mulVec_injective_iff_isUnit.mpr hU hmul
  ext i
  by_cases hi : i ∈ B
  · rw [basisCandX_apply_mem A b B e₁ hi, basisCandX_apply_mem A b B e₂ hi]
    simpa [AB₁, AB₂, v₂, σ] using congrFun hcoord (e₁.symm ⟨i, hi⟩)
  · rw [basisCandX_apply_notMem A b B e₁ hi, basisCandX_apply_notMem A b B e₂ hi]

/-- Whenever `A_B` is invertible, `basisCandY` is independent of the choice of ordering
`e : m ≃ {i // i ∈ B}`. -/
theorem basisCandY_congr_equiv {A : Matrix m n ℝ} {c : n → ℝ} {B : Finset n}
    {e₁ e₂ : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e₁ j).1))) :
    basisCandY A c B e₁ = basisCandY A c B e₂ := by
  have hU₂ := isUnit_submatrix_of_equiv (e₂ := e₂) hU
  let AB₁ := A.submatrix id (fun j ↦ (e₁ j).1)
  have hUT₁ : IsUnit AB₁ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hS₁ := basisCandS_eq_dualSlack (c := c) hU
  have hS₂ := basisCandS_eq_dualSlack (c := c) hU₂
  have hmul : AB₁ᵀ *ᵥ basisCandY A c B e₁ = AB₁ᵀ *ᵥ basisCandY A c B e₂ := by
    ext j
    have h1 := congrFun hS₁ (e₁ j).1; have h2 := congrFun hS₂ (e₁ j).1
    rw [basisCandS_apply_mem A c B e₁ (e₁ j).2, LinearProgramming.dualSlack_apply] at h1
    rw [basisCandS_apply_mem A c B e₂ (e₁ j).2, LinearProgramming.dualSlack_apply] at h2
    have hAy1 : (Aᵀ *ᵥ basisCandY A c B e₁) (e₁ j).1 = c (e₁ j).1 := by linarith
    have hAy2 : (Aᵀ *ᵥ basisCandY A c B e₂) (e₁ j).1 = c (e₁ j).1 := by linarith
    simpa [Matrix.mulVec, dotProduct, AB₁] using hAy1.trans hAy2.symm
  exact Matrix.mulVec_injective_iff_isUnit.mpr hUT₁ hmul

/-- Whenever `A_B` is invertible, `basisCandS` is independent of the choice of ordering
`e : m ≃ {i // i ∈ B}`. -/
theorem basisCandS_congr_equiv {A : Matrix m n ℝ} {c : n → ℝ} {B : Finset n}
    {e₁ e₂ : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e₁ j).1))) :
    basisCandS A c B e₁ = basisCandS A c B e₂ := by
  have hU₂ := isUnit_submatrix_of_equiv (e₂ := e₂) hU
  rw [basisCandS_eq_dualSlack hU, basisCandS_eq_dualSlack hU₂, basisCandY_congr_equiv hU]

section OptBasisRecovery
variable [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c xStar sStar : n → ℝ} {yStar : m → ℝ}

/-- At the optimal basis `optBasis xStar` under unique strict complementarity, `basisCandX` recovers
`xStar` exactly. -/
theorem basisCandX_optBasis_eq (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (e : m ≃ {i // i ∈ optBasis xStar}) : basisCandX A b (optBasis xStar) e = xStar := by
  have hU := isUnit_submatrix_optBasis h e
  let AB := A.submatrix id (fun j ↦ (e j).1)
  have hmul : AB *ᵥ (fun j ↦ basisCandX A b (optBasis xStar) e (e j).1) =
      AB *ᵥ (fun j ↦ xStar (e j).1) := by
    rw [← mulVec_eq_submatrix_mulVec A (optBasis xStar) e
        (fun i hi ↦ basisCandX_apply_notMem A b (optBasis xStar) e hi),
      ← mulVec_eq_submatrix_mulVec A (optBasis xStar) e
        (fun i hi ↦ primal_eq_zero_of_notMem_optBasis h hi),
      mulVec_basisCandX hU, h.isPrimalDualOptimal.isPrimalOptimal.isPrimalFeasible.mulVec_eq]
  have hcoord := Matrix.mulVec_injective_iff_isUnit.mpr hU hmul
  ext i
  by_cases hi : i ∈ optBasis xStar
  · simpa using congrFun hcoord (e.symm ⟨i, hi⟩)
  · rw [basisCandX_apply_notMem A b (optBasis xStar) e hi,
      primal_eq_zero_of_notMem_optBasis h hi]

/-- At the optimal basis `optBasis xStar` under unique strict complementarity, `basisCandY` recovers
`yStar` exactly. -/
theorem basisCandY_optBasis_eq (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (e : m ≃ {i // i ∈ optBasis xStar}) : basisCandY A c (optBasis xStar) e = yStar := by
  have hU := isUnit_submatrix_optBasis h e
  let AB := A.submatrix id (fun j ↦ (e j).1)
  have hUT : IsUnit ABᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hAy : ABᵀ *ᵥ yStar = (fun j ↦ c (e j).1) := by
    ext j
    have hs0 := slack_eq_zero_of_mem_optBasis h (e j).2
    rw [h.isPrimalDualOptimal.dualSlack_eq, LinearProgramming.dualSlack_apply] at hs0
    have hEq : (Aᵀ *ᵥ yStar) (e j).1 = c (e j).1 := by linarith
    simpa [Matrix.mulVec, dotProduct, AB] using hEq
  rw [basisCandY_def, ← hAy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ABᵀ hUT,
    Matrix.one_mulVec]

/-- At the optimal basis `optBasis xStar` under unique strict complementarity, `basisCandS` recovers
`sStar` exactly. -/
theorem basisCandS_optBasis_eq (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (e : m ≃ {i // i ∈ optBasis xStar}) : basisCandS A c (optBasis xStar) e = sStar := by
  rw [basisCandS_eq_dualSlack (isUnit_submatrix_optBasis h e), basisCandY_optBasis_eq h e,
    ← h.isPrimalDualOptimal.dualSlack_eq]

/-- At the optimal basis `optBasis xStar`, every coordinate of `basisCandX` is nonnegative. -/
theorem basisCandX_optBasis_nonneg (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (e : m ≃ {i // i ∈ optBasis xStar}) (i : n) : 0 ≤ basisCandX A b (optBasis xStar) e i := by
  rw [basisCandX_optBasis_eq h e]; exact h.isPrimalDualOptimal.primal_nonneg i

/-- At the optimal basis `optBasis xStar`, every coordinate of `basisCandS` is nonnegative. -/
theorem basisCandS_optBasis_nonneg (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (e : m ≃ {i // i ∈ optBasis xStar}) (i : n) : 0 ≤ basisCandS A c (optBasis xStar) e i := by
  rw [basisCandS_optBasis_eq h e]; exact h.isPrimalDualOptimal.slack_nonneg i

/-- At the optimal basis `optBasis xStar`, the candidate primal–dual triple is primal–dual optimal.
-/
theorem isPrimalDualOptimal_basisCand_optBasis (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (e : m ≃ {i // i ∈ optBasis xStar}) :
    IsPrimalDualOptimal A b c (basisCandX A b (optBasis xStar) e)
      (basisCandS A c (optBasis xStar) e) (basisCandY A c (optBasis xStar) e) :=
  isPrimalDualOptimal_basisCand_of_nonneg (isUnit_submatrix_optBasis h e)
    (basisCandX_optBasis_nonneg h e) (basisCandS_optBasis_nonneg h e)

end OptBasisRecovery

end BasisCandidate

/-! ### Symmetric Cholesky-based candidate recovery -/

section CholeskyRecovery
variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- The scaled symmetric normal matrix `A_B * diag(x_B / s_B) * A_Bᵀ` associated with a basis `B`
and positive primal–dual vectors `(x, s)`. -/
noncomputable def basisSigma (A : Matrix m n ℝ) (x s : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) : Matrix m m ℝ :=
  A.submatrix id (fun j ↦ (e j).1) *
    Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1) *
    (A.submatrix id (fun j ↦ (e j).1))ᵀ

lemma basisSigma_def (A : Matrix m n ℝ) (x s : n → ℝ) (B : Finset n) (e : m ≃ {i // i ∈ B}) :
    basisSigma A x s B e =
      A.submatrix id (fun j ↦ (e j).1) *
        Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1) *
        (A.submatrix id (fun j ↦ (e j).1))ᵀ := rfl

/-- The scaled basis normal matrix `basisSigma A x s B e` is symmetric. -/
theorem isSymm_basisSigma (A : Matrix m n ℝ) (x s : n → ℝ) (B : Finset n)
    (e : m ≃ {i // i ∈ B}) : (basisSigma A x s B e).IsSymm := by
  rw [Matrix.IsSymm, basisSigma_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Whenever `A_B` is invertible and `x, s` are strictly positive on `B`, the scaled basis normal
matrix `basisSigma A x s B e` is positive definite. -/
theorem posDef_basisSigma {A : Matrix m n ℝ} {x s : n → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1)))
    (hpos : ∀ i ∈ B, 0 < x i ∧ 0 < s i) : (basisSigma A x s B e).PosDef := by
  have hD : (Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    exact fun j ↦ div_pos (hpos _ (e j).2).1 (hpos _ (e j).2).2
  simpa [basisSigma_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU)

/-- Whenever `A_B` is invertible and `x, s` are strictly positive on `B`, `basisSigma A x s B e`
is invertible. -/
theorem isUnit_basisSigma {A : Matrix m n ℝ} {x s : n → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1)))
    (hpos : ∀ i ∈ B, 0 < x i ∧ 0 < s i) : IsUnit (basisSigma A x s B e) :=
  (posDef_basisSigma hU hpos).isUnit

private lemma diag_ratio_mul_inv {x s : n → ℝ} {B : Finset n} {e : m ≃ {i // i ∈ B}}
    (hpos : ∀ i ∈ B, 0 < x i ∧ 0 < s i) :
    Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1) *
      Matrix.diagonal (fun j ↦ s (e j).1 / x (e j).1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with j
  have hx := (hpos _ (e j).2).1.ne'; have hs := (hpos _ (e j).2).2.ne'
  field_simp

/-- Closed-form inverse `Σ_B⁻¹ = A_B⁻ᵀ * diag(s_B / x_B) * A_B⁻¹` of the scaled basis normal
matrix. -/
theorem basisSigma_inv_eq {A : Matrix m n ℝ} {x s : n → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1)))
    (hpos : ∀ i ∈ B, 0 < x i ∧ 0 < s i) :
    (basisSigma A x s B e)⁻¹ =
      ((A.submatrix id (fun j ↦ (e j).1))ᵀ)⁻¹ *
        Matrix.diagonal (fun j ↦ s (e j).1 / x (e j).1) *
        (A.submatrix id (fun j ↦ (e j).1))⁻¹ := by
  let AB := A.submatrix id (fun j ↦ (e j).1)
  let D := Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1)
  let Dinv := Matrix.diagonal (fun j ↦ s (e j).1 / x (e j).1)
  have hAB : IsUnit AB.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hABT : IsUnit ABᵀ.det := by rwa [Matrix.det_transpose]
  refine Matrix.inv_eq_right_inv ?_
  calc basisSigma A x s B e * (ABᵀ⁻¹ * Dinv * AB⁻¹)
      = AB * D * (ABᵀ * ABᵀ⁻¹) * Dinv * AB⁻¹ := by
          simp only [basisSigma_def, AB, D, Matrix.mul_assoc]
    _ = AB * (D * Dinv) * AB⁻¹ := by
          rw [Matrix.mul_nonsing_inv ABᵀ hABT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [diag_ratio_mul_inv hpos, Matrix.mul_one, Matrix.mul_nonsing_inv AB hAB]

/-- Cholesky-based recovery of the basic primal coordinates:
`X_B S_B⁻¹ A_Bᵀ Σ_B⁻¹ b = A_B⁻¹ b`. -/
theorem cholesky_candX_eq {A : Matrix m n ℝ} {b : m → ℝ} {x s : n → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1)))
    (hpos : ∀ i ∈ B, 0 < x i ∧ 0 < s i) :
    Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1) *ᵥ
      ((A.submatrix id (fun j ↦ (e j).1))ᵀ *ᵥ ((basisSigma A x s B e)⁻¹ *ᵥ b)) =
      (A.submatrix id (fun j ↦ (e j).1))⁻¹ *ᵥ b := by
  let AB := A.submatrix id (fun j ↦ (e j).1)
  let D := Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1)
  let Dinv := Matrix.diagonal (fun j ↦ s (e j).1 / x (e j).1)
  have hABT : IsUnit ABᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [basisSigma_inv_eq hU hpos]
  change D *ᵥ (ABᵀ *ᵥ ((ABᵀ⁻¹ * Dinv * AB⁻¹) *ᵥ b)) = AB⁻¹ *ᵥ b
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show D * ABᵀ * (ABᵀ⁻¹ * Dinv * AB⁻¹) = AB⁻¹ by
    calc D * ABᵀ * (ABᵀ⁻¹ * Dinv * AB⁻¹)
        = D * (ABᵀ * ABᵀ⁻¹) * Dinv * AB⁻¹ := by simp only [Matrix.mul_assoc]
      _ = AB⁻¹ := by
          rw [Matrix.mul_nonsing_inv ABᵀ hABT, Matrix.mul_one, diag_ratio_mul_inv hpos,
            Matrix.one_mul]]

/-- Cholesky-based recovery of the candidate dual multiplier:
`Σ_B⁻¹ A_B X_B S_B⁻¹ c_B = A_B⁻ᵀ c_B`. -/
theorem cholesky_candY_eq {A : Matrix m n ℝ} {c x s : n → ℝ} {B : Finset n}
    {e : m ≃ {i // i ∈ B}} (hU : IsUnit (A.submatrix id (fun j ↦ (e j).1)))
    (hpos : ∀ i ∈ B, 0 < x i ∧ 0 < s i) :
    (basisSigma A x s B e)⁻¹ *ᵥ
      ((A.submatrix id (fun j ↦ (e j).1)) *ᵥ
        (Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1) *ᵥ (fun j ↦ c (e j).1))) =
      ((A.submatrix id (fun j ↦ (e j).1))ᵀ)⁻¹ *ᵥ (fun j ↦ c (e j).1) := by
  let AB := A.submatrix id (fun j ↦ (e j).1)
  let D := Matrix.diagonal (fun j ↦ x (e j).1 / s (e j).1)
  let Dinv := Matrix.diagonal (fun j ↦ s (e j).1 / x (e j).1)
  have hAB : IsUnit AB.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hDinvD : Dinv * D = 1 := diag_ratio_mul_inv (fun i hi ↦ (hpos i hi).symm)
  rw [basisSigma_inv_eq hU hpos]
  change (ABᵀ⁻¹ * Dinv * AB⁻¹) *ᵥ (AB *ᵥ (D *ᵥ (fun j ↦ c (e j).1))) =
    ABᵀ⁻¹ *ᵥ (fun j ↦ c (e j).1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show ABᵀ⁻¹ * Dinv * AB⁻¹ * AB * D = ABᵀ⁻¹ by
    calc ABᵀ⁻¹ * Dinv * AB⁻¹ * AB * D
        = ABᵀ⁻¹ * Dinv * (AB⁻¹ * AB) * D := by simp only [Matrix.mul_assoc]
      _ = ABᵀ⁻¹ := by
          rw [Matrix.nonsing_inv_mul AB hAB, Matrix.mul_one, Matrix.mul_assoc, hDinvD,
            Matrix.mul_one]]

end CholeskyRecovery

/-! ### Finite-sum harmonic and inverse-square inequalities -/

section SumInequalities

/-- Harmonic-mean inequality for positive finite sums:
`(|B| : ℝ) ^ 2 ≤ (∑ i ∈ B, u i) * (∑ i ∈ B, (u i)⁻¹)`. -/
theorem card_sq_le_sum_mul_sum_inv {ι : Type*} (B : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ B, 0 < u i) : (B.card : ℝ) ^ 2 ≤ (∑ i ∈ B, u i) * (∑ i ∈ B, (u i)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun i ↦ √(u i)) (fun i ↦ (√(u i))⁻¹)
  have hlhs : ∑ i ∈ B, √(u i) * (√(u i))⁻¹ = (B.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hu i hi)).ne']; simp
  have hsq1 : ∑ i ∈ B, √(u i) ^ 2 = ∑ i ∈ B, u i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hu i hi).le
  have hsq2 : ∑ i ∈ B, ((√(u i))⁻¹) ^ 2 = ∑ i ∈ B, (u i)⁻¹ :=
    Finset.sum_congr rfl fun i hi ↦ by rw [inv_pow, Real.sq_sqrt (hu i hi).le]
  rwa [hlhs, hsq1, hsq2] at hcs

/-- Inverse-square power inequality for positive finite sums:
`(|B| : ℝ) ^ 3 ≤ (∑ i ∈ B, u i) ^ 2 * (∑ i ∈ B, (u i ^ 2)⁻¹)`. -/
theorem card_cube_le_sum_sq_mul_sum_inv_sq {ι : Type*} (B : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ B, 0 < u i) : (B.card : ℝ) ^ 3 ≤ (∑ i ∈ B, u i) ^ 2 * (∑ i ∈ B, (u i ^ 2)⁻¹) := by
  by_cases hB : B.card = 0
  · simp [Finset.card_eq_zero.mp hB]
  · have hcard_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    have h1 := card_sq_le_sum_mul_sum_inv B u hu
    have h2 : (∑ i ∈ B, (u i)⁻¹) ^ 2 ≤ (B.card : ℝ) * (∑ i ∈ B, (u i ^ 2)⁻¹) := by
      simpa [inv_pow] using
        Finset.sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) (fun i ↦ (u i)⁻¹)
    refine le_of_mul_le_mul_left ?_ hcard_pos
    calc (B.card : ℝ) * (B.card : ℝ) ^ 3
        = ((B.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i ∈ B, u i) * (∑ i ∈ B, (u i)⁻¹)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = (∑ i ∈ B, u i) ^ 2 * (∑ i ∈ B, (u i)⁻¹) ^ 2 := by ring
      _ ≤ (∑ i ∈ B, u i) ^ 2 * ((B.card : ℝ) * (∑ i ∈ B, (u i ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (B.card : ℝ) * ((∑ i ∈ B, u i) ^ 2 * (∑ i ∈ B, (u i ^ 2)⁻¹)) := by ring

end SumInequalities

/-! ### Concrete `Fin 1 × Fin 2` non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 1 × Fin 2`: the LP `min x₀ + 3 x₁` subject to
`x₀ + 2 x₁ = 1`, `x ≥ 0` has unique strictly complementary optimal solution
`(xStar, sStar, yStar) = ((1, 0), (0, 1), (1))` and exact candidate recovery at `optBasis xStar`.
-/
theorem exists_isUniqueStrictCompOpt_fin1_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c xStar sStar : Fin 2 → ℝ)
      (yStar : Fin 1 → ℝ) (e : Fin 1 ≃ {i : Fin 2 // i ∈ optBasis xStar}),
      IsUniqueStrictCompOpt A b c xStar sStar yStar ∧
        basisCandX A b (optBasis xStar) e = xStar ∧
        basisCandY A c (optBasis xStar) e = yStar ∧
        basisCandS A c (optBasis xStar) e = sStar := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 2
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 : ℝ) else 3
  let xStar : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 : ℝ) else 0
  let sStar : Fin 2 → ℝ := fun j ↦ if j = 0 then (0 : ℝ) else 1
  let yStar : Fin 1 → ℝ := fun _ ↦ 1
  have hxFeas : LinearProgramming.IsPrimalFeasible A b xStar :=
    ⟨by ext i; fin_cases i; simp [A, b, xStar, Matrix.mulVec, dotProduct],
      fun j ↦ by fin_cases j <;> simp [xStar]⟩
  have hsEq : sStar = LinearProgramming.dualSlack A c yStar := by
    ext j; fin_cases j
    · simp [A, c, sStar, yStar, LinearProgramming.dualSlack_apply, Matrix.mulVec, dotProduct]
    · simp [A, c, sStar, yStar, LinearProgramming.dualSlack_apply, Matrix.mulVec, dotProduct]
      norm_num
  have hyFeas : LinearProgramming.IsDualFeasible A c yStar :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ by
      rw [← hsEq]; fin_cases j <;> simp [sStar]
  have hcs : ∀ j, LinearProgramming.dualSlack A c yStar j * xStar j = 0 := fun j ↦ by
    rw [← hsEq]; fin_cases j <;> simp [xStar, sStar]
  have hpd : IsPrimalDualOptimal A b c xStar sStar yStar :=
    ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hcs,
      LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hcs, hsEq⟩
  have huniq : IsUniqueStrictCompOpt A b c xStar sStar yStar := by
    refine ⟨hpd, fun x' s' y' h' ↦ ?_, fun j ↦ by fin_cases j <;> simp [xStar, sStar]⟩
    have hx'eq := congrFun h'.isPrimalOptimal.isPrimalFeasible.mulVec_eq 0
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue] at hx'eq; norm_num at hx'eq
    have hx'0 : 0 ≤ x' 0 := h'.primal_nonneg 0; have hx'1 : 0 ≤ x' 1 := h'.primal_nonneg 1
    have hobj := h'.isPrimalOptimal.le_dotProduct hxFeas
    simp only [c, xStar, dotProduct, Fin.sum_univ_two, Fin.isValue] at hobj; norm_num at hobj
    have hx'_eq : x' = xStar := by
      ext j; fin_cases j <;> simp [xStar] <;> linarith
    have hy'0_le := h'.isDualOptimal.isDualFeasible.le 0
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, Fin.isValue] at hy'0_le; norm_num at hy'0_le
    have hy'0_ge := h'.isDualOptimal.dotProduct_le hyFeas
    simp only [b, yStar, dotProduct, Fin.sum_univ_one, Fin.isValue] at hy'0_ge; norm_num at hy'0_ge
    have hy'_eq : y' = yStar := by ext i; fin_cases i; exact le_antisymm hy'0_le hy'0_ge
    exact ⟨hx'_eq, by rw [h'.dualSlack_eq, hy'_eq, ← hsEq], hy'_eq⟩
  have hB : optBasis xStar = {0} := by ext j; fin_cases j <;> simp [mem_optBasis_iff, xStar]
  let e : Fin 1 ≃ {i : Fin 2 // i ∈ optBasis xStar} :=
    { toFun := fun _ ↦ ⟨0, by rw [hB]; simp⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun j ↦ Subtype.ext
        (Finset.mem_singleton.mp (show j.1 ∈ ({0} : Finset (Fin 2)) by rw [← hB]; exact j.2)).symm }
  exact ⟨A, b, c, xStar, sStar, yStar, e, huniq,
    basisCandX_optBasis_eq huniq e, basisCandY_optBasis_eq huniq e,
    basisCandS_optBasis_eq huniq e⟩

end Witness

end Papers.arxiv_2412_14934
