module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Comments on finite
   termination of the generalized Newton method for absolute value equations",
   arXiv:2401.12407 (v1), https://arxiv.org/abs/2401.12407v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12407.Preliminaries

import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Papers.arxiv_2401_12407.Convergence

/-!
# Absolute Value Equations Associated with M-Matrices

This module formalizes Sections 4 and 5 of Chun-Hua Guo, *Comments on finite termination of the
generalized Newton method for absolute value equations* (`arXiv:2401.12407v1`) in Lean with
standard axioms:

1. **Structural M-matrix hypotheses and characterization**: the nonsingular M-matrix condition
   `AssumptionA1` (`(A - 1).IsNonsingularMMatrix`) and the positive-left-nullvector / diagonal
   perturbation condition `AssumptionA2`, together with the equivalence between `AssumptionA2 A`
   and `(A - 1).IsBlockIrreducible ∧ (A - 1).IsSingularMMatrix` on nonempty finite index types.
2. **Monotonicity and sharp finite-termination bounds for generalized Newton iteration**:
   iterate monotonicity `gnmSeq A b x₀ k ≤ gnmSeq A b x₀ (k + 1)` and generalized-Jacobian
   monotonicity for `k ≥ 1`; global finite termination in at most `n + 2` iterations when
   `A - 1` is a nonsingular M-matrix; finite termination in at most `n + 1` iterations when
   `A - 1` is a block-irreducible singular M-matrix, `v ⬝ᵥ b < 0`, and `diagSign x₀ ≠ 1`; failure
   of first-step sign monotonicity `diagSign x₀ ≤ diagSign (gnmSeq A b x₀ 1)` even when `A - 1` is
   a nonsingular M-matrix; and the concrete `2 × 2` system requiring `4 = n + 2` iterations.
3. **Complete solvability trichotomy and boundary-solution selection**: unique solvability under
   `(A - 1).IsNonsingularMMatrix`; failure of interval regularity `[A - 1, A + 1]` under
   `(A - 1).IsSingularMMatrix` and impossibility of unique solvability across all `b` whenever
   `[A - 1, A + 1]` is not regular; and for block-irreducible singular M-matrices `A - 1` with left
   Perron nullvector `v > 0`: unique solvability when `v ⬝ᵥ b < 0`, nonexistence of solutions when
   `v ⬝ᵥ b > 0`, infinitely many nonnegative solutions when `v ⬝ᵥ b = 0`, uniqueness of the
   solution possessing at least one zero coordinate, convergence of generalized Newton iteration
   from any `x₀` with `diagSign x₀ ≠ 1` to that unique boundary solution in at most `n + 1`
   iterations, and the nullvector-free characterization when multiple solutions exist.
4. **Intended-domain non-vacuity witnesses**: explicit non-symmetric `3 × 3` real matrices jointly
   realizing the nonsingular and block-irreducible singular M-matrix hypotheses together with all
   three sign regimes of `v ⬝ᵥ b`.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2401_12407`:

* `AssumptionA1`, `assumptionA1_def`, `assumptionA1_iff`, `AssumptionA2`, `assumptionA2_def`,
  `assumptionA2_iff`.
* `assumptionA2_iff_sub_one_isBlockIrreducible_and_isSingularMMatrix`.
* `gnmSeq_le_succ_of_isNonsingularMMatrix`, `diagSign_gnmSeq_le_succ_of_isNonsingularMMatrix`.
* `gnmSeq_terminates_of_sub_one_isNonsingularMMatrix`,
  `gnmSeq_terminates_of_sub_one_isSingularMMatrix_of_dotProduct_neg`.
* `exists_sub_one_isNonsingularMMatrix_not_diagSign_le_gnmSeq_one`,
  `remark2Matrix`, `remark2Vec`, `remark2Init`, `remark2_gnm_exact_four_iterations`.
* `existsUnique_isAVESolution_of_sub_one_isNonsingularMMatrix`,
  `not_isRegularInterval_of_sub_one_isSingularMMatrix`,
  `not_forall_existsUnique_isAVESolution_of_not_isRegularInterval`,
  `not_forall_existsUnique_isAVESolution_of_sub_one_isSingularMMatrix`,
  `existsUnique_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_neg`,
  `not_exists_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_pos`.
* `infinite_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_eq_zero`,
  `nonneg_and_unique_zero_comp_and_gnmSeq_terminates_of_dotProduct_eq_zero`,
  `infinite_and_unique_zero_comp_of_multiple_isAVESolution`.
* `exists_fin3_nonsingularMMatrix_ave_witness`, `exists_fin3_singularMMatrix_ave_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12407v1`), Sections 4–5:
* Assumptions `(A1)` and `(A2)` (lines 335–338): `AssumptionA1`, `assumptionA1_def`,
  `assumptionA1_iff`, `AssumptionA2`, `assumptionA2_def`, `assumptionA2_iff`.
* Proposition 12 (`\label{prop1}`, lines 343–379):
  `assumptionA2_iff_sub_one_isBlockIrreducible_and_isSingularMMatrix`.
* Monotonicity of generalized Newton iterates and sign matrices (lines 391–393, 473):
  `gnmSeq_le_succ_of_isNonsingularMMatrix`, `diagSign_gnmSeq_le_succ_of_isNonsingularMMatrix`.
* Theorem 13 (`\label{thmn}`, lines 384–398):
  `gnmSeq_terminates_of_sub_one_isNonsingularMMatrix`,
  `gnmSeq_terminates_of_sub_one_isSingularMMatrix_of_dotProduct_neg`.
* Remark 2 non-monotonicity at step `0` and four-step example (lines 400–436):
  `exists_sub_one_isNonsingularMMatrix_not_diagSign_le_gnmSeq_one`,
  `remark2Matrix`, `remark2Vec`, `remark2Init`, `remark2_gnm_exact_four_iterations`.
* Solvability and interval non-regularity discussion (Section 2 line 104; Section 4 lines 438–441):
  `existsUnique_isAVESolution_of_sub_one_isNonsingularMMatrix`,
  `not_isRegularInterval_of_sub_one_isSingularMMatrix`,
  `not_forall_existsUnique_isAVESolution_of_not_isRegularInterval`,
  `not_forall_existsUnique_isAVESolution_of_sub_one_isSingularMMatrix`,
  `existsUnique_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_neg`,
  `not_exists_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_pos`.
* Proposition 14 (lines 444–455):
  `infinite_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_eq_zero`.
* Theorem 15 (lines 459–483):
  `nonneg_and_unique_zero_comp_and_gnmSeq_terminates_of_dotProduct_eq_zero`.
* Abstract and Section 5 conclusion (`\label{sec5}`, lines 40–42, 491–492):
  `infinite_and_unique_zero_comp_of_multiple_isAVESolution`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_12407

/-! ### 1. Assumptions `(A1)` and `(A2)` and characterization of singular M-matrix AVEs -/

section AssumptionsAndProp12

/-- Structural assumption on `A` requiring `A - 1` to be a nonsingular M-matrix. -/
def AssumptionA1 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  (A - 1).IsNonsingularMMatrix

/-- Definitional expansion of `AssumptionA1`. -/
theorem assumptionA1_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    AssumptionA1 A ↔ (A - 1).IsNonsingularMMatrix :=
  Iff.rfl

/-- Characterization of `AssumptionA1`. -/
@[simp, grind =]
theorem assumptionA1_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    AssumptionA1 A ↔ (A - 1).IsNonsingularMMatrix :=
  Iff.rfl

/-- Structural assumption on `A` requiring a strictly positive nullvector `v > 0` of `Aᵀ - 1`
together with nonsingular M-matrix perturbations `A - 1 + \mathrm{diag}(d)` for all nonnegative
nonzero diagonal vectors `d`. -/
def AssumptionA2 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (Aᵀ - 1) *ᵥ v = 0) ∧
    ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (A - 1 + Matrix.diagonal d).IsNonsingularMMatrix

/-- Definitional expansion of `AssumptionA2`. -/
theorem assumptionA2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    AssumptionA2 A ↔
      (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (Aᵀ - 1) *ᵥ v = 0) ∧
        ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (A - 1 + Matrix.diagonal d).IsNonsingularMMatrix :=
  Iff.rfl

/-- Characterization of `AssumptionA2`. -/
@[simp, grind =]
theorem assumptionA2_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    AssumptionA2 A ↔
      (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (Aᵀ - 1) *ᵥ v = 0) ∧
        ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (A - 1 + Matrix.diagonal d).IsNonsingularMMatrix :=
  Iff.rfl

/-- On a nonempty finite index type, `AssumptionA2 A` holds if and only if `A - 1` is a
block-irreducible singular M-matrix. -/
theorem assumptionA2_iff_sub_one_isBlockIrreducible_and_isSingularMMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} :
    AssumptionA2 A ↔ (A - 1).IsBlockIrreducible ∧ (A - 1).IsSingularMMatrix := by
  rw [assumptionA2_iff]
  have hT : Aᵀ - (1 : Matrix ι ι ℝ) = (A - 1)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  constructor
  · rintro ⟨⟨v, hv_pos, hv_ker⟩, hdiag⟩
    set M : Matrix ι ι ℝ := A - 1
    have hMZ : M.IsZMatrix := by
      refine Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_
      let d : ι → ℝ := Pi.single i 1
      have hd0 : 0 ≤ d := fun k ↦ by
        by_cases hki : k = i <;> simp [d, hki]
      have hdne : d ≠ 0 := Function.ne_iff.mpr ⟨i, by simp [d]⟩
      have hnsZ : (M + Matrix.diagonal d).IsZMatrix := (hdiag d hd0 hdne).isZMatrix
      have hoff : (M + Matrix.diagonal d) i j ≤ 0 := hnsZ.offDiag_nonpos hij
      rwa [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero] at hoff
    have hAlmost : M.IsAlmostNonsingularMMatrix :=
      (hMZ.isAlmostNonsingularMMatrix_iff_forall_add_diagonal_isNonsingularMMatrix).mpr hdiag
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hv_pos i₀).ne'⟩
    have hMTv : Mᵀ *ᵥ v = 0 := by rwa [← hT]
    have hdetT : Mᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMTv⟩
    have hdet : M.det = 0 := by rwa [Matrix.det_transpose] at hdetT
    have hirr : M.IsBlockIrreducible :=
      ((hMZ.isAlmostNonsingularMMatrix_and_det_eq_zero_iff).mp ⟨hAlmost, hdet⟩).1
    exact ⟨hirr, Matrix.isSingularMMatrix_iff.mpr ⟨hAlmost.isMMatrix, hdet⟩⟩
  · rintro ⟨hirr, hsing⟩
    have hirrT : (A - 1)ᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
    have hsingT : (A - 1)ᵀ.IsSingularMMatrix := isSingularMMatrix_transpose_iff.mpr hsing
    obtain ⟨v, hv_pos, hv_ker, _⟩ :=
      exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix hirrT hsingT
    obtain ⟨u, hu_pos, hu_ker, _⟩ :=
      exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix hirr hsing
    refine ⟨⟨v, hv_pos, by rwa [hT]⟩, fun d hd0 hdne ↦ ?_⟩
    have hBZ : (A - 1 + Matrix.diagonal d).IsZMatrix :=
      hsing.isZMatrix.add (Matrix.isZMatrix_diagonal d)
    have hBirr : (A - 1 + Matrix.diagonal d).IsBlockIrreducible :=
      (Matrix.isBlockIrreducible_add_diagonal_iff (A - 1) d).mpr hirr
    have hBu : (A - 1 + Matrix.diagonal d) *ᵥ u = Matrix.diagonal d *ᵥ u := by
      rw [Matrix.add_mulVec, hu_ker, zero_add]
    have hBu_nn : 0 ≤ (A - 1 + Matrix.diagonal d) *ᵥ u := fun i ↦ by
      rw [hBu, Matrix.mulVec_diagonal]
      exact mul_nonneg (hd0 i) (hu_pos i).le
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdne
    have hBu_ne : (A - 1 + Matrix.diagonal d) *ᵥ u ≠ 0 :=
      Function.ne_iff.mpr ⟨i₀, by
        rw [hBu, Matrix.mulVec_diagonal, Pi.zero_apply]
        exact mul_ne_zero hi₀ (hu_pos i₀).ne'⟩
    exact (isNonsingularMMatrix_iff_exists_pos_mulVec_nonneg_ne_zero hBZ hBirr).mpr
      ⟨u, hu_pos, hBu_nn, hBu_ne⟩

end AssumptionsAndProp12

/-! ### 2. Iterate monotonicity and finite termination of generalized Newton iteration -/

section MonotonicityAndTermination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monotonicity of generalized Newton iterates from step `k ≥ 1` onward: whenever both
`A - diagSign (gnmSeq A b x₀ (k - 1))` and `A - diagSign (gnmSeq A b x₀ k)` are nonsingular
M-matrices, `gnmSeq A b x₀ k ≤ gnmSeq A b x₀ (k + 1)` holds entrywise. -/
theorem gnmSeq_le_succ_of_isNonsingularMMatrix {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k)
    (hprev : (A - diagSign (gnmSeq A b x₀ (k - 1))).IsNonsingularMMatrix)
    (hcurr : (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix) :
    gnmSeq A b x₀ k ≤ gnmSeq A b x₀ (k + 1) := by
  set xPrev := gnmSeq A b x₀ (k - 1)
  set xCurr := gnmSeq A b x₀ k
  set xNext := gnmSeq A b x₀ (k + 1)
  set M := A - diagSign xCurr
  have hprev_eq : (A - diagSign xPrev) *ᵥ xCurr = b := by
    have hstep := sub_diagSign_mulVec_gnmSeq_succ (A := A) (b := b) (x₀ := x₀) (i := k - 1)
      hprev.isUnit
    rwa [Nat.sub_add_cancel hk] at hstep
  have hcurr_eq : M *ᵥ xNext = b :=
    sub_diagSign_mulVec_gnmSeq_succ hcurr.isUnit
  have hdiff : M *ᵥ (xNext - xCurr) = |xCurr| - diagSign xPrev *ᵥ xCurr := by
    rw [Matrix.mulVec_sub, hcurr_eq, mulVec_sub_diagSign_self]
    rw [← hprev_eq, Matrix.sub_mulVec]
    abel
  have hrhs_nn : 0 ≤ M *ᵥ (xNext - xCurr) := fun j ↦ by
    rw [hdiff, Pi.zero_apply, Pi.sub_apply, Pi.abs_apply, diagSign_def, Matrix.mulVec_diagonal,
      sub_nonneg]
    calc signVec xPrev j * xCurr j
        ≤ |signVec xPrev j * xCurr j| := le_abs_self _
      _ = |signVec xPrev j| * |xCurr j| := abs_mul _ _
      _ ≤ 1 * |xCurr j| := mul_le_mul_of_nonneg_right (abs_signVec_le_one xPrev j) (abs_nonneg _)
      _ = |xCurr j| := one_mul _
  obtain ⟨hu, hinv⟩ := (isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hcurr.isZMatrix).mp hcurr
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsol_nn : 0 ≤ xNext - xCurr := by
    have h1 : 0 ≤ M⁻¹ *ᵥ (M *ᵥ (xNext - xCurr)) := hinv.mulVec_nonneg hrhs_nn
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h1
  exact fun j ↦ sub_nonneg.mp (hsol_nn j)

/-- Entrywise monotonicity of the diagonal generalized Jacobians `diagSign (gnmSeq A b x₀ k)` for
`k ≥ 1` whenever two consecutive generalized Newton iteration matrices are nonsingular
M-matrices. -/
theorem diagSign_gnmSeq_le_succ_of_isNonsingularMMatrix {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k)
    (hprev : (A - diagSign (gnmSeq A b x₀ (k - 1))).IsNonsingularMMatrix)
    (hcurr : (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix) :
    ∀ i j : ι, diagSign (gnmSeq A b x₀ k) i j ≤ diagSign (gnmSeq A b x₀ (k + 1)) i j := by
  have hmono := signVec_mono (gnmSeq_le_succ_of_isNonsingularMMatrix hk hprev hcurr)
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [diagSign_apply_self, diagSign_apply_self]
    exact hmono i
  · rw [diagSign_apply_ne _ hij, diagSign_apply_ne _ hij]

private noncomputable def posSignSet (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun j ↦ signVec (gnmSeq A b x₀ k) j = 1

private lemma isAVESolution_gnmSeq_of_card_posSignSet_lt
    {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {m : ℕ}
    (hns : ∀ k : ℕ, (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix)
    (hcard : (posSignSet A b x₀ (m + 1)).card < m) :
    IsAVESolution A b (gnmSeq A b x₀ (m + 1)) := by
  have hwd : IsGNMWellDefined A b x₀ := isGNMWellDefined_iff.mpr fun k ↦ (hns k).isUnit
  by_contra hnot
  have hnot_step : ∀ k : ℕ, 1 ≤ k → k ≤ m → ¬ IsAVESolution A b (gnmSeq A b x₀ (k + 1)) := by
    intro k _ hkm hsol_k
    have heq := gnmSeq_eq_of_ge_of_isAVESolution hwd hsol_k (m + 1) (Nat.add_le_add_right hkm 1)
    exact hnot (heq ▸ hsol_k)
  have hcard_step : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (posSignSet A b x₀ k).card + 1 ≤ (posSignSet A b x₀ (k + 1)).card := by
    intro k hk1 hkm
    have hmono : signVec (gnmSeq A b x₀ k) ≤ signVec (gnmSeq A b x₀ (k + 1)) :=
      signVec_mono (gnmSeq_le_succ_of_isNonsingularMMatrix hk1 (hns (k - 1)) (hns k))
    have hsub : posSignSet A b x₀ k ⊆ posSignSet A b x₀ (k + 1) := by
      intro j hj
      simp only [posSignSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h1 : (1 : ℝ) ≤ signVec (gnmSeq A b x₀ (k + 1)) j := hj ▸ hmono j
      have h2 : signVec (gnmSeq A b x₀ (k + 1)) j ≤ 1 :=
        (le_abs_self _).trans (abs_signVec_le_one _ j)
      exact le_antisymm h2 h1
    have hex : ∃ j : ι, signVec (gnmSeq A b x₀ (k + 1)) j ≠ 0 ∧
        signVec (gnmSeq A b x₀ (k + 1)) j ≠ signVec (gnmSeq A b x₀ k) j := by
      by_contra hall
      push Not at hall
      refine hnot_step k hk1 hkm
        (isAVESolution_gnmSeq_succ_of_diagSign_eq (hwd.isGNMDefinedUpTo (k + 1)) fun j hj ↦ ?_)
      rw [diagSign_apply_self] at hj
      rw [diagSign_apply_self, diagSign_apply_self]
      exact hall j hj
    obtain ⟨j₀, hj₀_nz, hj₀_ne⟩ := hex
    have hj₀_one : signVec (gnmSeq A b x₀ (k + 1)) j₀ = 1 := by
      rcases signVec_mem_set (gnmSeq A b x₀ (k + 1)) j₀ with hneg | hzero | hpos
      · exfalso
        have hle1 : signVec (gnmSeq A b x₀ k) j₀ ≤ -1 := hneg ▸ hmono j₀
        have hge1 : -1 ≤ signVec (gnmSeq A b x₀ k) j₀ :=
          (abs_le.mp (abs_signVec_le_one (gnmSeq A b x₀ k) j₀)).1
        exact hj₀_ne (hneg.trans (le_antisymm hle1 hge1).symm)
      · exact absurd hzero hj₀_nz
      · exact hpos
    have hj₀_mem : j₀ ∈ posSignSet A b x₀ (k + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_one⟩
    have hj₀_nmem : j₀ ∉ posSignSet A b x₀ k := by
      simp only [posSignSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h ↦ hj₀_ne (hj₀_one.trans h.symm)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ hj₀_nmem (heq ▸ hj₀_mem)⟩)
  have hlower : ∀ t : ℕ, t ≤ m → t ≤ (posSignSet A b x₀ (t + 1)).card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hcard_step (t + 1) (Nat.succ_pos t) ht
      omega
  have hm := hlower m le_rfl
  omega

omit [Fintype ι] in
private lemma sub_diagSign_eq_sub_one_add_diagonal (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A - diagSign x = (A - 1) + Matrix.diagonal ((1 : ι → ℝ) - signVec x) := by
  calc A - diagSign x
      = (A - 1) + ((1 : Matrix ι ι ℝ) - diagSign x) := by abel
    _ = (A - 1) + Matrix.diagonal ((1 : ι → ℝ) - signVec x) := by
        rw [one_sub_diagSign_eq_diagonal]; rfl

private lemma dotProduct_sub_one_mulVec_eq_zero {A : Matrix ι ι ℝ} {v : ι → ℝ}
    (hv_ker : (Aᵀ - 1) *ᵥ v = 0) (y : ι → ℝ) :
    v ⬝ᵥ ((A - 1) *ᵥ y) = 0 := by
  have hT : (A - (1 : Matrix ι ι ℝ))ᵀ *ᵥ v = 0 := by
    rwa [Matrix.transpose_sub, Matrix.transpose_one]
  calc v ⬝ᵥ ((A - 1) *ᵥ y)
      = (v ᵥ* (A - 1)) ⬝ᵥ y := Matrix.dotProduct_mulVec v (A - 1) y
    _ = ((A - 1)ᵀ *ᵥ v) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = 0 := by rw [hT, zero_dotProduct]

private lemma gnmSeq_invariant_and_terminates_of_dotProduct_nonpos
    {A : Matrix ι ι ℝ} (hirr : (A - 1).IsBlockIrreducible) (hsing : (A - 1).IsSingularMMatrix)
    {v b x₀ : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_ker : (Aᵀ - 1) *ᵥ v = 0)
    (hvb : v ⬝ᵥ b ≤ 0) (hx₀ : diagSign x₀ ≠ 1) :
    (∀ k : ℕ, diagSign (gnmSeq A b x₀ k) ≠ 1 ∧
        (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix) ∧
      IsGNMWellDefined A b x₀ ∧
      IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
      (∀ m ≥ Fintype.card ι + 1, gnmSeq A b x₀ m = gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
      Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds (gnmSeq A b x₀ (Fintype.card ι + 1))) := by
  have hne : Nonempty ι := hirr.nonempty
  have hA2 :=
    (assumptionA2_iff.mp
      (assumptionA2_iff_sub_one_isBlockIrreducible_and_isSingularMMatrix.mpr ⟨hirr, hsing⟩)).2
  have hns_of_ne_one : ∀ x : ι → ℝ, diagSign x ≠ 1 → (A - diagSign x).IsNonsingularMMatrix := by
    intro x hx
    obtain ⟨j₀, hj₀⟩ := diagSign_ne_one_iff.mp hx
    have hsign_le : signVec x j₀ ≤ 0 := by
      rcases lt_trichotomy (x j₀) 0 with hneg | hzero | hpos
      · rw [signVec_apply, Real.sign_of_neg hneg]; norm_num
      · rw [signVec_apply, hzero, Real.sign_zero]
      · linarith
    have hd_ne : (1 : ι → ℝ) - signVec x ≠ 0 :=
      Function.ne_iff.mpr ⟨j₀, by simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply]; linarith⟩
    rw [sub_diagSign_eq_sub_one_add_diagonal]
    exact hA2 ((1 : ι → ℝ) - signVec x) (one_sub_signVec_nonneg x) hd_ne
  have hinv : ∀ k : ℕ, diagSign (gnmSeq A b x₀ k) ≠ 1 ∧
      (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix := by
    intro k
    induction k with
    | zero =>
      rw [gnmSeq_zero]
      exact ⟨hx₀, hns_of_ne_one x₀ hx₀⟩
    | succ k ih =>
      obtain ⟨hxk_ne, hxk_ns⟩ := ih
      set xk := gnmSeq A b x₀ k
      set xk1 := gnmSeq A b x₀ (k + 1)
      have hstep : (A - diagSign xk) *ᵥ xk1 = b :=
        sub_diagSign_mulVec_gnmSeq_succ hxk_ns.isUnit
      have hpair : v ⬝ᵥ (((1 : Matrix ι ι ℝ) - diagSign xk) *ᵥ xk1) = v ⬝ᵥ b := by
        have hdecomp : b = (A - 1) *ᵥ xk1 + ((1 : Matrix ι ι ℝ) - diagSign xk) *ᵥ xk1 := by
          rw [← hstep, ← Matrix.add_mulVec]; congr 1; abel
        calc v ⬝ᵥ (((1 : Matrix ι ι ℝ) - diagSign xk) *ᵥ xk1)
            = 0 + v ⬝ᵥ (((1 : Matrix ι ι ℝ) - diagSign xk) *ᵥ xk1) := (zero_add _).symm
          _ = v ⬝ᵥ ((A - 1) *ᵥ xk1) + v ⬝ᵥ (((1 : Matrix ι ι ℝ) - diagSign xk) *ᵥ xk1) := by
              rw [dotProduct_sub_one_mulVec_eq_zero hv_ker xk1]
          _ = v ⬝ᵥ b := by rw [← dotProduct_add, ← hdecomp]
      have hxk1_ne : diagSign xk1 ≠ 1 := by
        intro h1
        have hxpos : ∀ j : ι, 0 < xk1 j := diagSign_eq_one_iff.mp h1
        obtain ⟨j₀, hj₀⟩ := diagSign_ne_one_iff.mp hxk_ne
        have hsign_le : signVec xk j₀ ≤ 0 := by
          rcases lt_trichotomy (xk j₀) 0 with hneg | hzero | hpos
          · rw [signVec_apply, Real.sign_of_neg hneg]; norm_num
          · rw [signVec_apply, hzero, Real.sign_zero]
          · linarith
        have h1ms_pos : 0 < 1 - signVec xk j₀ := by linarith
        have hnn := one_sub_signVec_nonneg xk
        have hsum_pos : 0 < v ⬝ᵥ (((1 : Matrix ι ι ℝ) - diagSign xk) *ᵥ xk1) := by
          rw [one_sub_diagSign_eq_diagonal]
          refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · rw [Matrix.mulVec_diagonal]
            exact mul_nonneg (hv_pos j).le (mul_nonneg (hnn j) (hxpos j).le)
          · rw [Matrix.mulVec_diagonal]
            exact mul_pos (hv_pos j₀) (mul_pos h1ms_pos (hxpos j₀))
        linarith
      exact ⟨hxk1_ne, hns_of_ne_one xk1 hxk1_ne⟩
  have hns : ∀ k : ℕ, (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix :=
    fun k ↦ (hinv k).2
  have hwd : IsGNMWellDefined A b x₀ := isGNMWellDefined_iff.mpr fun k ↦ (hns k).isUnit
  have hcard : (posSignSet A b x₀ (Fintype.card ι + 1)).card < Fintype.card ι := by
    obtain ⟨j₀, hj₀⟩ := diagSign_ne_one_iff.mp (hinv (Fintype.card ι + 1)).1
    have hj₀_nmem : j₀ ∉ posSignSet A b x₀ (Fintype.card ι + 1) := by
      simp only [posSignSet, Finset.mem_filter, Finset.mem_univ, true_and, signVec_apply_eq_one_iff]
      linarith
    have hss : posSignSet A b x₀ (Fintype.card ι + 1) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun hu ↦ hj₀_nmem (hu ▸ Finset.mem_univ j₀)⟩
    simpa using Finset.card_lt_card hss
  have hsol : IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 1)) :=
    isAVESolution_gnmSeq_of_card_posSignSet_lt hns hcard
  have hconst := gnmSeq_eq_of_ge_of_isAVESolution hwd hsol
  have htend : Filter.Tendsto (gnmSeq A b x₀) Filter.atTop
      (nhds (gnmSeq A b x₀ (Fintype.card ι + 1))) :=
    tendsto_atTop_of_eventually_const hconst
  exact ⟨hinv, hwd, hsol, hconst, htend⟩

/-- If `A - 1` is a nonsingular M-matrix, then for every right-hand side `b` and every initial
vector `x₀`, the generalized Newton sequence is globally well-defined and terminates at an exact
solution of `A *ᵥ x - |x| = b` in at most `Fintype.card ι + 2` iterations. -/
theorem gnmSeq_terminates_of_sub_one_isNonsingularMMatrix
    {A : Matrix ι ι ℝ} (hA : (A - 1).IsNonsingularMMatrix) (b x₀ : ι → ℝ) :
    IsGNMWellDefined A b x₀ ∧
      IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 2)) ∧
      (∀ m ≥ Fintype.card ι + 2, gnmSeq A b x₀ m = gnmSeq A b x₀ (Fintype.card ι + 2)) ∧
      Filter.Tendsto (gnmSeq A b x₀) Filter.atTop
        (nhds (gnmSeq A b x₀ (Fintype.card ι + 2))) := by
  have hns : ∀ k : ℕ, (A - diagSign (gnmSeq A b x₀ k)).IsNonsingularMMatrix := fun k ↦ by
    rw [sub_diagSign_eq_sub_one_add_diagonal]
    exact hA.add_diagonal (one_sub_signVec_nonneg _)
  have hwd : IsGNMWellDefined A b x₀ := isGNMWellDefined_iff.mpr fun k ↦ (hns k).isUnit
  have hcard : (posSignSet A b x₀ (Fintype.card ι + 2)).card < Fintype.card ι + 1 :=
    Nat.lt_succ_of_le (Finset.card_le_univ _)
  have hsol : IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 2)) :=
    isAVESolution_gnmSeq_of_card_posSignSet_lt (m := Fintype.card ι + 1) hns hcard
  have hconst := gnmSeq_eq_of_ge_of_isAVESolution hwd hsol
  have htend : Filter.Tendsto (gnmSeq A b x₀) Filter.atTop
      (nhds (gnmSeq A b x₀ (Fintype.card ι + 2))) :=
    tendsto_atTop_of_eventually_const hconst
  exact ⟨hwd, hsol, hconst, htend⟩

/-- If `A - 1` is a block-irreducible singular M-matrix with strictly positive left nullvector
`v` (`(Aᵀ - 1) *ᵥ v = 0`) and `v ⬝ᵥ b < 0`, then for every initial vector `x₀` satisfying
`diagSign x₀ ≠ 1`, the generalized Newton sequence is globally well-defined and terminates at an
exact solution of `A *ᵥ x - |x| = b` in at most `Fintype.card ι + 1` iterations. -/
theorem gnmSeq_terminates_of_sub_one_isSingularMMatrix_of_dotProduct_neg
    {A : Matrix ι ι ℝ} (hirr : (A - 1).IsBlockIrreducible) (hsing : (A - 1).IsSingularMMatrix)
    {v b x₀ : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_ker : (Aᵀ - 1) *ᵥ v = 0)
    (hvb : v ⬝ᵥ b < 0) (hx₀ : diagSign x₀ ≠ 1) :
    IsGNMWellDefined A b x₀ ∧
      IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
      (∀ m ≥ Fintype.card ι + 1, gnmSeq A b x₀ m = gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
      Filter.Tendsto (gnmSeq A b x₀) Filter.atTop
        (nhds (gnmSeq A b x₀ (Fintype.card ι + 1))) :=
  (gnmSeq_invariant_and_terminates_of_dotProduct_nonpos hirr hsing hv_pos hv_ker hvb.le hx₀).2

end MonotonicityAndTermination

/-! ### 3. Step-zero sign non-monotonicity and `2 × 2` trajectory requiring `4 = n + 2` steps -/

section FourIterationExample

private lemma inv_mulVec_eq_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} {b v : Fin 2 → ℝ}
    (hdet : M.det ≠ 0) (hMv : M *ᵥ v = b) :
    M⁻¹ *ᵥ b = v := by
  have hu : IsUnit M.det := Ne.isUnit hdet
  rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private lemma signVec_fin2_of_lt {x : Fin 2 → ℝ} {s₀ s₁ : ℝ}
    (h₀ : signVec x 0 = s₀) (h₁ : signVec x 1 = s₁) :
    signVec x = ![s₀, s₁] := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Even when `A - 1` is a nonsingular M-matrix, entrywise monotonicity of the diagonal generalized
Jacobian fails in general at the initial step: there exist `A : Matrix (Fin 2) (Fin 2) ℝ` with
`(A - 1).IsNonsingularMMatrix` and `b, x₀ : Fin 2 → ℝ` for which `diagSign x₀ ≤ diagSign (gnmSeq A b
x₀ 1)` does not hold entrywise. -/
theorem exists_sub_one_isNonsingularMMatrix_not_diagSign_le_gnmSeq_one :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : Fin 2 → ℝ),
      (A - 1).IsNonsingularMMatrix ∧
        ¬ ∀ i j : Fin 2, diagSign x₀ i j ≤ diagSign (gnmSeq A b x₀ 1) i j := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
  let b : Fin 2 → ℝ := ![-4, -4]
  let x₀ : Fin 2 → ℝ := ![1, 1]
  have h0nn : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ le_rfl
  have hρ : Matrix.perronRoot (0 : Matrix (Fin 2) (Fin 2) ℝ) < 2 :=
    Matrix.perronRoot_lt_of_exists_pos_mulVec_lt h0nn (γ := 2) (by norm_num)
      (w := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ by simp)
  have hA1 : (A - 1).IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff.mpr ⟨2, 0, by norm_num, h0nn, hρ, by
      ext i j
      by_cases hij : i = j <;> simp [A, hij]; norm_num⟩
  have hs0 : signVec x₀ = ![1, 1] :=
    signVec_fin2_of_lt
      (by rw [signVec_apply]; exact Real.sign_of_pos (by norm_num [x₀]))
      (by rw [signVec_apply]; exact Real.sign_of_pos (by norm_num [x₀]))
  have hdet0 : (A - diagSign x₀).det ≠ 0 := by
    rw [diagSign_def, hs0, Matrix.det_fin_two]
    simp [A]; norm_num
  have hx1 : gnmSeq A b x₀ 1 = ![-2, -2] := by
    rw [gnmSeq_succ, gnmSeq_zero]
    refine inv_mulVec_eq_of_det_ne_zero hdet0 ?_
    rw [diagSign_def, hs0, Matrix.sub_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [A, b, Matrix.smul_mulVec, Matrix.one_mulVec] <;> norm_num
  refine ⟨A, b, x₀, hA1, fun hle ↦ ?_⟩
  have h00 := hle 0 0
  rw [hx1, diagSign_apply_self, diagSign_apply_self, signVec_apply, signVec_apply] at h00
  have hs_pos : Real.sign (x₀ 0) = 1 := Real.sign_of_pos (by norm_num [x₀])
  have hs_neg : Real.sign (![-2, -2] 0) = -1 := Real.sign_of_neg (by norm_num)
  rw [hs_pos, hs_neg] at h00
  norm_num at h00

/-- Coefficient matrix `![![59 / 100, 102 / 100], ![15 / 100, 67 / 100]]` of the `2 × 2` system
on which generalized Newton iteration takes exactly four iterations to reach an exact solution. -/
noncomputable def remark2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![59 / 100, 102 / 100], ![15 / 100, 67 / 100]]

/-- Definitional expansion of `remark2Matrix`. -/
theorem remark2Matrix_def :
    remark2Matrix = Matrix.of ![![59 / 100, 102 / 100], ![15 / 100, 67 / 100]] := by
  rfl

/-- Right-hand side vector `![168 / 100, 5 / 100]` of the four-iteration `2 × 2` example. -/
noncomputable def remark2Vec : Fin 2 → ℝ :=
  ![168 / 100, 5 / 100]

/-- Definitional expansion of `remark2Vec`. -/
theorem remark2Vec_def : remark2Vec = ![168 / 100, 5 / 100] := by
  rfl

/-- Initial vector `![-46 / 100, -61 / 100]` of the four-iteration `2 × 2` example. -/
noncomputable def remark2Init : Fin 2 → ℝ :=
  ![-46 / 100, -61 / 100]

/-- Definitional expansion of `remark2Init`. -/
theorem remark2Init_def : remark2Init = ![-46 / 100, -61 / 100] := by
  rfl

/-- Starting from `remark2Init`, generalized Newton iteration on `(remark2Matrix, remark2Vec)` has
nonsingular iteration matrices across the first four steps, visits non-solutions at steps `0, 1, 2,
3`, and reaches an exact solution at step `4`. -/
theorem remark2_gnm_exact_four_iterations :
    IsGNMDefinedUpTo remark2Matrix remark2Vec remark2Init 4 ∧
      (∀ k < 4,
        ¬ IsAVESolution remark2Matrix remark2Vec
          (gnmSeq remark2Matrix remark2Vec remark2Init k)) ∧
      IsAVESolution remark2Matrix remark2Vec
        (gnmSeq remark2Matrix remark2Vec remark2Init 4) := by
  have hs0 : signVec remark2Init = ![-1, -1] :=
    signVec_fin2_of_lt
      (by rw [signVec_apply, remark2Init_def]; exact Real.sign_of_neg (by norm_num))
      (by rw [signVec_apply, remark2Init_def]; exact Real.sign_of_neg (by norm_num))
  have hdet0 : (remark2Matrix - diagSign remark2Init).det ≠ 0 := by
    rw [diagSign_def, hs0, remark2Matrix_def, Matrix.det_fin_two]
    simp; norm_num
  have hx1 : gnmSeq remark2Matrix remark2Vec remark2Init 1 = ![9182 / 8341, -575 / 8341] := by
    rw [gnmSeq_succ, gnmSeq_zero]
    refine inv_mulVec_eq_of_det_ne_zero hdet0 ?_
    rw [diagSign_def, hs0, remark2Matrix_def, remark2Vec_def, Matrix.sub_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp <;> norm_num
  have hs1 : signVec (gnmSeq remark2Matrix remark2Vec remark2Init 1) = ![1, -1] :=
    signVec_fin2_of_lt
      (by rw [signVec_apply, hx1]; exact Real.sign_of_pos (by norm_num))
      (by rw [signVec_apply, hx1]; exact Real.sign_of_neg (by norm_num))
  have hdet1 :
      (remark2Matrix - diagSign (gnmSeq remark2Matrix remark2Vec remark2Init 1)).det ≠ 0 := by
    rw [diagSign_def, hs1, remark2Matrix_def, Matrix.det_fin_two]
    simp; norm_num
  have hx2 : gnmSeq remark2Matrix remark2Vec remark2Init 2 = ![-27546 / 8377, 2725 / 8377] := by
    rw [gnmSeq_succ]
    refine inv_mulVec_eq_of_det_ne_zero hdet1 ?_
    rw [diagSign_def, hs1, remark2Matrix_def, remark2Vec_def, Matrix.sub_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp <;> norm_num
  have hs2 : signVec (gnmSeq remark2Matrix remark2Vec remark2Init 2) = ![-1, 1] :=
    signVec_fin2_of_lt
      (by rw [signVec_apply, hx2]; exact Real.sign_of_neg (by norm_num))
      (by rw [signVec_apply, hx2]; exact Real.sign_of_pos (by norm_num))
  have hdet2 :
      (remark2Matrix - diagSign (gnmSeq remark2Matrix remark2Vec remark2Init 2)).det ≠ 0 := by
    rw [diagSign_def, hs2, remark2Matrix_def, Matrix.det_fin_two]
    simp; norm_num
  have hx3 : gnmSeq remark2Matrix remark2Vec remark2Init 3 = ![2018 / 2259, 575 / 2259] := by
    rw [gnmSeq_succ]
    refine inv_mulVec_eq_of_det_ne_zero hdet2 ?_
    rw [diagSign_def, hs2, remark2Matrix_def, remark2Vec_def, Matrix.sub_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp <;> norm_num
  have hs3 : signVec (gnmSeq remark2Matrix remark2Vec remark2Init 3) = ![1, 1] :=
    signVec_fin2_of_lt
      (by rw [signVec_apply, hx3]; exact Real.sign_of_pos (by norm_num))
      (by rw [signVec_apply, hx3]; exact Real.sign_of_pos (by norm_num))
  have hdet3 :
      (remark2Matrix - diagSign (gnmSeq remark2Matrix remark2Vec remark2Init 3)).det ≠ 0 := by
    rw [diagSign_def, hs3, remark2Matrix_def, Matrix.det_fin_two]
    simp; norm_num
  have hx4 : gnmSeq remark2Matrix remark2Vec remark2Init 4 = ![2018 / 59, 2725 / 177] := by
    rw [gnmSeq_succ]
    refine inv_mulVec_eq_of_det_ne_zero hdet3 ?_
    rw [diagSign_def, hs3, remark2Matrix_def, remark2Vec_def, Matrix.sub_mulVec]
    ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp <;> norm_num
  have hdef : IsGNMDefinedUpTo remark2Matrix remark2Vec remark2Init 4 := by
    rw [isGNMDefinedUpTo_iff]
    intro k hk
    rw [Matrix.isUnit_iff_isUnit_det]
    interval_cases k
    · rw [gnmSeq_zero]; exact Ne.isUnit hdet0
    · exact Ne.isUnit hdet1
    · exact Ne.isUnit hdet2
    · exact Ne.isUnit hdet3
  have hnot :
      ∀ k < 4, ¬ IsAVESolution remark2Matrix remark2Vec
        (gnmSeq remark2Matrix remark2Vec remark2Init k) := by
    intro k hk hsol
    have heq := congrFun (isAVESolution_iff.mp hsol) 0
    interval_cases k
    · rw [gnmSeq_zero, remark2Matrix_def, remark2Vec_def, remark2Init_def] at heq
      simp only [Pi.sub_apply, Pi.abs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at heq
      norm_num at heq
    · rw [hx1, remark2Matrix_def, remark2Vec_def] at heq
      simp only [Pi.sub_apply, Pi.abs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at heq
      norm_num at heq
    · rw [hx2, remark2Matrix_def, remark2Vec_def] at heq
      simp only [Pi.sub_apply, Pi.abs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at heq
      norm_num at heq
    · rw [hx3, remark2Matrix_def, remark2Vec_def] at heq
      simp only [Pi.sub_apply, Pi.abs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at heq
      norm_num at heq
  have hsol4 :
      IsAVESolution remark2Matrix remark2Vec (gnmSeq remark2Matrix remark2Vec remark2Init 4) := by
    rw [isAVESolution_iff, hx4, remark2Matrix_def, remark2Vec_def]
    ext i
    fin_cases i <;> simp <;> norm_num
  exact ⟨hdef, hnot, hsol4⟩

end FourIterationExample

/-! ### 4. Solvability trichotomy, infinite solution rays, and boundary-solution selection -/

section SolvabilityTrichotomyAndTheorem15

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma dotProduct_sub_abs_of_isAVESolution {A : Matrix ι ι ℝ} {v b x : ι → ℝ}
    (hv_ker : (Aᵀ - 1) *ᵥ v = 0) (hx : IsAVESolution A b x) :
    v ⬝ᵥ (x - |x|) = v ⬝ᵥ b := by
  have hb : b = (A - 1) *ᵥ x + (x - |x|) := by
    rw [← isAVESolution_iff.mp hx, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [hb, dotProduct_add, dotProduct_sub_one_mulVec_eq_zero hv_ker x, zero_add]

/-- If `A - 1` is a nonsingular M-matrix, then `A *ᵥ x - |x| = b` admits a unique solution for
every right-hand side `b`. -/
theorem existsUnique_isAVESolution_of_sub_one_isNonsingularMMatrix
    {A : Matrix ι ι ℝ} (hA : (A - 1).IsNonsingularMMatrix) (b : ι → ℝ) :
    ∃! x : ι → ℝ, IsAVESolution A b x := by
  refine ⟨gnmSeq A b 0 (Fintype.card ι + 2),
    (gnmSeq_terminates_of_sub_one_isNonsingularMMatrix hA b 0).2.1, fun y hy ↦ ?_⟩
  exact eq_of_isAVESolution_of_isRegularInterval
    (isRegularInterval_of_isNonsingularMMatrix_sub_one hA) hy
    (gnmSeq_terminates_of_sub_one_isNonsingularMMatrix hA b 0).2.1

/-- If `A - 1` is a singular M-matrix, then the interval matrix `[A - 1, A + 1]` is not regular. -/
theorem not_isRegularInterval_of_sub_one_isSingularMMatrix
    {A : Matrix ι ι ℝ} (hsing : (A - 1).IsSingularMMatrix) :
    ¬ IsRegularInterval A := by
  intro hreg
  have hu : IsUnit (A - Matrix.diagonal (fun _ : ι ↦ (1 : ℝ))) :=
    isRegularInterval_iff_forall_diagonal.mp hreg (fun _ ↦ 1) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  rw [Matrix.diagonal_one] at hu
  have hdet_unit : IsUnit (A - 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [hsing.det_eq_zero] at hdet_unit
  exact not_isUnit_zero hdet_unit

/-- If the interval matrix `[A - 1, A + 1]` is not regular, then `A *ᵥ x - |x| = b` does not have a
unique solution for every right-hand side `b`. -/
theorem not_forall_existsUnique_isAVESolution_of_not_isRegularInterval
    {A : Matrix ι ι ℝ} (hnot : ¬ IsRegularInterval A) :
    ¬ ∀ b : ι → ℝ, ∃! x : ι → ℝ, IsAVESolution A b x := by
  rw [isRegularInterval_iff_forall_diagonal] at hnot
  push Not at hnot
  obtain ⟨d, hd, hnu⟩ := hnot
  have hdet0 : (A - Matrix.diagonal d).det = 0 := by
    by_contra hne
    exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAz : A *ᵥ z = Matrix.diagonal d *ᵥ z :=
    sub_eq_zero.mp (by rwa [Matrix.sub_mulVec] at hz_ker)
  let x : ι → ℝ := fun j ↦ (d j * |z j| + z j) / 2
  let y : ι → ℝ := fun j ↦ (d j * |z j| - z j) / 2
  have hxy_sub : x - y = z := by
    ext j; dsimp [x, y]; ring
  have hxy_ne : x ≠ y := fun heq ↦ hz_ne (by rw [← hxy_sub, heq, sub_self])
  have habs_j : ∀ j : ι, |x j| - |y j| = d j * z j := fun j ↦ by
    rcases le_or_gt 0 (z j) with hzj | hzj
    · have hxj : 0 ≤ x j := by
        dsimp [x]
        rw [abs_of_nonneg hzj]
        have h1 : 0 ≤ (d j + 1) * z j := mul_nonneg (by linarith [(hd j).1]) hzj
        linarith
      have hyj : y j ≤ 0 := by
        dsimp [y]
        rw [abs_of_nonneg hzj]
        have h1 : (d j - 1) * z j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [(hd j).2]) hzj
        linarith
      rw [abs_of_nonneg hxj, abs_of_nonpos hyj]
      dsimp [x, y]
      rw [abs_of_nonneg hzj]
      ring
    · have hxj : x j ≤ 0 := by
        dsimp [x]
        rw [abs_of_neg hzj]
        have h1 : (1 - d j) * z j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [(hd j).2]) hzj.le
        linarith
      have hyj : 0 ≤ y j := by
        dsimp [y]
        rw [abs_of_neg hzj]
        have h1 : 0 ≤ (-(1 + d j)) * z j :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [(hd j).1]) hzj.le
        linarith
      rw [abs_of_nonpos hxj, abs_of_nonneg hyj]
      dsimp [x, y]
      rw [abs_of_neg hzj]
      ring
  have habs_sub : |x| - |y| = Matrix.diagonal d *ᵥ z := by
    ext j
    rw [Pi.sub_apply, Pi.abs_apply, Pi.abs_apply, Matrix.mulVec_diagonal]
    exact habs_j j
  let b : ι → ℝ := A *ᵥ x - |x|
  have hx : IsAVESolution A b x := isAVESolution_iff.mpr rfl
  have hy : IsAVESolution A b y := by
    rw [isAVESolution_iff]
    have hdiff : (A *ᵥ x - |x|) - (A *ᵥ y - |y|) = 0 := by
      calc (A *ᵥ x - |x|) - (A *ᵥ y - |y|)
          = A *ᵥ (x - y) - (|x| - |y|) := by rw [Matrix.mulVec_sub]; abel
        _ = A *ᵥ z - Matrix.diagonal d *ᵥ z := by rw [hxy_sub, habs_sub]
        _ = 0 := sub_eq_zero.mpr hAz
    exact (sub_eq_zero.mp hdiff).symm
  intro hall
  obtain ⟨_, _, huniq⟩ := hall b
  exact hxy_ne ((huniq x hx).trans (huniq y hy).symm)

/-- If `A - 1` is a singular M-matrix, then `A *ᵥ x - |x| = b` cannot have a unique solution for
every right-hand side `b`. -/
theorem not_forall_existsUnique_isAVESolution_of_sub_one_isSingularMMatrix
    {A : Matrix ι ι ℝ} (hsing : (A - 1).IsSingularMMatrix) :
    ¬ ∀ b : ι → ℝ, ∃! x : ι → ℝ, IsAVESolution A b x :=
  not_forall_existsUnique_isAVESolution_of_not_isRegularInterval
    (not_isRegularInterval_of_sub_one_isSingularMMatrix hsing)

/-- If `A - 1` is a block-irreducible singular M-matrix with strictly positive left nullvector `v`
(`(Aᵀ - 1) *ᵥ v = 0`) and `v ⬝ᵥ b < 0`, then `A *ᵥ x - |x| = b` has a unique solution. -/
theorem existsUnique_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_neg
    {A : Matrix ι ι ℝ} (hirr : (A - 1).IsBlockIrreducible) (hsing : (A - 1).IsSingularMMatrix)
    {v b : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_ker : (Aᵀ - 1) *ᵥ v = 0)
    (hvb : v ⬝ᵥ b < 0) :
    ∃! x : ι → ℝ, IsAVESolution A b x := by
  classical
  obtain ⟨i₀⟩ := hirr.nonempty
  have hne : Nonempty ι := ⟨i₀⟩
  have hx0_ne : diagSign (0 : ι → ℝ) ≠ 1 := diagSign_ne_one_iff.mpr ⟨i₀, le_rfl⟩
  have hex : IsAVESolution A b (gnmSeq A b 0 (Fintype.card ι + 1)) :=
    (gnmSeq_terminates_of_sub_one_isSingularMMatrix_of_dotProduct_neg
      hirr hsing hv_pos hv_ker hvb hx0_ne).2.1
  have huniq : ∀ x y : ι → ℝ, IsAVESolution A b x → IsAVESolution A b y → x = y := by
    intro x y hx hy
    have hpair_x : v ⬝ᵥ (x - |x|) < 0 := by
      rwa [dotProduct_sub_abs_of_isAVESolution hv_ker hx]
    have hex_neg : ∃ j₀ : ι, x j₀ < 0 := by
      by_contra hall
      push Not at hall
      have hzero : x - |x| = 0 := by
        ext j
        simp [abs_of_nonneg (hall j)]
      rw [hzero, dotProduct_zero] at hpair_x
      exact lt_irrefl 0 hpair_x
    obtain ⟨j₀, hxj₀⟩ := hex_neg
    let d : ι → ℝ := fun j ↦ if x j = y j then signVec x j else (|x j| - |y j|) / (x j - y j)
    have hsec : Matrix.diagonal d *ᵥ (x - y) = |x| - |y| := by
      ext j
      rw [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.sub_apply, Pi.abs_apply, Pi.abs_apply]
      dsimp only [d]
      split_ifs with hxy
      · simp [hxy]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
    have hker : (A - Matrix.diagonal d) *ᵥ (x - y) = 0 := by
      calc (A - Matrix.diagonal d) *ᵥ (x - y)
          = A *ᵥ (x - y) - Matrix.diagonal d *ᵥ (x - y) := Matrix.sub_mulVec _ _ _
        _ = (A *ᵥ x - |x|) - (A *ᵥ y - |y|) := by rw [Matrix.mulVec_sub, hsec]; abel
        _ = 0 := by rw [isAVESolution_iff.mp hx, isAVESolution_iff.mp hy, sub_self]
    have hd_le_one : ∀ j : ι, d j ≤ 1 := fun j ↦ by
      dsimp only [d]
      split_ifs with hxy
      · exact (le_abs_self _).trans (abs_signVec_le_one x j)
      · have hsub_ne : x j - y j ≠ 0 := sub_ne_zero.mpr hxy
        have habs : |(|x j| - |y j|) / (x j - y j)| ≤ 1 := by
          rw [abs_div]
          exact (div_le_one (abs_pos.mpr hsub_ne)).mpr (abs_abs_sub_abs_le (x j) (y j))
        exact (le_abs_self _).trans habs
    have h1md_nn : 0 ≤ (1 : ι → ℝ) - d := fun j ↦ sub_nonneg.mpr (hd_le_one j)
    have hdj₀_ne : d j₀ ≠ 1 := by
      intro hd1
      dsimp only [d] at hd1
      split_ifs at hd1 with hxy
      · rw [signVec_apply, Real.sign_of_neg hxj₀] at hd1
        norm_num at hd1
      · have hsub_ne : x j₀ - y j₀ ≠ 0 := sub_ne_zero.mpr hxy
        have heq : |x j₀| - |y j₀| = x j₀ - y j₀ := (div_eq_one_iff_eq hsub_ne).mp hd1
        rw [abs_of_neg hxj₀] at heq
        rcases lt_or_ge (y j₀) 0 with hyneg | hynn
        · rw [abs_of_neg hyneg] at heq
          exact hxy (by linarith)
        · rw [abs_of_nonneg hynn] at heq
          linarith
    have h1md_ne : (1 : ι → ℝ) - d ≠ 0 :=
      Function.ne_iff.mpr ⟨j₀, sub_ne_zero.mpr hdj₀_ne.symm⟩
    have hA2 :=
      (assumptionA2_iff.mp
        (assumptionA2_iff_sub_one_isBlockIrreducible_and_isSingularMMatrix.mpr ⟨hirr, hsing⟩)).2
    have hsplit : A - Matrix.diagonal d = (A - 1) + Matrix.diagonal ((1 : ι → ℝ) - d) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, Pi.sub_apply, Pi.one_apply]
        ring
      · simp [hij]
    have hu : IsUnit (A - Matrix.diagonal d) := by
      rw [hsplit]
      exact (hA2 ((1 : ι → ℝ) - d) h1md_nn h1md_ne).isUnit
    have hdet : IsUnit (A - Matrix.diagonal d).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hzero : x - y = 0 := by
      calc x - y = 1 *ᵥ (x - y) := (Matrix.one_mulVec _).symm
        _ = ((A - Matrix.diagonal d)⁻¹ * (A - Matrix.diagonal d)) *ᵥ (x - y) := by
            rw [Matrix.nonsing_inv_mul _ hdet]
        _ = (A - Matrix.diagonal d)⁻¹ *ᵥ ((A - Matrix.diagonal d) *ᵥ (x - y)) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hzero
  exact ⟨gnmSeq A b 0 (Fintype.card ι + 1), hex, fun y hy ↦
    huniq y (gnmSeq A b 0 (Fintype.card ι + 1)) hy hex⟩

/-- If `v > 0` lies in the kernel of `Aᵀ - 1` and `0 < v ⬝ᵥ b`, then `A *ᵥ x - |x| = b` has no
solution. -/
theorem not_exists_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_pos
    {A : Matrix ι ι ℝ} {v b : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_ker : (Aᵀ - 1) *ᵥ v = 0)
    (hvb : 0 < v ⬝ᵥ b) :
    ¬ ∃ x : ι → ℝ, IsAVESolution A b x := by
  rintro ⟨x, hx⟩
  have hpair := dotProduct_sub_abs_of_isAVESolution hv_ker hx
  have hle : v ⬝ᵥ (x - |x|) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hv_pos i).le (sub_nonpos.mpr (le_abs_self (x i)))
  linarith

/-- If `A - 1` is a block-irreducible singular M-matrix with strictly positive left nullvector `v`
(`(Aᵀ - 1) *ᵥ v = 0`) and `v ⬝ᵥ b = 0`, then the absolute value equation `A *ᵥ x - |x| = b` has
infinitely many solutions. -/
theorem infinite_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_eq_zero
    {A : Matrix ι ι ℝ} (hirr : (A - 1).IsBlockIrreducible) (hsing : (A - 1).IsSingularMMatrix)
    {v b : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_ker : (Aᵀ - 1) *ᵥ v = 0)
    (hvb : v ⬝ᵥ b = 0) :
    {x : ι → ℝ | IsAVESolution A b x}.Infinite := by
  obtain ⟨i₀⟩ := hirr.nonempty
  have hne : Nonempty ι := ⟨i₀⟩
  obtain ⟨u, hu_pos, hu_ker, _⟩ :=
    exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix hirr hsing
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ v ⬝ᵥ y
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hrange_le : LinearMap.range (A - 1).mulVecLin ≤ LinearMap.ker φ := by
    rintro y ⟨x, rfl⟩
    exact dotProduct_sub_one_mulVec_eq_zero hv_ker x
  have hker_dim : Module.finrank ℝ (LinearMap.ker (A - 1).mulVecLin) = 1 :=
    hsing.isZMatrix.finrank_ker_mulVecLin_of_isBlockIrreducible_of_mulVec_eq_zero
      hirr hu_pos hu_ker
  have hnull_M := LinearMap.finrank_range_add_finrank_ker (A - 1).mulVecLin
  have hdom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨(r / v i₀) • Pi.single i₀ 1, by
      change v ⬝ᵥ ((r / v i₀) • Pi.single i₀ 1) = r
      rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
        div_mul_cancel₀ r (hv_pos i₀).ne']⟩
  have hrange_φ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hnull_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hfinrank_eq :
      Module.finrank ℝ (LinearMap.range (A - 1).mulVecLin) =
        Module.finrank ℝ (LinearMap.ker φ) := by
    omega
  have hrange_eq : LinearMap.range (A - 1).mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hfinrank_eq
  have hb_mem : b ∈ LinearMap.range (A - 1).mulVecLin := by
    rw [hrange_eq, LinearMap.mem_ker]
    exact hvb
  obtain ⟨w, hw⟩ := hb_mem
  have hw_eq : (A - 1) *ᵥ w = b := hw
  let α₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i / u i)
  let ray : ℕ → (ι → ℝ) := fun n ↦ w - (α₀ - (n : ℝ)) • u
  have hray_mem : ∀ n : ℕ, ray n ∈ {x : ι → ℝ | IsAVESolution A b x} := fun n ↦ by
    have hnn : 0 ≤ ray n := fun i ↦ by
      have hα_le : α₀ - (n : ℝ) ≤ w i / u i :=
        (sub_le_self α₀ (Nat.cast_nonneg n)).trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hmul_le : (α₀ - (n : ℝ)) * u i ≤ w i := (le_div_iff₀ (hu_pos i)).mp hα_le
      dsimp only [ray]
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have habs : |ray n| = ray n := by
      ext i; exact abs_of_nonneg (hnn i)
    rw [Set.mem_ofPred_eq, isAVESolution_iff, habs]
    calc A *ᵥ ray n - ray n
        = (A - 1) *ᵥ ray n := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = (A - 1) *ᵥ w - (α₀ - (n : ℝ)) • ((A - 1) *ᵥ u) := by
          dsimp only [ray]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      _ = b := by rw [hw_eq, hu_ker, smul_zero, sub_zero]
  have hray_inj : Function.Injective ray := by
    intro m n hmn
    have hi₀ := congrFun hmn i₀
    dsimp only [ray] at hi₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi₀
    have hsub : (α₀ - (m : ℝ)) * u i₀ = (α₀ - (n : ℝ)) * u i₀ := by linarith
    have hα_eq : α₀ - (m : ℝ) = α₀ - (n : ℝ) := mul_right_cancel₀ (hu_pos i₀).ne' hsub
    exact Nat.cast_injective (R := ℝ) (by linarith)
  exact Set.infinite_of_injective_forall_mem hray_inj hray_mem

/-- When `A - 1` is a block-irreducible singular M-matrix with strictly positive left nullvector
`v` (`(Aᵀ - 1) *ᵥ v = 0`) and `v ⬝ᵥ b = 0`:
1. every solution of `A *ᵥ x - |x| = b` is entrywise nonnegative;
2. there exists a unique solution possessing at least one zero component; and
3. for every initial vector `x₀` with `diagSign x₀ ≠ 1`, the generalized Newton sequence is
   globally well-defined and terminates in at most `Fintype.card ι + 1` iterations at that unique
   boundary solution. -/
theorem nonneg_and_unique_zero_comp_and_gnmSeq_terminates_of_dotProduct_eq_zero
    {A : Matrix ι ι ℝ} (hirr : (A - 1).IsBlockIrreducible) (hsing : (A - 1).IsSingularMMatrix)
    {v b : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_ker : (Aᵀ - 1) *ᵥ v = 0)
    (hvb : v ⬝ᵥ b = 0) :
    (∀ x : ι → ℝ, IsAVESolution A b x → 0 ≤ x) ∧
      (∃! xStar : ι → ℝ, IsAVESolution A b xStar ∧ ∃ j : ι, xStar j = 0) ∧
      ∀ x₀ : ι → ℝ, diagSign x₀ ≠ 1 →
        IsGNMWellDefined A b x₀ ∧
          IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
          (∃ j : ι, gnmSeq A b x₀ (Fintype.card ι + 1) j = 0) ∧
          ∀ xStar : ι → ℝ, (IsAVESolution A b xStar ∧ ∃ j : ι, xStar j = 0) →
            gnmSeq A b x₀ (Fintype.card ι + 1) = xStar ∧
            (∀ m ≥ Fintype.card ι + 1, gnmSeq A b x₀ m = xStar) ∧
            Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨i₀⟩ := hirr.nonempty
  have hsol_nonneg : ∀ x : ι → ℝ, IsAVESolution A b x → 0 ≤ x := by
    intro x hx
    have hpair : v ⬝ᵥ (x - |x|) = 0 := by
      rw [dotProduct_sub_abs_of_isAVESolution hv_ker hx, hvb]
    intro j
    rw [Pi.zero_apply]
    by_contra hlt
    push Not at hlt
    have hneg_j : v j * (x j - |x j|) < 0 := by
      rw [abs_of_neg hlt]
      exact mul_neg_of_pos_of_neg (hv_pos j) (by linarith)
    have hsum_neg : ∑ i : ι, v i * (x i - |x i|) < 0 :=
      Finset.sum_neg'
        (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hv_pos i).le (sub_nonpos.mpr (le_abs_self _)))
        ⟨j, Finset.mem_univ j, hneg_j⟩
    change ∑ i : ι, v i * (x i - |x i|) = 0 at hpair
    linarith
  obtain ⟨u, hu_pos, _, hu_uniq⟩ :=
    exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix hirr hsing
  have huniq_zero : ∀ x₁ x₂ : ι → ℝ,
      (IsAVESolution A b x₁ ∧ ∃ j : ι, x₁ j = 0) →
      (IsAVESolution A b x₂ ∧ ∃ j : ι, x₂ j = 0) → x₁ = x₂ := by
    rintro x₁ x₂ ⟨hx₁, j₁, hj₁⟩ ⟨hx₂, j₂, hj₂⟩
    have hx₁_nn := hsol_nonneg x₁ hx₁
    have hx₂_nn := hsol_nonneg x₂ hx₂
    have hlin₁ : (A - 1) *ᵥ x₁ = b := by
      have habs₁ : |x₁| = x₁ := by ext i; exact abs_of_nonneg (hx₁_nn i)
      calc (A - 1) *ᵥ x₁ = A *ᵥ x₁ - x₁ := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = A *ᵥ x₁ - |x₁| := by rw [habs₁]
        _ = b := isAVESolution_iff.mp hx₁
    have hlin₂ : (A - 1) *ᵥ x₂ = b := by
      have habs₂ : |x₂| = x₂ := by ext i; exact abs_of_nonneg (hx₂_nn i)
      calc (A - 1) *ᵥ x₂ = A *ᵥ x₂ - x₂ := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = A *ᵥ x₂ - |x₂| := by rw [habs₂]
        _ = b := isAVESolution_iff.mp hx₂
    have hker_diff : (A - 1) *ᵥ (x₁ - x₂) = 0 := by
      rw [Matrix.mulVec_sub, hlin₁, hlin₂, sub_self]
    obtain ⟨c, hc⟩ := hu_uniq (x₁ - x₂) hker_diff
    have hc_nonpos : c ≤ 0 := by
      have h1 := congrFun hc j₁
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj₁, zero_sub] at h1
      have hnn₂ : (0 : ℝ) ≤ x₂ j₁ := hx₂_nn j₁
      have hmul_le : c * u j₁ ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_left hmul_le (hu_pos j₁)
    have hc_nonneg : 0 ≤ c := by
      have h2 := congrFun hc j₂
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj₂, sub_zero] at h2
      have hnn₁ : (0 : ℝ) ≤ x₁ j₂ := hx₁_nn j₂
      have hmul_ge : 0 ≤ c * u j₂ := by linarith
      exact nonneg_of_mul_nonneg_left hmul_ge (hu_pos j₂)
    have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc
  have hgnm : ∀ x₀ : ι → ℝ, diagSign x₀ ≠ 1 →
      IsGNMWellDefined A b x₀ ∧
        IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
        (∃ j : ι, gnmSeq A b x₀ (Fintype.card ι + 1) j = 0) ∧
        ∀ xStar : ι → ℝ, (IsAVESolution A b xStar ∧ ∃ j : ι, xStar j = 0) →
          gnmSeq A b x₀ (Fintype.card ι + 1) = xStar ∧
          (∀ m ≥ Fintype.card ι + 1, gnmSeq A b x₀ m = xStar) ∧
          Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds xStar) := by
    intro x₀ hx₀
    obtain ⟨hinv, hwd, hsol, hconst, htend⟩ :=
      gnmSeq_invariant_and_terminates_of_dotProduct_nonpos hirr hsing hv_pos hv_ker hvb.le hx₀
    set xEnd := gnmSeq A b x₀ (Fintype.card ι + 1)
    have hxEnd_nn := hsol_nonneg xEnd hsol
    obtain ⟨j₀, hj₀_le⟩ := diagSign_ne_one_iff.mp (hinv (Fintype.card ι + 1)).1
    have hj₀_zero : xEnd j₀ = 0 := le_antisymm hj₀_le (hxEnd_nn j₀)
    refine ⟨hwd, hsol, ⟨j₀, hj₀_zero⟩, fun xStar hxStar ↦ ?_⟩
    have heq : xEnd = xStar := huniq_zero xEnd xStar ⟨hsol, j₀, hj₀_zero⟩ hxStar
    exact ⟨heq, fun m hm ↦ (hconst m hm).trans heq, heq ▸ htend⟩
  have hx0_ne : diagSign (0 : ι → ℝ) ≠ 1 := diagSign_ne_one_iff.mpr ⟨i₀, le_rfl⟩
  obtain ⟨_, hsol0, hzero0, _⟩ := hgnm 0 hx0_ne
  refine ⟨hsol_nonneg, ⟨gnmSeq A b 0 (Fintype.card ι + 1), ⟨hsol0, hzero0⟩, fun y hy ↦
    huniq_zero y (gnmSeq A b 0 (Fintype.card ι + 1)) hy ⟨hsol0, hzero0⟩⟩, hgnm⟩

/-- When `A - 1` is a block-irreducible singular M-matrix and `A *ᵥ x - |x| = b` admits two
distinct solutions `x₁ ≠ x₂`, the solution set is infinite, every solution is entrywise
nonnegative, exactly one solution possesses at least one zero component, and starting from any
`x₀` with at least one nonpositive component (`∃ j, x₀ j ≤ 0`), the generalized Newton sequence is
globally well-defined and terminates at that unique boundary solution in at most
`Fintype.card ι + 1` iterations. -/
theorem infinite_and_unique_zero_comp_of_multiple_isAVESolution
    {A : Matrix ι ι ℝ} (hirr : (A - 1).IsBlockIrreducible) (hsing : (A - 1).IsSingularMMatrix)
    {b x₁ x₂ : ι → ℝ} (hne : x₁ ≠ x₂)
    (hx₁ : IsAVESolution A b x₁) (hx₂ : IsAVESolution A b x₂) :
    {x : ι → ℝ | IsAVESolution A b x}.Infinite ∧
      (∀ x : ι → ℝ, IsAVESolution A b x → 0 ≤ x) ∧
      (∃! xStar : ι → ℝ, IsAVESolution A b xStar ∧ ∃ j : ι, xStar j = 0) ∧
      ∀ x₀ : ι → ℝ, (∃ j : ι, x₀ j ≤ 0) →
        IsGNMWellDefined A b x₀ ∧
          IsAVESolution A b (gnmSeq A b x₀ (Fintype.card ι + 1)) ∧
          (∃ j : ι, gnmSeq A b x₀ (Fintype.card ι + 1) j = 0) ∧
          ∀ xStar : ι → ℝ, (IsAVESolution A b xStar ∧ ∃ j : ι, xStar j = 0) →
            gnmSeq A b x₀ (Fintype.card ι + 1) = xStar ∧
            (∀ m ≥ Fintype.card ι + 1, gnmSeq A b x₀ m = xStar) ∧
            Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds xStar) := by
  have hirrT : (A - 1)ᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
  have hsingT : (A - 1)ᵀ.IsSingularMMatrix := isSingularMMatrix_transpose_iff.mpr hsing
  obtain ⟨v, hv_pos, hv_kerT, _⟩ :=
    exists_pos_mulVec_eq_zero_unique_of_isSingularMMatrix hirrT hsingT
  have hv_ker : (Aᵀ - 1) *ᵥ v = 0 := by
    rwa [Matrix.transpose_sub, Matrix.transpose_one] at hv_kerT
  have hvb : v ⬝ᵥ b = 0 := by
    rcases lt_trichotomy (v ⬝ᵥ b) 0 with hneg | hzero | hpos
    · obtain ⟨_, _, huniq⟩ :=
        existsUnique_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_neg
          hirr hsing hv_pos hv_ker hneg
      exact absurd ((huniq x₁ hx₁).trans (huniq x₂ hx₂).symm) hne
    · exact hzero
    · exfalso
      exact not_exists_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_pos
        hv_pos hv_ker hpos ⟨x₁, hx₁⟩
  have hinf :=
    infinite_isAVESolution_of_sub_one_isSingularMMatrix_of_dotProduct_eq_zero
      hirr hsing hv_pos hv_ker hvb
  obtain ⟨hnn, huniq_zero, hgnm⟩ :=
    nonneg_and_unique_zero_comp_and_gnmSeq_terminates_of_dotProduct_eq_zero
      hirr hsing hv_pos hv_ker hvb
  exact ⟨hinf, hnn, huniq_zero, fun x₀ hx₀ ↦ hgnm x₀ (diagSign_ne_one_iff.mpr hx₀)⟩

end SolvabilityTrichotomyAndTheorem15

/-! ### 5. Non-symmetric `3 × 3` intended-domain joint non-vacuity witnesses -/

section Fin3Witnesses

private lemma isBlockIrreducible_fin3_of_cycle {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : M 0 1 ≠ 0) (h12 : M 1 2 ≠ 0) (h20 : M 2 0 ≠ 0) :
    M.IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff]
  refine ⟨inferInstance, fun hred ↦ ?_⟩
  obtain ⟨s, ⟨j₀, hj₀⟩, hs_ne, hzero⟩ := Matrix.isBlockReducible_iff.mp hred
  have hstep20 : (0 : Fin 3) ∈ s → (2 : Fin 3) ∈ s := fun h0 ↦ by
    by_contra h2; exact h20 (hzero 2 h2 0 h0)
  have hstep12 : (2 : Fin 3) ∈ s → (1 : Fin 3) ∈ s := fun h2 ↦ by
    by_contra h1; exact h12 (hzero 1 h1 2 h2)
  have hstep01 : (1 : Fin 3) ∈ s → (0 : Fin 3) ∈ s := fun h1 ↦ by
    by_contra h0; exact h01 (hzero 0 h0 1 h1)
  have hall : ∀ x : Fin 3, x ∈ s := by
    fin_cases j₀
    · intro x
      fin_cases x
      · exact hj₀
      · exact hstep12 (hstep20 hj₀)
      · exact hstep20 hj₀
    · intro x
      fin_cases x
      · exact hstep01 hj₀
      · exact hj₀
      · exact hstep20 (hstep01 hj₀)
    · intro x
      fin_cases x
      · exact hstep01 (hstep12 hj₀)
      · exact hstep12 hj₀
      · exact hj₀
  exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)

/-- Concrete non-symmetric `3 × 3` real matrix `A` satisfying `AssumptionA1 A`
(`(A - 1).IsNonsingularMMatrix`), `(A - 1).IsBlockIrreducible`, and `¬ A.IsSymm`. -/
theorem exists_fin3_nonsingularMMatrix_ave_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ A.IsSymm ∧ AssumptionA1 A ∧ (A - 1).IsNonsingularMMatrix ∧
        (A - 1).IsBlockIrreducible := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 0], ![0, 2, -1], ![-1, 0, 2]]
  let A : Matrix (Fin 3) (Fin 3) ℝ := M + 1
  have hsub : A - 1 = M := add_sub_cancel_right M 1
  have hnsymm : ¬ A.IsSymm := fun hsymm ↦ by
    have h01 : A 1 0 = A 0 1 := hsymm.apply 0 1
    simp [A, M] at h01
  have hMZ : M.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [M]
  have hMirr : M.IsBlockIrreducible :=
    isBlockIrreducible_fin3_of_cycle (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
  let u : Fin 3 → ℝ := ![1, 1, 1]
  have hu_pos : ∀ i : Fin 3, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hMu : M *ᵥ u = ![1, 1, 1] := by
    ext i
    fin_cases i <;> simp [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hMns : M.IsNonsingularMMatrix :=
    (isNonsingularMMatrix_iff_exists_pos_mulVec_nonneg_ne_zero hMZ hMirr).mpr
      ⟨u, hu_pos, hMu ▸ fun i ↦ (hu_pos i).le,
        hMu ▸ Function.ne_iff.mpr ⟨0, by norm_num⟩⟩
  refine ⟨A, hnsymm, ?_, hsub ▸ hMns, hsub ▸ hMirr⟩
  rw [assumptionA1_iff, hsub]
  exact hMns

/-- Concrete non-symmetric `3 × 3` real matrix `A`, positive left nullvector `v`, nonzero vectors
`bNeg` (`v ⬝ᵥ bNeg < 0`) and `bZero` (`v ⬝ᵥ bZero = 0`), and initial vector `x₀`
(`diagSign x₀ ≠ 1`) jointly satisfying all hypotheses of the block-irreducible singular M-matrix
theorems. -/
theorem exists_fin3_singularMMatrix_ave_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (v bNeg bZero x₀ : Fin 3 → ℝ),
      ¬ A.IsSymm ∧
        AssumptionA2 A ∧
        (A - 1).IsBlockIrreducible ∧
        (A - 1).IsSingularMMatrix ∧
        (∀ i : Fin 3, 0 < v i) ∧
        (Aᵀ - 1) *ᵥ v = 0 ∧
        bNeg ≠ 0 ∧ v ⬝ᵥ bNeg < 0 ∧
        bZero ≠ 0 ∧ v ⬝ᵥ bZero = 0 ∧
        diagSign x₀ ≠ 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![0, 1, -1], ![-1, 0, 1]]
  let A : Matrix (Fin 3) (Fin 3) ℝ := M + 1
  let v : Fin 3 → ℝ := ![1, 1, 1]
  let bNeg : Fin 3 → ℝ := ![-1, 0, 0]
  let bZero : Fin 3 → ℝ := ![1, -1, 0]
  let x₀ : Fin 3 → ℝ := ![-1, 0, 1]
  have hsub : A - 1 = M := add_sub_cancel_right M 1
  have hnsymm : ¬ A.IsSymm := fun hsymm ↦ by
    have h01 : A 1 0 = A 0 1 := hsymm.apply 0 1
    simp [A, M] at h01
  have hMZ : M.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [M]
  have hMirr : M.IsBlockIrreducible :=
    isBlockIrreducible_fin3_of_cycle (by norm_num [M]) (by norm_num [M]) (by norm_num [M])
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hMv : M *ᵥ v = 0 := by
    ext i
    fin_cases i <;> simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMsing : M.IsSingularMMatrix :=
    hMZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨v, hv_pos, hMv⟩
  have hATv : (Aᵀ - 1) *ᵥ v = 0 := by
    have hAT : Aᵀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) = Mᵀ := by
      rw [← Matrix.transpose_one, ← Matrix.transpose_sub, hsub]
    rw [hAT]
    ext i
    fin_cases i <;> simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hirrA : (A - 1).IsBlockIrreducible := hsub ▸ hMirr
  have hsingA : (A - 1).IsSingularMMatrix := hsub ▸ hMsing
  have hA2 : AssumptionA2 A :=
    assumptionA2_iff_sub_one_isBlockIrreducible_and_isSingularMMatrix.mpr ⟨hirrA, hsingA⟩
  have hbNeg_ne : bNeg ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [bNeg]⟩
  have hvbNeg : v ⬝ᵥ bNeg < 0 := by
    simp [v, bNeg, dotProduct, Fin.sum_univ_three]
  have hbZero_ne : bZero ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [bZero]⟩
  have hvbZero : v ⬝ᵥ bZero = 0 := by
    simp [v, bZero, dotProduct, Fin.sum_univ_three]
  have hx₀_ne : diagSign x₀ ≠ 1 :=
    diagSign_ne_one_iff.mpr ⟨0, by norm_num [x₀]⟩
  exact ⟨A, v, bNeg, bZero, x₀, hnsymm, hA2, hirrA, hsingA, hv_pos, hATv,
    hbNeg_ne, hvbNeg, hbZero_ne, hvbZero, hx₀_ne⟩

end Fin3Witnesses

end Papers.arxiv_2401_12407
