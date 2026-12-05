module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilse C. F. Ipsen, Arvind K. Saibaba,
   "Stable Rank and Intrinsic Dimension of Real and Complex Matrices", arXiv:2407.21594 (v2),
   https://arxiv.org/abs/2407.21594, DOI: https://doi.org/10.1137/24m1681537. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21594.Defs

import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2407_21594.SchattenAux
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# `p`-Stable Rank: Properties, Monotonicity, and Sum Inequalities

This module formalizes Section 5.2 and Section 5.3 of Ipsen and Saibaba (`arXiv:2407.21594v2`)
over an arbitrary `[RCLike 𝕜]` (covering both real and complex matrices):

1. **Norm relations, unification, special cases, invariance, Gram identities, and monotonicity**
   (Section 5.2): Schatten-to-operator norm identities and submultiplicative bounds in terms of
   `p`-stable ranks, specializations `pStableRank 2 A = stableRank A` and
   `pStableRank 1 A = intrinsicDimension A` (for positive semidefinite `A`), exact rank-equality
   examples (rank-one matrices, nonzero scalar multiples of unitary matrices, matrices with equal
   positive singular values, and orthogonal projectors), two-sided unitary invariance, Gram and
   square-root identities, monotonicity in the exponent `p` (both on `(0, ∞)` and on `[0, ∞]`),
   and the `p → 0⁺` limit equal to `A.rank`.
2. **Sum inequalities for the `p`th root of the `p`-stable rank** (Section 5.3): subadditivity of
   `(pStableRank p A) ^ (1 / p)` and `Real.sqrt (stableRank A)` for positive semidefinite
   matrices, two-sided unit-increment bounds under rank-one (or stable-rank-one) positive
   semidefinite perturbations, equality at `A = 0`, and the `2 × 2` asymptotic sharpness example.

## Main declarations

- **Section 5.2 (`p`-stable rank properties)**:
  - `Papers.«arxiv-2407.21594».schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm`,
    `Papers.«arxiv-2407.21594».schattenNorm_le_pStableRank_rpow_mul_l2_opNorm`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_le_pStableRank_rpow_mul_l2_opNorm`.
  - `Papers.«arxiv-2407.21594».pStableRank_two`,
    `Papers.«arxiv-2407.21594».pStableRank_one_of_posSemidef`.
  - `Papers.«arxiv-2407.21594».pStableRank_eq_rank_of_equal_pos_singularValues`,
    `Papers.«arxiv-2407.21594».pStableRank_eq_one_of_rank_eq_one`,
    `Papers.«arxiv-2407.21594».pStableRank_smul_unitary`,
    `Papers.«arxiv-2407.21594».pStableRank_of_isStarProjection`.
  - `Papers.«arxiv-2407.21594».pStableRank_unitary_mul_unitary`,
    `Papers.«arxiv-2407.21594».pStableRank_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».pStableRank_mul_conjTranspose_self`,
    `Papers.«arxiv-2407.21594».pStableRank_eq_pStableRank_two_mul_sqrt`.
  - `Papers.«arxiv-2407.21594».one_le_pStableRank`,
    `Papers.«arxiv-2407.21594».pStableRank_anti_left`,
    `Papers.«arxiv-2407.21594».pStableRank_le_rank`,
    `Papers.«arxiv-2407.21594».pStableRankENN_anti_left`,
    `Papers.«arxiv-2407.21594».tendsto_pStableRank_nhdsWithin_zero`.
- **Section 5.3 (Sum inequalities)**:
  - `Papers.«arxiv-2407.21594».pStableRank_add_rpow_le`,
    `Papers.«arxiv-2407.21594».sqrt_stableRank_add_le`,
    `Papers.«arxiv-2407.21594».one_le_pStableRank_add_rpow_of_posSemidef_rank_one`,
    `Papers.«arxiv-2407.21594».pStableRank_add_rpow_sub_le_one`,
    `Papers.«arxiv-2407.21594».pStableRank_add_rpow_bounds_of_rank_one`,
    `Papers.«arxiv-2407.21594».pStableRank_zero_add_rpow_eq_one`,
    `Papers.«arxiv-2407.21594».pStableRank_add_rank_one_example`,
    `Papers.«arxiv-2407.21594».tendsto_pStableRank_add_rank_one_example`,
    `Papers.«arxiv-2407.21594».sqrt_stableRank_add_sub_le_one`,
    `Papers.«arxiv-2407.21594».sqrt_stableRank_add_le_add_one`.

## Source correspondence

Corresponds to `arXiv:2407.21594v2` (Ipsen and Saibaba):
- Section 5.2 (`\label{s_pstable}`):
  - Schatten-to-operator norm relation and submultiplicative bound `\label{e_multp2p}`:
    `schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm`,
    `schattenNorm_le_pStableRank_rpow_mul_l2_opNorm`,
    `schattenNorm_mul_le_pStableRank_rpow_mul_l2_opNorm`.
  - Remark `\label{r_unify}`: `pStableRank_two`, `pStableRank_one_of_posSemidef`
    (the `p = ∞` identity `pStableRankENN_top_eq_one` is in `Defs.lean`).
  - Example (special cases with `sr_p(A) = rank(A)`):
    `pStableRank_eq_one_of_rank_eq_one`, `pStableRank_smul_unitary`,
    `pStableRank_eq_rank_of_equal_pos_singularValues`, `pStableRank_of_isStarProjection`.
  - Remark (unitary and scale invariance): `pStableRank_unitary_mul_unitary`
    (scale invariance is `pStableRank_smul_of_ne_zero` in `Defs.lean`).
  - Remark `\label{r_idsr}`: `pStableRank_conjTranspose_mul_self`,
    `pStableRank_mul_conjTranspose_self`, `pStableRank_eq_pStableRank_two_mul_sqrt`.
  - Remark (Relation between `p`-stable ranks): `one_le_pStableRank`, `pStableRank_anti_left`,
    `pStableRank_le_rank`, `pStableRankENN_anti_left`.
  - Remark (`p`-stable ranks for `0 ≤ p ≤ 1`): `tendsto_pStableRank_nhdsWithin_zero`.
- Section 5.3 (`\label{s_psum}`):
  - Theorem `\label{t_sr8}`: `pStableRank_add_rpow_le`.
  - Corollary `\label{c_sr8}`: `sqrt_stableRank_add_le`.
  - Theorem `\label{t_sr9}`: `one_le_pStableRank_add_rpow_of_posSemidef_rank_one`,
    `pStableRank_add_rpow_sub_le_one`, `pStableRank_add_rpow_bounds_of_rank_one`,
    `pStableRank_zero_add_rpow_eq_one`.
  - Example (asymptotic sharpness near `1` as `β → ∞`):
    `pStableRank_add_rank_one_example`, `tendsto_pStableRank_add_rank_one_example`.
  - Corollary (rank/stable-rank-one specialization for `p = 2`):
    `sqrt_stableRank_add_sub_le_one`, `sqrt_stableRank_add_le_add_one`.

## Formalization notes

In the Section 5.3 rank-one perturbation example (`sec5.tex:285`, `arXiv:2407.21594v2`), the
displayed sum of `A = diag(0, 1)` and `B = diag(β, 0)` prints the diagonal entries swapped as
`diag(1, β)`, whereas the actual sum is `diag(β, 1)`. Both matrices share the singular values
`{β, 1}` and therefore have the same `p`-stable rank `1 + 1 / β ^ p`; the theorem
`pStableRank_add_rank_one_example` verifies both `A + B = Matrix.of ![![β, 0], ![0, 1]]` and
`A + B ≠ Matrix.of ![![1, 0], ![0, β]]` for `β > 1`, together with the `p`-stable rank formula
and limit `1` as `β → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Filter Matrix Topology
open scoped ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

private lemma one_le_rank_of_ne_zero {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]
    {A : Matrix m n 𝕜} (hA : A ≠ 0) : 1 ≤ A.rank := by
  classical
  let : Fintype m := Fintype.ofFinite m
  have hne0 : A.rank ≠ 0 := fun hr0 ↦ by
    rw [A.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at hr0
    exact hA (toEuclideanLin.map_eq_zero_iff.mp hr0)
  omega

/-! ### Section 5.2: Basic Properties, Special Cases, Invariance, and Monotonicity -/

section PStableRankProperties

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Exact Schatten-to-operator norm identity in terms of the `p`-stable rank (`p > 0`):
`schattenNorm p A = (pStableRank p A) ^ (1 / p) * ‖A‖`. -/
theorem schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    schattenNorm p A = (pStableRank p A) ^ (1 / p) * ‖A‖ := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [schattenNorm_zero hp, pStableRank_zero hp,
      Real.zero_rpow (one_div_pos.mpr hp).ne', norm_zero, mul_zero]
  · rw [pStableRank_rpow_one_div hp A, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hA)]

/-- Schatten-to-operator norm inequality in terms of the `p`-stable rank (`p > 0`):
`schattenNorm p A ≤ (pStableRank p A) ^ (1 / p) * ‖A‖`. -/
theorem schattenNorm_le_pStableRank_rpow_mul_l2_opNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    schattenNorm p A ≤ (pStableRank p A) ^ (1 / p) * ‖A‖ :=
  (schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm hp A).le

/-- Submultiplicative Schatten `p`-norm bound in terms of `p`-stable ranks and Euclidean operator
norms (`p > 0`): `schattenNorm p (A * B)` is bounded by
`(min (pStableRank p A) (min (pStableRank p B) (pStableRank p (A * B)))) ^ (1 / p) * ‖A‖ * ‖B‖`. -/
theorem schattenNorm_mul_le_pStableRank_rpow_mul_l2_opNorm {k : Type*} [Fintype k] [DecidableEq k]
    {p : ℝ} (hp : 0 < p) (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    schattenNorm p (A * B) ≤
      (min (pStableRank p A) (min (pStableRank p B) (pStableRank p (A * B)))) ^ (1 / p) *
        ‖A‖ * ‖B‖ := by
  rcases le_total (pStableRank p A) (min (pStableRank p B) (pStableRank p (A * B))) with hA | hA
  · rw [min_eq_left hA]
    calc schattenNorm p (A * B)
        ≤ schattenNorm p A * ‖B‖ := schattenNorm_mul_le_mul_l2_opNorm hp A B
      _ = (pStableRank p A) ^ (1 / p) * ‖A‖ * ‖B‖ := by
          rw [schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm hp A]
  · rw [min_eq_right hA]
    rcases le_total (pStableRank p B) (pStableRank p (A * B)) with hB | hB
    · rw [min_eq_left hB]
      calc schattenNorm p (A * B)
          ≤ ‖A‖ * schattenNorm p B := schattenNorm_mul_le_l2_opNorm_mul hp A B
        _ = ‖A‖ * ((pStableRank p B) ^ (1 / p) * ‖B‖) := by
            rw [schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm hp B]
        _ = (pStableRank p B) ^ (1 / p) * ‖A‖ * ‖B‖ := by ring
    · rw [min_eq_right hB]
      calc schattenNorm p (A * B)
          = (pStableRank p (A * B)) ^ (1 / p) * ‖A * B‖ :=
            schattenNorm_eq_pStableRank_rpow_mul_l2_opNorm hp (A * B)
        _ ≤ (pStableRank p (A * B)) ^ (1 / p) * (‖A‖ * ‖B‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mul A B)
              (Real.rpow_nonneg (pStableRank_nonneg p (A * B)) _)
        _ = (pStableRank p (A * B)) ^ (1 / p) * ‖A‖ * ‖B‖ := by ring

/-- The `2`-stable rank coincides with the ordinary stable rank for every matrix `A`. -/
theorem pStableRank_two (A : Matrix m n 𝕜) : pStableRank 2 A = stableRank A := by
  rw [pStableRank_def, stableRank_eq_schattenNorm_two_sq_div, Real.rpow_two, Real.rpow_two]

/-- For a positive semidefinite matrix `A`, the `1`-stable rank coincides with the intrinsic
dimension `intrinsicDimension A`. -/
theorem pStableRank_one_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    pStableRank 1 A = intrinsicDimension A := by
  rw [pStableRank_def, intrinsicDimension_def, Real.rpow_one, Real.rpow_one,
    schattenNorm_one_eq_re_trace_of_posSemidef hA]

/-- If `A` has rank `r ≥ 1` and all its `r` positive singular values equal `σ > 0`, then
`pStableRank p A = A.rank` for every `p > 0`. -/
theorem pStableRank_eq_rank_of_equal_pos_singularValues {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜}
    (hr : 1 ≤ A.rank) {σ : ℝ} (hσ : 0 < σ)
    (hvals : ∀ i : Fin (Fintype.card n), (i : ℕ) < A.rank →
      A.toEuclideanLin.singularValues i = σ) :
    pStableRank p A = (A.rank : ℝ) := by
  have hA_ne : A ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hr_le : A.rank ≤ Fintype.card n := A.rank_le_card_width
  have hpos_card : 0 < Fintype.card n := lt_of_lt_of_le hr hr_le
  have h0_eq : ‖A‖ = σ := by
    have h0 : ‖A‖ = A.toEuclideanLin.singularValues 0 :=
      l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
    rw [h0]
    exact hvals ⟨0, hpos_card⟩ hr
  have hrank : A.rank = Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) :=
    A.rank_eq_finrank_range_toEuclideanLin
  rw [pStableRank_eq_sum_singularValues_div hp hA_ne, h0_eq]
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank
  have hsplit :
      ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i / σ) ^ p =
        ∑ i ∈ S, (A.toEuclideanLin.singularValues i / σ) ^ p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank)]
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ (i : ℕ) < A.rank),
            (A.toEuclideanLin.singularValues i / σ) ^ p = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) ≤ (i : ℕ) := by
        rw [← hrank]; exact not_lt.mp (Finset.mem_filter.mp hi).2
      rw [A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hge, zero_div,
        Real.zero_rpow hp.ne']
    rw [htail, add_zero]
  have hScard : S.card = A.rank := by
    have himg : S.image Fin.val = Finset.range A.rank := by
      ext k
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk hr_le⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Finset.card_range]
  rw [hsplit]
  calc ∑ i ∈ S, (A.toEuclideanLin.singularValues i / σ) ^ p
      = ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hvals i (Finset.mem_filter.mp hi).2, div_self hσ.ne', Real.one_rpow]
    _ = (S.card : ℝ) := by simp
    _ = (A.rank : ℝ) := by rw [hScard]

/-- Every rank-one matrix has `p`-stable rank equal to `1` for every `p > 0`. -/
theorem pStableRank_eq_one_of_rank_eq_one {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜}
    (hr : A.rank = 1) : pStableRank p A = 1 := by
  have hA_ne : A ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  have hr1 : 1 ≤ A.rank := by omega
  have h := pStableRank_eq_rank_of_equal_pos_singularValues hp hr1 hnorm_pos
    fun i hi ↦ by
      have hi0 : (i : ℕ) = 0 := by omega
      have h0 : ‖A‖ = A.toEuclideanLin.singularValues 0 :=
        l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
      rw [hi0, ← h0]
  simpa [hr] using h

/-- For `p > 0`, a nonzero scalar `α ≠ 0`, and a unitary matrix `U : unitaryGroup n 𝕜`,
`pStableRank p (α • U) = Fintype.card n` and `(α • U).rank = Fintype.card n`. -/
theorem pStableRank_smul_unitary {p : ℝ} (hp : 0 < p) {α : 𝕜} (hα : α ≠ 0)
    (U : unitaryGroup n 𝕜) :
    pStableRank p (α • (U : Matrix n n 𝕜)) = (Fintype.card n : ℝ) ∧
      (α • (U : Matrix n n 𝕜)).rank = Fintype.card n := by
  have hU_rank : (U : Matrix n n 𝕜).rank = Fintype.card n := by
    have hunit : IsUnit (U : Matrix n n 𝕜) :=
      isUnit_iff_exists_inv.mpr ⟨star (U : Matrix n n 𝕜), Unitary.mul_star_self_of_mem U.2⟩
    have hmul := Matrix.rank_mul_eq_right_of_isUnit_det (U : Matrix n n 𝕜) (1 : Matrix n n 𝕜)
      ((U : Matrix n n 𝕜).isUnit_iff_isUnit_det.mp hunit)
    rw [Matrix.mul_one] at hmul
    rw [hmul, Matrix.rank_one]
  have hrank : (α • (U : Matrix n n 𝕜)).rank = Fintype.card n := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors (U : Matrix n n 𝕜)
      (mem_nonZeroDivisors_of_ne_zero hα), hU_rank]
  refine ⟨?_, hrank⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · have hzero : α • (U : Matrix n n 𝕜) = 0 := Subsingleton.elim _ _
    simp [hzero, pStableRank_zero hp]
  · rw [pStableRank_smul_of_ne_zero hp hα]
    have hU_one : (U : Matrix n n 𝕜) = (U : Matrix n n 𝕜) * (1 : Matrix n n 𝕜) := by
      rw [Matrix.mul_one]
    have hvals : ∀ i : Fin (Fintype.card n), (i : ℕ) < (U : Matrix n n 𝕜).rank →
        (U : Matrix n n 𝕜).toEuclideanLin.singularValues i = 1 := fun i _ ↦ by
      rw [hU_one, singularValues_toEuclideanLin_unitary_mul, ← diagonal_one]
      have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun n 𝕜)
        (fun _ : n ↦ (1 : 𝕜)) (Fintype.equivFin n).symm
        (fun _ _ _ ↦ by simp) i
      simpa only [toEuclideanLin_eq_toLin_orthonormal, norm_one] using hdiag
    have hsr := pStableRank_eq_rank_of_equal_pos_singularValues hp
      (hU_rank ▸ Fintype.card_pos) zero_lt_one hvals
    rw [hU_rank] at hsr
    exact hsr

/-- For `p > 0` and an orthogonal projector (`IsStarProjection A`),
`pStableRank p A = schattenNorm p A ^ p` and `pStableRank p A = A.rank`. -/
theorem pStableRank_of_isStarProjection {p : ℝ} (hp : 0 < p) {A : Matrix n n 𝕜}
    (hA : IsStarProjection A) :
    pStableRank p A = schattenNorm p A ^ p ∧ pStableRank p A = (A.rank : ℝ) := by
  rcases eq_or_ne A 0 with rfl | hAne
  · simp [pStableRank_zero hp, schattenNorm_zero hp, Real.zero_rpow hp.ne']
  · have hpsd : A.PosSemidef := by
      have hfac : A = Aᴴ * A := by
        rw [← star_eq_conjTranspose, hA.isSelfAdjoint.star_eq, hA.isIdempotentElem.eq]
      rw [hfac]
      exact posSemidef_conjTranspose_mul_self A
    have hnorm : ‖A‖ = 1 := by
      have hle : ‖A‖ ≤ 1 := hA.norm_le
      have hsq : ‖A‖ * ‖A‖ = ‖A‖ := by
        rw [← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
          hA.isSelfAdjoint.star_eq, hA.isIdempotentElem.eq]
      have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
      nlinarith
    have hsr_eq : pStableRank p A = schattenNorm p A ^ p := by
      rw [pStableRank_def, hnorm, Real.one_rpow, div_one]
    refine ⟨hsr_eq, ?_⟩
    have hr_pos : 1 ≤ A.rank := one_le_rank_of_ne_zero hAne
    have hvals : ∀ i : Fin (Fintype.card n), (i : ℕ) < A.rank →
        A.toEuclideanLin.singularValues i = 1 := fun i hi ↦ by
      rw [singularValues_toEuclideanLin_of_posSemidef hpsd]
      have hspec_mem : hpsd.isHermitian.eigenvalues₀ i ∈ spectrum ℝ A := by
        rw [← hpsd.isHermitian.eigenvalues_apply_equivOfCardEq]
        exact hpsd.isHermitian.eigenvalues_mem_spectrum_real _
      have hsub : hpsd.isHermitian.eigenvalues₀ i = 0 ∨ hpsd.isHermitian.eigenvalues₀ i = 1 := by
        have h01 := (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hA).1 hspec_mem
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h01
      have hpos_eig : 0 < hpsd.isHermitian.eigenvalues₀ i := by
        have hne : A.toEuclideanLin.singularValues i ≠ 0 := by
          intro h0
          have hge := A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mp h0
          rw [← A.rank_eq_finrank_range_toEuclideanLin] at hge
          omega
        rw [singularValues_toEuclideanLin_of_posSemidef hpsd] at hne
        exact (hpsd.eigenvalues₀_nonneg i).lt_of_ne' hne
      rcases hsub with h0 | h1
      · linarith
      · exact h1
    exact pStableRank_eq_rank_of_equal_pos_singularValues hp hr_pos zero_lt_one hvals

/-- Two-sided unitary invariance of the `p`-stable rank: for unitary matrices `U` and `V`,
`pStableRank p (U * A * V) = pStableRank p A`. -/
theorem pStableRank_unitary_mul_unitary [DecidableEq m] (p : ℝ) (U : unitaryGroup m 𝕜)
    (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    pStableRank p ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) = pStableRank p A := by
  rw [pStableRank_def, pStableRank_def, schattenNorm_mul_unitary, schattenNorm_unitary_mul]
  have hnorm : ‖(U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)‖ = ‖A‖ := by
    have hV : (V : Matrix n n 𝕜) = (star (V : Matrix n n 𝕜))ᴴ := by
      rw [← star_eq_conjTranspose, star_star]
    have hU_iso : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := by
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem U.2
    have hV_iso : (star (V : Matrix n n 𝕜))ᴴ * star (V : Matrix n n 𝕜) = 1 := by
      rw [← star_eq_conjTranspose, star_star]
      exact Unitary.mul_star_self_of_mem V.2
    rw [hV, l2_opNorm_mul_conjTranspose_of_conjTranspose_mul_self hV_iso,
      l2_opNorm_mul_left_of_conjTranspose_mul_self hU_iso]
  rw [hnorm]

/-- Source Gram identity for the `p`-stable rank (`p > 0`):
`pStableRank p (Aᴴ * A) = pStableRank (2 * p) A`. -/
theorem pStableRank_conjTranspose_mul_self {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    pStableRank p (Aᴴ * A) = pStableRank (2 * p) A := by
  rw [pStableRank_def, pStableRank_def, schattenNorm_conjTranspose_mul_self hp A,
    l2_opNorm_conjTranspose_mul_self, ← sq,
    ← Real.rpow_natCast (schattenNorm (2 * p) A) 2,
    ← Real.rpow_mul (schattenNorm_nonneg (2 * p) A),
    ← Real.rpow_natCast ‖A‖ 2, ← Real.rpow_mul (norm_nonneg A)]
  norm_num

/-- Target Gram identity for the `p`-stable rank (`p > 0`):
`pStableRank p (A * Aᴴ) = pStableRank (2 * p) A`. -/
theorem pStableRank_mul_conjTranspose_self [DecidableEq m] {p : ℝ} (hp : 0 < p)
    (A : Matrix m n 𝕜) :
    pStableRank p (A * Aᴴ) = pStableRank (2 * p) A := by
  have h := pStableRank_conjTranspose_mul_self hp Aᴴ
  rw [conjTranspose_conjTranspose, pStableRank_conjTranspose (by positivity) A] at h
  exact h

/-- For a positive semidefinite matrix `A` and `p > 0`,
`pStableRank p A = pStableRank (2 * p) (CFC.sqrt A)`. -/
theorem pStableRank_eq_pStableRank_two_mul_sqrt {p : ℝ} (hp : 0 < p)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    pStableRank p A = pStableRank (2 * p) (CFC.sqrt A) := by
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hfac : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [hsqrt_herm.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  conv_lhs => rw [← hfac]
  exact pStableRank_conjTranspose_mul_self hp (CFC.sqrt A)

/-- Every nonzero matrix has `p`-stable rank at least `1` for every `p > 0`. -/
theorem one_le_pStableRank {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    1 ≤ pStableRank p A := by
  rw [pStableRank_def]
  have hpos : 0 < ‖A‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hA) p
  exact (one_le_div hpos).mpr
    (Real.rpow_le_rpow (norm_nonneg A) (l2_opNorm_le_schattenNorm hp A) hp.le)

/-- Antitonicity of the `p`-stable rank in the exponent: if `0 < q ≤ p`, then
`pStableRank p A ≤ pStableRank q A`. -/
theorem pStableRank_anti_left {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) (A : Matrix m n 𝕜) :
    pStableRank p A ≤ pStableRank q A := by
  have hp : 0 < p := hq.trans_le hqp
  rcases eq_or_ne A 0 with rfl | hA
  · rw [pStableRank_zero hp, pStableRank_zero hq]
  · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    rw [pStableRank_eq_sum_singularValues_div hp hA, pStableRank_eq_sum_singularValues_div hq hA]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hσ_nonneg : 0 ≤ A.toEuclideanLin.singularValues i :=
      A.toEuclideanLin.singularValues_nonneg i
    have hσ_le : A.toEuclideanLin.singularValues i ≤ ‖A‖ := by
      have h0 : ‖A‖ = A.toEuclideanLin.singularValues 0 :=
        l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
      rw [h0]
      exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)
    rcases eq_or_lt_of_le hσ_nonneg with h0 | hσ_pos
    · rw [← h0, zero_div, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge (div_pos hσ_pos hnorm_pos)
        ((div_le_one hnorm_pos).mpr hσ_le) hqp

/-- The `p`-stable rank is bounded above by the matrix rank for every `p > 0`. -/
theorem pStableRank_le_rank {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    pStableRank p A ≤ (A.rank : ℝ) := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [pStableRank_zero hp]; simp
  · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hle := schattenNorm_le_rank_rpow_mul_l2_opNorm hp A
    have hpow := Real.rpow_le_rpow (schattenNorm_nonneg p A) hle hp.le
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg A),
      ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    rw [pStableRank_def]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hnorm_pos p)).mpr hpow

/-- Antitonicity of the extended `p`-stable rank across the full range `[0, ∞]`:
if `q ≤ p` in `ℝ≥0∞`, then `pStableRankENN p A ≤ pStableRankENN q A`. -/
theorem pStableRankENN_anti_left {q p : ℝ≥0∞} (hqp : q ≤ p) (A : Matrix m n 𝕜) :
    pStableRankENN p A ≤ pStableRankENN q A := by
  rcases eq_or_ne A 0 with rfl | hA
  · by_cases hq0 : q = 0
    · subst hq0
      by_cases hp0 : p = 0
      · subst hp0; exact le_rfl
      · rw [pStableRankENN_zero_matrix (pos_iff_ne_zero.mpr hp0), pStableRankENN_zero_exp]
        simp
    · have hq_pos : 0 < q := pos_iff_ne_zero.mpr hq0
      have hp_pos : 0 < p := hq_pos.trans_le hqp
      rw [pStableRankENN_zero_matrix hp_pos, pStableRankENN_zero_matrix hq_pos]
  · by_cases hq0 : q = 0
    · subst hq0
      rw [pStableRankENN_zero_exp]
      by_cases hp0 : p = 0
      · subst hp0; rw [pStableRankENN_zero_exp]
      · by_cases hptop : p = ⊤
        · subst hptop
          rw [pStableRankENN_top_eq_one hA]
          exact_mod_cast one_le_rank_of_ne_zero hA
        · rw [pStableRankENN_def, ite_eq_right hp0, ite_eq_right hptop]
          exact pStableRank_le_rank (ENNReal.toReal_pos hp0 hptop) A
    · by_cases hqtop : q = ⊤
      · subst hqtop
        have hptop : p = ⊤ := top_unique hqp
        subst hptop
        exact le_rfl
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
        have hq_eq : pStableRankENN q A = pStableRank q.toReal A := by
          rw [pStableRankENN_def, ite_eq_right hq0, ite_eq_right hqtop]
        rw [hq_eq]
        by_cases hptop : p = ⊤
        · subst hptop
          rw [pStableRankENN_top_eq_one hA]
          exact one_le_pStableRank hq_pos hA
        · have hp0 : p ≠ 0 := (pos_iff_ne_zero.mpr hq0 |>.trans_le hqp).ne'
          rw [pStableRankENN_def, ite_eq_right hp0, ite_eq_right hptop]
          exact pStableRank_anti_left hq_pos (ENNReal.toReal_mono hptop hqp) A

/-- As `p → 0⁺`, `pStableRank p A` converges to `A.rank`. -/
theorem tendsto_pStableRank_nhdsWithin_zero (A : Matrix m n 𝕜) :
    Tendsto (fun p : ℝ ↦ pStableRank p A) (𝓝[>] (0 : ℝ)) (𝓝 (A.rank : ℝ)) := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [Matrix.rank_zero, Nat.cast_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (pStableRank_zero hp).symm
  · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hrank : A.rank = Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) :=
      A.rank_eq_finrank_range_toEuclideanLin
    have hr_le : A.rank ≤ Fintype.card n := A.rank_le_card_width
    let S : Finset (Fin (Fintype.card n)) :=
      Finset.univ.filter fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank
    have hScard : S.card = A.rank := by
      have himg : S.image Fin.val = Finset.range A.rank := by
        ext k
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk hr_le⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Finset.card_range]
    have hlim : Tendsto (fun p : ℝ ↦ ∑ i ∈ S, (A.toEuclideanLin.singularValues i / ‖A‖) ^ p)
        (𝓝[>] (0 : ℝ)) (𝓝 (A.rank : ℝ)) := by
      have htarget : (A.rank : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp [hScard]
      rw [htarget]
      have hterm : ∀ i ∈ S,
          Tendsto (fun p : ℝ ↦ (A.toEuclideanLin.singularValues i / ‖A‖) ^ p)
            (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := fun i hi ↦ by
        have hi_lt : (i : ℕ) < Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) := by
          rw [← hrank]; exact (Finset.mem_filter.mp hi).2
        have hσ_ne : A.toEuclideanLin.singularValues i ≠ 0 := by
          intro h0
          have hge := A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mp h0
          omega
        have hcont : Tendsto (fun p : ℝ ↦ (A.toEuclideanLin.singularValues i / ‖A‖) ^ p)
            (𝓝[>] (0 : ℝ)) (𝓝 (((A.toEuclideanLin.singularValues i / ‖A‖) ^ (0 : ℝ)))) :=
          (Real.continuousAt_const_rpow (b := (0 : ℝ))
            (div_ne_zero hσ_ne hnorm_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [Real.rpow_zero] using hcont
      have hsum : ∀ (T : Finset (Fin (Fintype.card n))),
          (∀ i ∈ T, Tendsto (fun p : ℝ ↦ (A.toEuclideanLin.singularValues i / ‖A‖) ^ p)
            (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))) →
          Tendsto (fun p : ℝ ↦ ∑ i ∈ T, (A.toEuclideanLin.singularValues i / ‖A‖) ^ p)
            (𝓝[>] (0 : ℝ)) (𝓝 (∑ _i ∈ T, (1 : ℝ))) := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp
        | cons a s ha ih =>
          intro h
          simp only [Finset.sum_cons]
          exact (h a (Finset.mem_cons_self a s)).add
            (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
      exact hsum S hterm
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [pStableRank_eq_sum_singularValues_div hp hA]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card n) ↦ (i : ℕ) < A.rank)]
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ (i : ℕ) < A.rank),
            (A.toEuclideanLin.singularValues i / ‖A‖) ^ p = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) ≤ (i : ℕ) := by
        rw [← hrank]; exact not_lt.mp (Finset.mem_filter.mp hi).2
      rw [A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hge, zero_div,
        Real.zero_rpow hp.ne']
    rw [htail, add_zero]

end PStableRankProperties

/-! ### Section 5.3: Sum Inequalities for the `p`th Root of the `p`-Stable Rank -/

section PStableRankSum

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Subadditivity of the `p`th root of the `p`-stable rank for positive semidefinite matrices**:
for `1 ≤ p` and positive semidefinite matrices `A, B`,
`(pStableRank p (A + B)) ^ (1 / p) ≤ (pStableRank p A) ^ (1 / p) + (pStableRank p B) ^ (1 / p)`. -/
theorem pStableRank_add_rpow_le {p : ℝ} (hp : 1 ≤ p) {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (pStableRank p (A + B)) ^ (1 / p) ≤
      (pStableRank p A) ^ (1 / p) + (pStableRank p B) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [pStableRank_rpow_one_div hp0, pStableRank_rpow_one_div hp0, pStableRank_rpow_one_div hp0]
  rcases eq_or_ne (A + B) 0 with hAB0 | hABne
  · rw [hAB0, schattenNorm_zero hp0, zero_div]
    exact add_nonneg (div_nonneg (schattenNorm_nonneg p A) (norm_nonneg A))
      (div_nonneg (schattenNorm_nonneg p B) (norm_nonneg B))
  · have hAB_pos : 0 < ‖A + B‖ := norm_pos_iff.mpr hABne
    have hA_le : schattenNorm p A / ‖A + B‖ ≤ schattenNorm p A / ‖A‖ := by
      rcases eq_or_ne A 0 with rfl | hAne
      · simp [schattenNorm_zero hp0]
      · exact div_le_div_of_nonneg_left (schattenNorm_nonneg p A) (norm_pos_iff.mpr hAne)
          (l2_opNorm_le_add_right_of_posSemidef hA hB)
    have hB_le : schattenNorm p B / ‖A + B‖ ≤ schattenNorm p B / ‖B‖ := by
      rcases eq_or_ne B 0 with rfl | hBne
      · simp [schattenNorm_zero hp0]
      · exact div_le_div_of_nonneg_left (schattenNorm_nonneg p B) (norm_pos_iff.mpr hBne)
          (l2_opNorm_le_add_left_of_posSemidef hA hB)
    calc schattenNorm p (A + B) / ‖A + B‖
        ≤ (schattenNorm p A + schattenNorm p B) / ‖A + B‖ :=
          div_le_div_of_nonneg_right (schattenNorm_add_le hp A B) hAB_pos.le
      _ = schattenNorm p A / ‖A + B‖ + schattenNorm p B / ‖A + B‖ := add_div _ _ _
      _ ≤ schattenNorm p A / ‖A‖ + schattenNorm p B / ‖B‖ := add_le_add hA_le hB_le

/-- **Subadditivity of the square root of the stable rank for positive semidefinite matrices**:
for positive semidefinite matrices `A, B`,
`Real.sqrt (stableRank (A + B)) ≤ Real.sqrt (stableRank A) + Real.sqrt (stableRank B)`. -/
theorem sqrt_stableRank_add_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Real.sqrt (stableRank (A + B)) ≤ Real.sqrt (stableRank A) + Real.sqrt (stableRank B) := by
  have h := pStableRank_add_rpow_le (p := 2) (by norm_num) hA hB
  simp only [pStableRank_two, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Lower bound of `1` for the `p`th root of the `p`-stable rank of `A + B` when `A, B` are
positive semidefinite and `B.rank = 1` (`p > 0`). -/
theorem one_le_pStableRank_add_rpow_of_posSemidef_rank_one {p : ℝ} (hp : 0 < p)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (hBrank : B.rank = 1) :
    1 ≤ (pStableRank p (A + B)) ^ (1 / p) := by
  have hAB_ne : A + B ≠ 0 := by
    intro h0
    have htr : RCLike.re A.trace + RCLike.re B.trace = 0 := by
      have := congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) h0
      simpa only [trace_add, map_add, trace_zero, map_zero] using this
    have hAtr : 0 ≤ RCLike.re A.trace := re_trace_nonneg_of_posSemidef hA
    have hBtr : 0 ≤ RCLike.re B.trace := re_trace_nonneg_of_posSemidef hB
    have hB0 : B = 0 := (re_trace_eq_zero_iff_of_posSemidef hB).mp (by linarith)
    simp [hB0] at hBrank
  exact Real.one_le_rpow (one_le_pStableRank hp hAB_ne) (one_div_pos.mpr hp).le

/-- **Rank-one positive semidefinite increment bound for the `p`th root of the `p`-stable rank**:
for `1 ≤ p` and positive semidefinite matrices `A, B` with `B.rank = 1`,
`(pStableRank p (A + B)) ^ (1 / p) - (pStableRank p A) ^ (1 / p) ≤ 1`. -/
theorem pStableRank_add_rpow_sub_le_one {p : ℝ} (hp : 1 ≤ p) {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBrank : B.rank = 1) :
    (pStableRank p (A + B)) ^ (1 / p) - (pStableRank p A) ^ (1 / p) ≤ 1 := by
  have hsub := pStableRank_add_rpow_le hp hA hB
  have hB1 : pStableRank p B = 1 :=
    pStableRank_eq_one_of_rank_eq_one (zero_lt_one.trans_le hp) hBrank
  rw [hB1, Real.one_rpow] at hsub
  linarith

/-- **Two-sided rank-one positive semidefinite bounds for the `p`th root of the `p`-stable rank**:
for `1 ≤ p` and positive semidefinite matrices `A, B` with `B.rank = 1`,
`1 ≤ (pStableRank p (A + B)) ^ (1 / p) ≤ 1 + (pStableRank p A) ^ (1 / p)`. -/
theorem pStableRank_add_rpow_bounds_of_rank_one {p : ℝ} (hp : 1 ≤ p) {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBrank : B.rank = 1) :
    1 ≤ (pStableRank p (A + B)) ^ (1 / p) ∧
      (pStableRank p (A + B)) ^ (1 / p) ≤ 1 + (pStableRank p A) ^ (1 / p) :=
  ⟨one_le_pStableRank_add_rpow_of_posSemidef_rank_one (zero_lt_one.trans_le hp) hA hB hBrank,
    by linarith [pStableRank_add_rpow_sub_le_one hp hA hB hBrank]⟩

/-- When `A = 0` and `B.rank = 1`, both the lower and upper bounds in the rank-one perturbation
inequality hold with equality for every `p > 0`. -/
theorem pStableRank_zero_add_rpow_eq_one {p : ℝ} (hp : 0 < p) {B : Matrix n n 𝕜}
    (hBrank : B.rank = 1) :
    (pStableRank p (0 + B)) ^ (1 / p) = 1 ∧
      (pStableRank p (0 + B)) ^ (1 / p) =
        1 + (pStableRank p (0 : Matrix n n 𝕜)) ^ (1 / p) := by
  rw [zero_add, pStableRank_eq_one_of_rank_eq_one hp hBrank, Real.one_rpow,
    pStableRank_zero hp, Real.zero_rpow (one_div_pos.mpr hp).ne', add_zero]
  exact ⟨rfl, rfl⟩

/-- Explicit `2 × 2` real example showing that for nonzero positive semidefinite `A` and
rank-one positive semidefinite `B`, `pStableRank p (A + B) = 1 + 1 / β ^ p` approaches `1` as
`β → ∞`. Also witnesses that the actual sum `A + B` is `diag(β, 1)` rather than `diag(1, β)`
for `β > 1`. -/
theorem pStableRank_add_rank_one_example {p β : ℝ} (hp : 0 < p) (hβ : 1 < β) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![β, 0], ![0, 0]]
    A.PosSemidef ∧ B.PosSemidef ∧ B.rank = 1 ∧ pStableRank p B = 1 ∧
      A + B = Matrix.of ![![β, 0], ![0, 1]] ∧
      A + B ≠ Matrix.of ![![1, 0], ![0, β]] ∧
      pStableRank p (A + B) = 1 + 1 / β ^ p := by
  intro A B
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hA_diag : A = diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_diag : B = diagonal ![β, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hAB_eq : A + B = Matrix.of ![![β, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hAB_diag : A + B = diagonal ![β, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hA_psd : A.PosSemidef := by
    rw [hA_diag, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hB_psd : B.PosSemidef := by
    rw [hB_diag, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hβpos.le]
  have hB_rank : B.rank = 1 := by
    classical
    rw [hB_diag, Matrix.rank_diagonal]
    have hcard :
        Fintype.card {i : Fin 2 // (![β, (0 : ℝ)] : Fin 2 → ℝ) i ≠ 0} =
          (Finset.univ.filter fun i : Fin 2 ↦ (![β, (0 : ℝ)] : Fin 2 → ℝ) i ≠ 0).card :=
      Fintype.card_subtype _
    rw [hcard]
    have hfilt :
        Finset.univ.filter (fun i : Fin 2 ↦ (![β, (0 : ℝ)] : Fin 2 → ℝ) i ≠ 0) = {0} := by
      ext i
      fin_cases i <;> simp [hβpos.ne']
    rw [hfilt, Finset.card_singleton]
  have hB_sr : pStableRank p B = 1 := pStableRank_eq_one_of_rank_eq_one hp hB_rank
  have hAB_ne : A + B ≠ Matrix.of ![![1, 0], ![0, β]] := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [A, B, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, zero_add] at h00
    linarith
  have hAB_sr : pStableRank p (A + B) = 1 + 1 / β ^ p := by
    have hnorm : ‖A + B‖ = β := by
      rw [hAB_diag, l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hβpos.le]
        intro i
        fin_cases i <;> simp [abs_of_pos hβpos, hβ.le]
      · simpa only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos hβpos] using
          norm_le_pi_norm (![β, (1 : ℝ)] : Fin 2 → ℝ) 0
    have hsch : schattenNorm p (A + B) ^ p = β ^ p + 1 := by
      rw [hAB_diag, schattenNorm_diagonal, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        abs_of_pos hβpos, abs_one, Real.one_rpow]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [pStableRank_def, hsch, hnorm, add_div,
      div_self (Real.rpow_pos_of_pos hβpos p).ne']
  exact ⟨hA_psd, hB_psd, hB_rank, hB_sr, hAB_eq, hAB_ne, hAB_sr⟩

/-- In the rank-one perturbation example, `pStableRank p (A + B) → 1` as `β → ∞` for every
`p > 0`. -/
theorem tendsto_pStableRank_add_rank_one_example {p : ℝ} (hp : 0 < p) :
    Tendsto (fun β : ℝ ↦
      pStableRank p (Matrix.of ![![(0 : ℝ), 0], ![0, 1]] +
        Matrix.of ![![β, 0], ![0, 0]])) atTop (𝓝 1) := by
  have hlim : Tendsto (fun β : ℝ ↦ (1 : ℝ) + 1 / β ^ p) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
  exact (pStableRank_add_rank_one_example hp hβ).2.2.2.2.2.2.symm

/-- **Stable-rank-one positive semidefinite increment bound for the square root of the stable
rank**: for positive semidefinite matrices `A, B` with `stableRank B = 1`,
`Real.sqrt (stableRank (A + B)) - Real.sqrt (stableRank A) ≤ 1`. -/
theorem sqrt_stableRank_add_sub_le_one {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBsr : stableRank B = 1) :
    Real.sqrt (stableRank (A + B)) - Real.sqrt (stableRank A) ≤ 1 := by
  have hsub := sqrt_stableRank_add_le hA hB
  rw [hBsr, Real.sqrt_one] at hsub
  linarith

/-- **Stable-rank-one positive semidefinite upper bound for the square root of the stable rank**:
for positive semidefinite matrices `A, B` with `stableRank B = 1`,
`Real.sqrt (stableRank (A + B)) ≤ Real.sqrt (stableRank A) + 1`. -/
theorem sqrt_stableRank_add_le_add_one {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBsr : stableRank B = 1) :
    Real.sqrt (stableRank (A + B)) ≤ Real.sqrt (stableRank A) + 1 := by
  linarith [sqrt_stableRank_add_sub_le_one hA hB hBsr]

end PStableRankSum

end Papers.arxiv_2407_21594
