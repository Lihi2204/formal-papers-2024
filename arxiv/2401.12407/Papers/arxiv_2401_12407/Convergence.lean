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

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2401_12407.Preliminaries

import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Convergence and Finite Termination of the Generalized Newton Method

This module formalizes Section 3 of Chun-Hua Guo, *Comments on finite termination of the
generalized Newton method for absolute value equations* (`arXiv:2401.12407v1`) in Lean with
standard axioms:

1. **Finite-termination criteria**: sufficiency of sign stabilization on nonzero coordinates of
   `x^{i+1}` for exact AVE solvability (`isAVESolution_gnmSeq_succ_of_diagSign_eq`), illustrated
   on a `2 × 2` system where `D(x^1) ≠ D(x^0)` (`example1_gnm_terminates_step_one`); one-step
   capture of any AVE solution `x*` once `D(x^i)` matches `D(x*)` on nonzero coordinates of `x*`
   (`gnmSeq_succ_eq_of_isAVESolution_of_diagSign_eq`); iterate stabilization after reaching a
   solution (`gnmSeq_eq_of_ge_of_isAVESolution`); and automatic finite termination of every
   convergent generalized Newton sequence (`isAVESolution_and_eventually_eq_of_tendsto_gnmSeq`).
2. **Global convergence under operator-norm and spectral-radius bounds**: unique solvability of
   the AVE when `‖A⁻¹‖ < 1` in the Euclidean operator norm
   (`existsUnique_isAVESolution_of_l2_opNorm_inv_lt_one`) and global linear convergence with
   finite termination when `‖A⁻¹‖ < 1 / 3` (`gnmSeq_converges_of_l2_opNorm_inv_lt_one_third`);
   unique solvability when `Matrix.perronRoot A⁻¹.entrywiseAbs < 1`
   (`existsUnique_isAVESolution_of_perronRoot_entrywiseAbs_inv_lt_one`) and global convergence with
   finite termination when `Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3`
   (`gnmSeq_converges_of_perronRoot_entrywiseAbs_inv_lt_one_third`).
3. **Separation between `‖A⁻¹‖` and `Matrix.perronRoot A⁻¹.entrywiseAbs`, and non-vacuity**:
   the `n × n` unit upper-triangular matrix with `-1` above the diagonal (`example2Matrix`), whose
   inverse has nonnegative entries with spectral radius `1`
   (`perronRoot_entrywiseAbs_inv_example2Matrix`) while its Euclidean operator norm exceeds
   `2 ^ (n - 2)` (`l2_opNorm_inv_example2Matrix_gt`), together with a concrete non-diagonal
   `3 × 3` matrix jointly satisfying both `< 1 / 3` convergence hypotheses
   (`exists_fin3_convergence_witness`).

## Main declarations

* `Papers.arxiv_2401_12407.isAVESolution_gnmSeq_succ_of_diagSign_eq`
* `Papers.arxiv_2401_12407.example1Matrix`, `Papers.arxiv_2401_12407.example1Vec`,
  `Papers.arxiv_2401_12407.example1Init`,
  `Papers.arxiv_2401_12407.example1_gnm_terminates_step_one`
* `Papers.arxiv_2401_12407.gnmSeq_succ_eq_of_isAVESolution_of_diagSign_eq`,
  `Papers.arxiv_2401_12407.gnmSeq_eq_of_ge_of_isAVESolution`
* `Papers.arxiv_2401_12407.isAVESolution_and_eventually_eq_of_tendsto_gnmSeq`
* `Papers.arxiv_2401_12407.existsUnique_isAVESolution_of_l2_opNorm_inv_lt_one`,
  `Papers.arxiv_2401_12407.gnmSeq_converges_of_l2_opNorm_inv_lt_one_third`
* `Papers.arxiv_2401_12407.existsUnique_isAVESolution_of_perronRoot_entrywiseAbs_inv_lt_one`,
  `Papers.arxiv_2401_12407.gnmSeq_converges_of_perronRoot_entrywiseAbs_inv_lt_one_third`
* `Papers.arxiv_2401_12407.example2Matrix`, `Papers.arxiv_2401_12407.example2MatrixInv`,
  `Papers.arxiv_2401_12407.example2Matrix_mul_example2MatrixInv`,
  `Papers.arxiv_2401_12407.isUnit_example2Matrix`,
  `Papers.arxiv_2401_12407.inv_example2Matrix`,
  `Papers.arxiv_2401_12407.perronRoot_entrywiseAbs_inv_example2Matrix`,
  `Papers.arxiv_2401_12407.l2_opNorm_inv_example2Matrix_gt`
* `Papers.arxiv_2401_12407.exists_fin3_convergence_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12407v1`), Section 3
(`\label{sec3}`, lines 165–329):
* Proposition 7: `isAVESolution_gnmSeq_succ_of_diagSign_eq`.
* Example 1: `example1Matrix`, `example1Vec`, `example1Init`,
  `example1_gnm_terminates_step_one`.
* Proposition 8 and fixed-point stabilization:
  `gnmSeq_succ_eq_of_isAVESolution_of_diagSign_eq`, `gnmSeq_eq_of_ge_of_isAVESolution`.
* Corollary 9: `isAVESolution_and_eventually_eq_of_tendsto_gnmSeq`.
* Theorem 10 and unique solvability under `‖A⁻¹‖ < 1`:
  `existsUnique_isAVESolution_of_l2_opNorm_inv_lt_one`,
  `gnmSeq_converges_of_l2_opNorm_inv_lt_one_third`.
* Theorem 11 and unique solvability under `Matrix.perronRoot A⁻¹.entrywiseAbs < 1`:
  `existsUnique_isAVESolution_of_perronRoot_entrywiseAbs_inv_lt_one`,
  `gnmSeq_converges_of_perronRoot_entrywiseAbs_inv_lt_one_third`.
* Example 2: `example2Matrix`, `example2MatrixInv`, `example2Matrix_mul_example2MatrixInv`,
  `isUnit_example2Matrix`, `inv_example2Matrix`, `perronRoot_entrywiseAbs_inv_example2Matrix`,
  `l2_opNorm_inv_example2Matrix_gt`.
* Joint intended-domain non-vacuity witness: `exists_fin3_convergence_witness`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Matrix Topology NNReal

namespace Papers.arxiv_2401_12407

/-! ### 1. Sign stabilization and finite termination of the generalized Newton method -/

/-- If the generalized Newton iterates up to `i + 1` are well-defined and the diagonal sign
entries of `gnmSeq A b x₀ (i + 1)` agree with those of `gnmSeq A b x₀ i` at every coordinate where
`diagSign (gnmSeq A b x₀ (i + 1))` is nonzero, then `gnmSeq A b x₀ (i + 1)` solves the absolute
value equation `A *ᵥ x - |x| = b`. -/
theorem isAVESolution_gnmSeq_succ_of_diagSign_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {i : ℕ}
    (hdef : IsGNMDefinedUpTo A b x₀ (i + 1))
    (hsign : ∀ j : ι, diagSign (gnmSeq A b x₀ (i + 1)) j j ≠ 0 →
      diagSign (gnmSeq A b x₀ (i + 1)) j j = diagSign (gnmSeq A b x₀ i) j j) :
    IsAVESolution A b (gnmSeq A b x₀ (i + 1)) := by
  have hstep : (A - diagSign (gnmSeq A b x₀ i)) *ᵥ gnmSeq A b x₀ (i + 1) = b :=
    sub_diagSign_mulVec_gnmSeq_succ (hdef.isUnit (Nat.lt_succ_self i))
  have hdiag_eq :
      diagSign (gnmSeq A b x₀ i) *ᵥ gnmSeq A b x₀ (i + 1) =
        diagSign (gnmSeq A b x₀ (i + 1)) *ᵥ gnmSeq A b x₀ (i + 1) := by
    ext j
    rw [diagSign_def, diagSign_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    by_cases hj : diagSign (gnmSeq A b x₀ (i + 1)) j j = 0
    · have hx0 : gnmSeq A b x₀ (i + 1) j = 0 := by
        rw [diagSign_apply_self, signVec_apply] at hj
        rcases lt_trichotomy (gnmSeq A b x₀ (i + 1) j) 0 with hneg | hzero | hpos
        · rw [Real.sign_of_neg hneg] at hj; norm_num at hj
        · exact hzero
        · rw [Real.sign_of_pos hpos] at hj; norm_num at hj
      simp [hx0]
    · have heq := hsign j hj
      rw [diagSign_apply_self, diagSign_apply_self] at heq
      rw [heq]
  rw [isAVESolution_iff_sub_diagSign_mulVec, Matrix.sub_mulVec, ← hdiag_eq, ← Matrix.sub_mulVec]
  exact hstep

/-- Coefficient matrix `![![3, -1], ![-1, 3]]` for the `2 × 2` one-step termination example. -/
def example1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ), -1], ![-1, 3]]

/-- Definitional expansion of `example1Matrix`. -/
theorem example1Matrix_def :
    example1Matrix = Matrix.of ![![(3 : ℝ), -1], ![-1, 3]] := by
  rfl

/-- Right-hand side vector `![1, -4]` for the `2 × 2` one-step termination example. -/
def example1Vec : Fin 2 → ℝ :=
  ![(1 : ℝ), -4]

/-- Definitional expansion of `example1Vec`. -/
theorem example1Vec_def : example1Vec = ![(1 : ℝ), -4] := by
  rfl

/-- Initial iterate `![-1, -1]` for the `2 × 2` one-step termination example. -/
def example1Init : Fin 2 → ℝ :=
  ![(-1 : ℝ), -1]

/-- Definitional expansion of `example1Init`. -/
theorem example1Init_def : example1Init = ![(-1 : ℝ), -1] := by
  rfl

/-- Starting from `example1Init = ![-1, -1]`, the generalized Newton method for
`example1Matrix *ᵥ x - |x| = example1Vec` is well-defined at step `0` and produces
`x^1 = ![0, -1]`, which is already an exact solution even though `diagSign x^1 ≠ diagSign x^0`. -/
theorem example1_gnm_terminates_step_one :
    IsGNMDefinedUpTo example1Matrix example1Vec example1Init 1 ∧
      gnmSeq example1Matrix example1Vec example1Init 1 = ![(0 : ℝ), -1] ∧
      diagSign (gnmSeq example1Matrix example1Vec example1Init 1) ≠ diagSign example1Init ∧
      IsAVESolution example1Matrix example1Vec
        (gnmSeq example1Matrix example1Vec example1Init 1) := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := example1Matrix - diagSign example1Init
  have hsign0_0 : signVec example1Init 0 = -1 := by
    rw [signVec_apply, example1Init_def]
    exact Real.sign_of_neg (by norm_num)
  have hsign0_1 : signVec example1Init 1 = -1 := by
    rw [signVec_apply, example1Init_def]
    exact Real.sign_of_neg (by norm_num)
  have hM₀_00 : M₀ 0 0 = 4 := by
    change example1Matrix 0 0 - diagSign example1Init 0 0 = 4
    rw [example1Matrix_def, diagSign_apply_self, hsign0_0]
    norm_num
  have hM₀_01 : M₀ 0 1 = -1 := by
    change example1Matrix 0 1 - diagSign example1Init 0 1 = -1
    rw [example1Matrix_def, diagSign_apply_ne _ (by decide)]
    norm_num
  have hM₀_10 : M₀ 1 0 = -1 := by
    change example1Matrix 1 0 - diagSign example1Init 1 0 = -1
    rw [example1Matrix_def, diagSign_apply_ne _ (by decide)]
    norm_num
  have hM₀_11 : M₀ 1 1 = 4 := by
    change example1Matrix 1 1 - diagSign example1Init 1 1 = 4
    rw [example1Matrix_def, diagSign_apply_self, hsign0_1]
    norm_num
  have hdet : M₀.det = 15 := by
    rw [Matrix.det_fin_two, hM₀_00, hM₀_01, hM₀_10, hM₀_11]
    norm_num
  have hu0 : IsUnit M₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdef : IsGNMDefinedUpTo example1Matrix example1Vec example1Init 1 := by
    rw [isGNMDefinedUpTo_iff]
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simpa [M₀] using hu0
  have hx1 : gnmSeq example1Matrix example1Vec example1Init 1 = ![(0 : ℝ), -1] := by
    have hmul : M₀ *ᵥ gnmSeq example1Matrix example1Vec example1Init 1 = example1Vec := by
      simpa [M₀] using sub_diagSign_mulVec_gnmSeq_succ (hdef.isUnit Nat.zero_lt_one)
    have hrhs : M₀ *ᵥ ![(0 : ℝ), -1] = example1Vec := by
      ext j
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM₀_00, hM₀_01, hM₀_10, hM₀_11,
          example1Vec_def]
    have hinj : M₀ *ᵥ (gnmSeq example1Matrix example1Vec example1Init 1 - ![(0 : ℝ), -1]) = 0 := by
      rw [Matrix.mulVec_sub, hmul, hrhs, sub_self]
    have hsub : gnmSeq example1Matrix example1Vec example1Init 1 - ![(0 : ℝ), -1] = 0 := by
      calc gnmSeq example1Matrix example1Vec example1Init 1 - ![(0 : ℝ), -1]
          = 1 *ᵥ (gnmSeq example1Matrix example1Vec example1Init 1 - ![(0 : ℝ), -1]) :=
            (Matrix.one_mulVec _).symm
        _ = (M₀⁻¹ * M₀) *ᵥ (gnmSeq example1Matrix example1Vec example1Init 1 - ![(0 : ℝ), -1]) := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu0)]
        _ = M₀⁻¹ *ᵥ (M₀ *ᵥ (gnmSeq example1Matrix example1Vec example1Init 1 - ![(0 : ℝ), -1])) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hinj, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hsub
  have hne : diagSign (gnmSeq example1Matrix example1Vec example1Init 1) ≠ diagSign example1Init :=
    fun heq ↦ by
      have h00 := congr_fun₂ heq 0 0
      rw [hx1, diagSign_apply_self, diagSign_apply_self, hsign0_0, signVec_apply] at h00
      simp at h00
  have hsol : IsAVESolution example1Matrix example1Vec
      (gnmSeq example1Matrix example1Vec example1Init 1) := by
    refine isAVESolution_gnmSeq_succ_of_diagSign_eq hdef fun j hj ↦ ?_
    fin_cases j
    · exfalso
      apply hj
      change diagSign (gnmSeq example1Matrix example1Vec example1Init 1) 0 0 = 0
      rw [hx1, diagSign_apply_self, signVec_apply]
      simp
    · change diagSign (gnmSeq example1Matrix example1Vec example1Init 1) 1 1 =
        diagSign (gnmSeq example1Matrix example1Vec example1Init 0) 1 1
      rw [hx1, gnmSeq_zero, diagSign_apply_self, diagSign_apply_self, hsign0_1, signVec_apply]
      exact Real.sign_of_neg (by norm_num)
  exact ⟨hdef, hx1, hne, hsol⟩

/-- If the generalized Newton iterates up to `i + 1` are well-defined, `xStar` solves
`A *ᵥ x - |x| = b`, and `diagSign (gnmSeq A b x₀ i)` agrees with `diagSign xStar` at every
coordinate where `diagSign xStar` is nonzero, then `gnmSeq A b x₀ (i + 1) = xStar`. -/
theorem gnmSeq_succ_eq_of_isAVESolution_of_diagSign_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b x₀ xStar : ι → ℝ} {i : ℕ}
    (hdef : IsGNMDefinedUpTo A b x₀ (i + 1))
    (hsol : IsAVESolution A b xStar)
    (hsign : ∀ j : ι, diagSign xStar j j ≠ 0 →
      diagSign (gnmSeq A b x₀ i) j j = diagSign xStar j j) :
    gnmSeq A b x₀ (i + 1) = xStar := by
  have hu : IsUnit (A - diagSign (gnmSeq A b x₀ i)) := hdef.isUnit (Nat.lt_succ_self i)
  have hdet : IsUnit (A - diagSign (gnmSeq A b x₀ i)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hstep : (A - diagSign (gnmSeq A b x₀ i)) *ᵥ gnmSeq A b x₀ (i + 1) = b :=
    sub_diagSign_mulVec_gnmSeq_succ hu
  have hdiag_eq : diagSign (gnmSeq A b x₀ i) *ᵥ xStar = |xStar| := by
    rw [← diagSign_mulVec_self xStar]
    ext j
    rw [diagSign_def, diagSign_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    by_cases hj : diagSign xStar j j = 0
    · have hx0 : xStar j = 0 := by
        rw [diagSign_apply_self, signVec_apply] at hj
        rcases lt_trichotomy (xStar j) 0 with hneg | hzero | hpos
        · rw [Real.sign_of_neg hneg] at hj; norm_num at hj
        · exact hzero
        · rw [Real.sign_of_pos hpos] at hj; norm_num at hj
      simp [hx0]
    · have heq := hsign j hj
      rw [diagSign_apply_self, diagSign_apply_self] at heq
      rw [heq]
  have hrhs : (A - diagSign (gnmSeq A b x₀ i)) *ᵥ xStar = b := by
    rw [Matrix.sub_mulVec, hdiag_eq]
    exact hsol.mulVec_sub_abs_eq
  have hker : (A - diagSign (gnmSeq A b x₀ i)) *ᵥ (gnmSeq A b x₀ (i + 1) - xStar) = 0 := by
    rw [Matrix.mulVec_sub, hstep, hrhs, sub_self]
  have hzero : gnmSeq A b x₀ (i + 1) - xStar = 0 := by
    calc gnmSeq A b x₀ (i + 1) - xStar
        = 1 *ᵥ (gnmSeq A b x₀ (i + 1) - xStar) := (Matrix.one_mulVec _).symm
      _ = ((A - diagSign (gnmSeq A b x₀ i))⁻¹ * (A - diagSign (gnmSeq A b x₀ i))) *ᵥ
            (gnmSeq A b x₀ (i + 1) - xStar) := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (A - diagSign (gnmSeq A b x₀ i))⁻¹ *ᵥ
            ((A - diagSign (gnmSeq A b x₀ i)) *ᵥ (gnmSeq A b x₀ (i + 1) - xStar)) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hker, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hzero

/-- Once a globally well-defined generalized Newton sequence reaches an exact solution at step `m`,
every subsequent iterate `k ≥ m` equals `gnmSeq A b x₀ m`. -/
theorem gnmSeq_eq_of_ge_of_isAVESolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {m : ℕ}
    (hdef : IsGNMWellDefined A b x₀)
    (hsol : IsAVESolution A b (gnmSeq A b x₀ m)) :
    ∀ k ≥ m, gnmSeq A b x₀ k = gnmSeq A b x₀ m := by
  intro k hkm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    refine gnmSeq_succ_eq_of_isAVESolution_of_diagSign_eq
      (hdef.isGNMDefinedUpTo (m + d + 1)) hsol fun j _ ↦ ?_
    rw [ih (Nat.le_add_right m d)]

/-- Every convergent, globally well-defined generalized Newton sequence terminates in finitely many
steps at its limit `xStar`, and `xStar` solves `A *ᵥ x - |x| = b` (even when the AVE has multiple
solutions). -/
theorem isAVESolution_and_eventually_eq_of_tendsto_gnmSeq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {b x₀ xStar : ι → ℝ}
    (hdef : IsGNMWellDefined A b x₀)
    (hlim : Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds xStar)) :
    IsAVESolution A b xStar ∧ ∀ᶠ i in Filter.atTop, gnmSeq A b x₀ i = xStar := by
  have hlim_succ : Tendsto (fun i ↦ gnmSeq A b x₀ (i + 1)) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hcoord : ∀ j : ι, Tendsto (fun i ↦ gnmSeq A b x₀ i j) atTop (𝓝 (xStar j)) :=
    tendsto_pi_nhds.mp hlim
  have hcoord_succ : ∀ j : ι, Tendsto (fun i ↦ gnmSeq A b x₀ (i + 1) j) atTop (𝓝 (xStar j)) :=
    tendsto_pi_nhds.mp hlim_succ
  have hsign_ev : ∀ j : ι, diagSign xStar j j ≠ 0 →
      ∀ᶠ i in atTop, diagSign (gnmSeq A b x₀ i) j j = diagSign xStar j j := by
    intro j hj
    rw [diagSign_apply_self, signVec_apply] at hj
    rcases lt_trichotomy (xStar j) 0 with hneg | hzero | hpos
    · have hev : ∀ᶠ i in atTop, gnmSeq A b x₀ i j < 0 :=
        (hcoord j).eventually (gt_mem_nhds hneg)
      refine hev.mono fun i hi ↦ ?_
      rw [diagSign_apply_self, diagSign_apply_self, signVec_apply, signVec_apply,
        Real.sign_of_neg hi, Real.sign_of_neg hneg]
    · rw [hzero, Real.sign_zero] at hj
      exact absurd rfl hj
    · have hev : ∀ᶠ i in atTop, 0 < gnmSeq A b x₀ i j :=
        (hcoord j).eventually (lt_mem_nhds hpos)
      refine hev.mono fun i hi ↦ ?_
      rw [diagSign_apply_self, diagSign_apply_self, signVec_apply, signVec_apply,
        Real.sign_of_pos hi, Real.sign_of_pos hpos]
  have hdiag_lim :
      Tendsto (fun i ↦ diagSign (gnmSeq A b x₀ i) *ᵥ gnmSeq A b x₀ (i + 1)) atTop (𝓝 |xStar|) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    have hfun : (fun i ↦ (diagSign (gnmSeq A b x₀ i) *ᵥ gnmSeq A b x₀ (i + 1)) j) =
        fun i ↦ signVec (gnmSeq A b x₀ i) j * gnmSeq A b x₀ (i + 1) j := by
      ext i
      rw [diagSign_def, Matrix.mulVec_diagonal]
    rw [hfun, Pi.abs_apply]
    rcases lt_trichotomy (xStar j) 0 with hneg | hzero | hpos
    · have hev : ∀ᶠ i in atTop, gnmSeq A b x₀ i j < 0 :=
        (hcoord j).eventually (gt_mem_nhds hneg)
      have heq : (fun i ↦ signVec (gnmSeq A b x₀ i) j * gnmSeq A b x₀ (i + 1) j) =ᶠ[atTop]
          fun i ↦ (-1 : ℝ) * gnmSeq A b x₀ (i + 1) j :=
        hev.mono fun i hi ↦ by
          dsimp only
          rw [signVec_apply, Real.sign_of_neg hi]
      rw [abs_of_neg hneg, show -xStar j = (-1 : ℝ) * xStar j by ring]
      exact Tendsto.congr' heq.symm ((hcoord_succ j).const_mul (-1))
    · rw [hzero, abs_zero]
      have hzero_succ : Tendsto (fun i ↦ |gnmSeq A b x₀ (i + 1) j|) atTop (𝓝 0) := by
        have h := continuous_abs.continuousAt.tendsto.comp (hcoord_succ j)
        rw [Function.comp_def, hzero, abs_zero] at h
        exact h
      refine squeeze_zero_norm (fun i ↦ ?_) hzero_succ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_signVec_le_one _ j)
    · have hev : ∀ᶠ i in atTop, 0 < gnmSeq A b x₀ i j :=
        (hcoord j).eventually (lt_mem_nhds hpos)
      have heq : (fun i ↦ signVec (gnmSeq A b x₀ i) j * gnmSeq A b x₀ (i + 1) j) =ᶠ[atTop]
          fun i ↦ (1 : ℝ) * gnmSeq A b x₀ (i + 1) j :=
        hev.mono fun i hi ↦ by
          dsimp only
          rw [signVec_apply, Real.sign_of_pos hi]
      rw [abs_of_pos hpos, show xStar j = (1 : ℝ) * xStar j by ring]
      exact Tendsto.congr' heq.symm ((hcoord_succ j).const_mul 1)
  have hA_lim : Tendsto (fun i ↦ A *ᵥ gnmSeq A b x₀ (i + 1)) atTop (𝓝 (A *ᵥ xStar)) :=
    ((continuous_const.matrix_mulVec continuous_id).tendsto xStar).comp hlim_succ
  have hsub_lim :
      Tendsto (fun i ↦ (A - diagSign (gnmSeq A b x₀ i)) *ᵥ gnmSeq A b x₀ (i + 1))
        atTop (𝓝 (A *ᵥ xStar - |xStar|)) := by
    have h := hA_lim.sub hdiag_lim
    exact h.congr fun i ↦ (Matrix.sub_mulVec A (diagSign (gnmSeq A b x₀ i)) _).symm
  have hconst_b :
      Tendsto (fun i ↦ (A - diagSign (gnmSeq A b x₀ i)) *ᵥ gnmSeq A b x₀ (i + 1))
        atTop (𝓝 b) := by
    refine (tendsto_const_nhds (x := b) (f := atTop)).congr fun i ↦ ?_
    exact (sub_diagSign_mulVec_gnmSeq_succ (hdef.isUnit i)).symm
  have hsol : IsAVESolution A b xStar := by
    rw [isAVESolution_iff]
    exact tendsto_nhds_unique hsub_lim hconst_b
  have hall_sign : ∀ᶠ i in atTop, ∀ j : ι, diagSign xStar j j ≠ 0 →
      diagSign (gnmSeq A b x₀ i) j j = diagSign xStar j j := by
    rw [eventually_all]
    intro j
    by_cases hj : diagSign xStar j j = 0
    · exact Eventually.of_forall fun _ hne ↦ absurd hj hne
    · exact (hsign_ev j hj).mono fun _ hi _ ↦ hi
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall_sign
  have heqN1 : gnmSeq A b x₀ (N + 1) = xStar :=
    gnmSeq_succ_eq_of_isAVESolution_of_diagSign_eq (hdef.isGNMDefinedUpTo (N + 1)) hsol
      (hN N le_rfl)
  have hev_eq : ∀ᶠ i in atTop, gnmSeq A b x₀ i = xStar := by
    rw [eventually_atTop]
    refine ⟨N + 1, fun i hi ↦ ?_⟩
    rw [gnmSeq_eq_of_ge_of_isAVESolution hdef (heqN1.symm ▸ hsol) i hi, heqN1]
  exact ⟨hsol, hev_eq⟩

/-! ### 2. Convergence and unique solvability under `‖A⁻¹‖ < 1 / 3` -/

private lemma residual_gnmSeq_succ_sub_isAVESolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b x₀ xStar : ι → ℝ} {i : ℕ}
    (hu : IsUnit (A - diagSign (gnmSeq A b x₀ i)))
    (hsol : IsAVESolution A b xStar) :
    gnmSeq A b x₀ (i + 1) - xStar =
      (A - diagSign (gnmSeq A b x₀ i))⁻¹ *ᵥ
        (diagSign (gnmSeq A b x₀ i) *ᵥ (xStar - gnmSeq A b x₀ i) +
          (|gnmSeq A b x₀ i| - |xStar|)) := by
  set xi := gnmSeq A b x₀ i
  set D := diagSign xi
  have hdet : IsUnit (A - D).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hb : b = A *ᵥ xStar - |xStar| := hsol.mulVec_sub_abs_eq.symm
  have hself : D *ᵥ xi = |xi| := diagSign_mulVec_self xi
  have hvec : b - (A - D) *ᵥ xStar = D *ᵥ (xStar - xi) + (|xi| - |xStar|) := by
    calc b - (A - D) *ᵥ xStar
        = (A *ᵥ xStar - |xStar|) - (A *ᵥ xStar - D *ᵥ xStar) := by
          rw [hb, Matrix.sub_mulVec]
      _ = D *ᵥ xStar - |xi| + (|xi| - |xStar|) := by
          ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      _ = D *ᵥ xStar - D *ᵥ xi + (|xi| - |xStar|) := by rw [hself]
      _ = D *ᵥ (xStar - xi) + (|xi| - |xStar|) := by rw [← Matrix.mulVec_sub]
  calc gnmSeq A b x₀ (i + 1) - xStar
      = (A - D)⁻¹ *ᵥ b - 1 *ᵥ xStar := by rw [gnmSeq_succ, Matrix.one_mulVec]
    _ = (A - D)⁻¹ *ᵥ b - ((A - D)⁻¹ * (A - D)) *ᵥ xStar := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (A - D)⁻¹ *ᵥ b - (A - D)⁻¹ *ᵥ ((A - D) *ᵥ xStar) := by rw [Matrix.mulVec_mulVec]
    _ = (A - D)⁻¹ *ᵥ (b - (A - D) *ᵥ xStar) := (Matrix.mulVec_sub _ _ _).symm
    _ = (A - D)⁻¹ *ᵥ (D *ᵥ (xStar - xi) + (|xi| - |xStar|)) := by rw [hvec]

private lemma inv_sub_diagSign_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {x : ι → ℝ} (hA : IsUnit A)
    (h1 : IsUnit ((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x)) :
    (A - diagSign x)⁻¹ = ((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x)⁻¹ * A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hdet1 : IsUnit ((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h1
  refine Matrix.inv_eq_right_inv ?_
  have hfac : A - diagSign x = A * ((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetA,
      Matrix.one_mul]
  calc (A - diagSign x) * (((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x)⁻¹ * A⁻¹)
      = A * (((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x) *
          ((1 : Matrix ι ι ℝ) - A⁻¹ * diagSign x)⁻¹) * A⁻¹ := by
        rw [hfac, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet1]
    _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetA]

open scoped Matrix.Norms.L2Operator in
private lemma euclidean_norm_abs_sub_abs_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ‖WithLp.toLp 2 (|u| - |v|)‖ ≤ ‖WithLp.toLp 2 (u - v)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Pi.sub_apply, Pi.sub_apply, Pi.abs_apply, Pi.abs_apply]
  exact sq_le_sq.mpr ((abs_abs_sub_abs_le (u j) (v j)).trans_eq (by rfl))

open scoped Matrix.Norms.L2Operator in
/-- If `A` is nonsingular and `‖A⁻¹‖ < 1` in the Euclidean operator norm, then for every right-hand
side `b` the absolute value equation `A *ᵥ x - |x| = b` has a unique solution. -/
theorem existsUnique_isAVESolution_of_l2_opNorm_inv_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hnorm : ‖A⁻¹‖ < 1) (b : ι → ℝ) :
    ∃! xStar : ι → ℝ, IsAVESolution A b xStar := by
  let K : ℝ≥0 := ⟨‖A⁻¹‖, norm_nonneg _⟩
  have hK : K < 1 := by exact_mod_cast hnorm
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (WithLp.toLp 2 (|u.ofLp| + b))
  have hlip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T u - T v =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (WithLp.toLp 2 (|u.ofLp| - |v.ofLp|)) := by
      rw [← map_sub]
      congr 1
      ext j
      simp
    rw [hdiff]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (WithLp.toLp 2 (|u.ofLp| - |v.ofLp|))‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ * ‖WithLp.toLp 2 (|u.ofLp| - |v.ofLp|)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A⁻¹‖ * ‖WithLp.toLp 2 (|u.ofLp| - |v.ofLp|)‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ K * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa using euclidean_norm_abs_sub_abs_le u.ofLp v.ofLp
  have hcontr : ContractingWith K T := ⟨hK, hlip⟩
  let uStar : EuclideanSpace ℝ ι := ContractingWith.fixedPoint T hcontr
  have hfix : T uStar = uStar := hcontr.fixedPoint_isFixedPt
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hsol : IsAVESolution A b uStar.ofLp := by
    have h1 : A⁻¹ *ᵥ (|uStar.ofLp| + b) = uStar.ofLp := by
      have h := congrArg WithLp.ofLp hfix
      rwa [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp] at h
    have h2 : A *ᵥ uStar.ofLp = |uStar.ofLp| + b := by
      calc A *ᵥ uStar.ofLp = A *ᵥ (A⁻¹ *ᵥ (|uStar.ofLp| + b)) := by rw [h1]
        _ = (A * A⁻¹) *ᵥ (|uStar.ofLp| + b) := Matrix.mulVec_mulVec _ _ _
        _ = |uStar.ofLp| + b := by rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
    rw [isAVESolution_iff, h2, add_sub_cancel_left]
  refine ⟨uStar.ofLp, hsol, fun y hy ↦ ?_⟩
  exact eq_of_isAVESolution_of_isRegularInterval
    (isRegularInterval_of_l2_opNorm_inv_lt_one hA hnorm) hy hsol

open scoped Matrix.Norms.L2Operator in
/-- If `A` is nonsingular and `‖A⁻¹‖ < 1 / 3` in the Euclidean operator norm, then for every `b`
and initial vector `x₀`, the generalized Newton sequence is globally well-defined, converges
linearly in the Euclidean norm with contraction factor `< 1` to the unique solution `xStar` of
`A *ᵥ x - |x| = b`, and terminates at `xStar` in finitely many iterations. -/
theorem gnmSeq_converges_of_l2_opNorm_inv_lt_one_third
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hnorm : ‖A⁻¹‖ < 1 / 3) (b x₀ : ι → ℝ) :
    IsGNMWellDefined A b x₀ ∧
      (∃! xStar : ι → ℝ, IsAVESolution A b xStar) ∧
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ xStar : ι → ℝ, IsAVESolution A b xStar →
          Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds xStar) ∧
          (∀ᶠ i in Filter.atTop, gnmSeq A b x₀ i = xStar) ∧
          ∀ i : ℕ, ‖WithLp.toLp 2 (gnmSeq A b x₀ (i + 1) - xStar)‖ ≤
            c * ‖WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)‖ := by
  have hnorm1 : ‖A⁻¹‖ < 1 := by linarith
  have hreg : IsRegularInterval A := isRegularInterval_of_l2_opNorm_inv_lt_one hA hnorm1
  have hdef : IsGNMWellDefined A b x₀ := hreg.isGNMWellDefined b x₀
  have hexu : ∃! xStar : ι → ℝ, IsAVESolution A b xStar :=
    existsUnique_isAVESolution_of_l2_opNorm_inv_lt_one hA hnorm1 b
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨hdef, hexu, 0, le_rfl, zero_lt_one, fun xStar _ ↦ ?_⟩
    have heq : ∀ i, gnmSeq A b x₀ i = xStar := fun _ ↦ Subsingleton.elim _ _
    refine ⟨?_, Eventually.of_forall heq, fun i ↦ ?_⟩
    · simp [heq]
    · have h0 : WithLp.toLp 2 (gnmSeq A b x₀ (i + 1) - xStar) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero, zero_mul]
  · set a := ‖A⁻¹‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have h1a : 0 < 1 - a := by linarith
    let c : ℝ := 2 * a / (1 - a)
    have hc0 : 0 ≤ c := div_nonneg (by linarith) h1a.le
    have hc1 : c < 1 := (div_lt_one h1a).mpr (by linarith)
    refine ⟨hdef, hexu, c, hc0, hc1, fun xStar hsol ↦ ?_⟩
    have hstep_norm : ∀ i : ℕ,
        ‖WithLp.toLp 2 (gnmSeq A b x₀ (i + 1) - xStar)‖ ≤
          c * ‖WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)‖ := by
      intro i
      set xi := gnmSeq A b x₀ i
      set M : Matrix ι ι ℝ := A⁻¹ * diagSign xi
      have hM_le : ‖M‖ ≤ a := by
        calc ‖A⁻¹ * diagSign xi‖ ≤ ‖A⁻¹‖ * ‖diagSign xi‖ := norm_mul_le _ _
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_diagSign_le_one xi) ha0
          _ = a := mul_one a
      have hM_lt : ‖M‖ < 1 := hM_le.trans_lt hnorm1
      have hu1 : IsUnit ((1 : Matrix ι ι ℝ) - M) := isUnit_one_sub_of_norm_lt_one hM_lt
      have hdet1 : IsUnit ((1 : Matrix ι ι ℝ) - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu1
      have hinv1_id : ((1 : Matrix ι ι ℝ) - M)⁻¹ = 1 + M * ((1 : Matrix ι ι ℝ) - M)⁻¹ := by
        have hmul : ((1 : Matrix ι ι ℝ) - M) * ((1 : Matrix ι ι ℝ) - M)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ hdet1
        rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at hmul
        exact hmul
      have hnorm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
        have h1d : (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) :=
          (Matrix.diagonal_one).symm
        rw [h1d, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
      have hres_bound : ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖ ≤ 1 / (1 - a) := by
        have htri : ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖ ≤ 1 + a * ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖ := by
          calc ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖
              = ‖(1 : Matrix ι ι ℝ) + M * ((1 : Matrix ι ι ℝ) - M)⁻¹‖ := by rw [← hinv1_id]
            _ ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖M * ((1 : Matrix ι ι ℝ) - M)⁻¹‖ := norm_add_le _ _
            _ ≤ 1 + ‖M‖ * ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖ :=
                add_le_add hnorm_one_le (norm_mul_le _ _)
            _ ≤ 1 + a * ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
        rw [le_div_iff₀ h1a]
        linarith
      have hinv_bound : ‖(A - diagSign xi)⁻¹‖ ≤ a / (1 - a) := by
        rw [inv_sub_diagSign_eq hA hu1]
        calc ‖((1 : Matrix ι ι ℝ) - M)⁻¹ * A⁻¹‖
            ≤ ‖((1 : Matrix ι ι ℝ) - M)⁻¹‖ * a := norm_mul_le _ _
          _ ≤ (1 / (1 - a)) * a := mul_le_mul_of_nonneg_right hres_bound ha0
          _ = a / (1 - a) := by ring
      let w : ι → ℝ := diagSign xi *ᵥ (xStar - xi) + (|xi| - |xStar|)
      have hw_norm : ‖WithLp.toLp 2 w‖ ≤ 2 * ‖WithLp.toLp 2 (xi - xStar)‖ := by
        have hneg_norm : ‖WithLp.toLp 2 (xStar - xi)‖ = ‖WithLp.toLp 2 (xi - xStar)‖ := by
          rw [← norm_neg (WithLp.toLp 2 (xStar - xi))]
          congr 1
          ext j
          simp
        have h1 : ‖WithLp.toLp 2 (diagSign xi *ᵥ (xStar - xi))‖ ≤ ‖WithLp.toLp 2 (xi - xStar)‖ := by
          calc ‖WithLp.toLp 2 (diagSign xi *ᵥ (xStar - xi))‖
              = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSign xi) (WithLp.toLp 2 (xStar - xi))‖ := rfl
            _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSign xi)‖ * ‖WithLp.toLp 2 (xStar - xi)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖diagSign xi‖ * ‖WithLp.toLp 2 (xi - xStar)‖ := by
                rw [Matrix.l2_opNorm_toEuclideanCLM, hneg_norm]
            _ ≤ 1 * ‖WithLp.toLp 2 (xi - xStar)‖ :=
                mul_le_mul_of_nonneg_right (l2_opNorm_diagSign_le_one xi) (norm_nonneg _)
            _ = ‖WithLp.toLp 2 (xi - xStar)‖ := one_mul _
        have h2 : ‖WithLp.toLp 2 (|xi| - |xStar|)‖ ≤ ‖WithLp.toLp 2 (xi - xStar)‖ :=
          euclidean_norm_abs_sub_abs_le xi xStar
        calc ‖WithLp.toLp 2 w‖
            = ‖WithLp.toLp 2 (diagSign xi *ᵥ (xStar - xi)) + WithLp.toLp 2 (|xi| - |xStar|)‖ := rfl
          _ ≤ ‖WithLp.toLp 2 (diagSign xi *ᵥ (xStar - xi))‖ +
                ‖WithLp.toLp 2 (|xi| - |xStar|)‖ := norm_add_le _ _
          _ ≤ ‖WithLp.toLp 2 (xi - xStar)‖ + ‖WithLp.toLp 2 (xi - xStar)‖ := add_le_add h1 h2
          _ = 2 * ‖WithLp.toLp 2 (xi - xStar)‖ := by ring
      have hres := residual_gnmSeq_succ_sub_isAVESolution (hdef.isUnit i) hsol
      rw [hres]
      calc ‖WithLp.toLp 2 ((A - diagSign xi)⁻¹ *ᵥ w)‖
          = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - diagSign xi)⁻¹ (WithLp.toLp 2 w)‖ := rfl
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - diagSign xi)⁻¹‖ * ‖WithLp.toLp 2 w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(A - diagSign xi)⁻¹‖ * ‖WithLp.toLp 2 w‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ (a / (1 - a)) * (2 * ‖WithLp.toLp 2 (xi - xStar)‖) :=
            mul_le_mul hinv_bound hw_norm (norm_nonneg _) (div_nonneg ha0 h1a.le)
        _ = c * ‖WithLp.toLp 2 (xi - xStar)‖ := by dsimp [c]; ring
    have hpow_norm : ∀ i : ℕ,
        ‖WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)‖ ≤
          c ^ i * ‖WithLp.toLp 2 (x₀ - xStar)‖ := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ']
        calc ‖WithLp.toLp 2 (gnmSeq A b x₀ (i + 1) - xStar)‖
            ≤ c * ‖WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)‖ := hstep_norm i
          _ ≤ c * (c ^ i * ‖WithLp.toLp 2 (x₀ - xStar)‖) := mul_le_mul_of_nonneg_left ih hc0
          _ = c * c ^ i * ‖WithLp.toLp 2 (x₀ - xStar)‖ := by ring
    have hnorm_zero :
        Tendsto (fun i ↦ ‖WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hpow_norm <| by
        simpa [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖WithLp.toLp 2 (x₀ - xStar)‖
    have hlim : Tendsto (gnmSeq A b x₀) atTop (𝓝 xStar) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      have hsub_zero : Tendsto (fun i ↦ gnmSeq A b x₀ i j - xStar j) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun i ↦ ?_) hnorm_zero
        have hsq : |gnmSeq A b x₀ i j - xStar j| ^ 2 ≤
            ‖WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
          have hterm := Finset.single_le_sum
            (f := fun k : ι ↦ ((WithLp.toLp 2 (gnmSeq A b x₀ i - xStar)).ofLp k) ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
          simpa using hterm
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
      simpa using hsub_zero.add (tendsto_const_nhds (x := xStar j))
    have hev := (isAVESolution_and_eventually_eq_of_tendsto_gnmSeq hdef hlim).2
    exact ⟨hlim, hev, hstep_norm⟩

/-! ### 3. Convergence and unique solvability under `Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3` -/

/-- If `A` is nonsingular and `Matrix.perronRoot A⁻¹.entrywiseAbs < 1`, then for every right-hand
side `b` the absolute value equation `A *ᵥ x - |x| = b` has a unique solution. -/
theorem existsUnique_isAVESolution_of_perronRoot_entrywiseAbs_inv_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hρ : Matrix.perronRoot A⁻¹.entrywiseAbs < 1) (b : ι → ℝ) :
    ∃! xStar : ι → ℝ, IsAVESolution A b xStar := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨0, ?_, fun y _ ↦ Subsingleton.elim y 0⟩
    change IsAVESolution A b 0
    rw [isAVESolution_iff]
    exact Subsingleton.elim _ _
  · set L := A⁻¹.entrywiseAbs
    have hL : L.IsEntrywiseNonneg := Matrix.entrywiseAbs_isEntrywiseNonneg _
    let γ : ℝ := (Matrix.perronRoot L + 1) / 2
    have hρ_γ : Matrix.perronRoot L < γ := by dsimp [γ]; linarith
    have hγ1 : γ < 1 := by dsimp [γ]; linarith
    let T : (ι → ℝ) → (ι → ℝ) := fun x ↦ A⁻¹ *ᵥ (|x| + b)
    have hgain : ∀ z ∈ (Set.univ : Set (ι → ℝ)), ∀ z' ∈ (Set.univ : Set (ι → ℝ)),
        ∀ i : ι, ‖T z i - T z' i‖ ≤ (L *ᵥ Matrix.blockNormVec (z - z')) i := by
      intro z _ z' _ i
      have hdiff : T z - T z' = A⁻¹ *ᵥ (|z| - |z'|) := by
        dsimp [T]
        rw [← Matrix.mulVec_sub]
        congr 1
        ext j
        simp
      have hi : T z i - T z' i = (A⁻¹ *ᵥ (|z| - |z'|)) i := congrFun hdiff i
      rw [hi]
      calc ‖(A⁻¹ *ᵥ (|z| - |z'|)) i‖
          ≤ (L *ᵥ fun j ↦ ‖(|z| - |z'|) j‖) i := Matrix.entrywiseAbs_mulVec_le A⁻¹ (|z| - |z'|) i
        _ ≤ (L *ᵥ Matrix.blockNormVec (z - z')) i := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hL i j)
            dsimp only
            rw [Matrix.blockNormVec_apply, Pi.sub_apply, Pi.sub_apply, Pi.abs_apply, Pi.abs_apply,
              Real.norm_eq_abs, Real.norm_eq_abs]
            exact abs_abs_sub_abs_le (z j) (z' j)
    obtain ⟨xStar, ⟨_, hfix, _⟩, _⟩ :=
      Matrix.existsUnique_fixedPt_of_blockGain (E := fun _ : ι ↦ ℝ) hL hρ_γ hγ1
        Set.univ_nonempty isClosed_univ (Set.mapsTo_univ T _) hgain
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
    have hTx : A⁻¹ *ᵥ (|xStar| + b) = xStar := hfix
    have hsol : IsAVESolution A b xStar := by
      have h2 : A *ᵥ xStar = |xStar| + b := by
        calc A *ᵥ xStar = A *ᵥ (A⁻¹ *ᵥ (|xStar| + b)) := by rw [hTx]
          _ = (A * A⁻¹) *ᵥ (|xStar| + b) := Matrix.mulVec_mulVec _ _ _
          _ = |xStar| + b := by rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
      rw [isAVESolution_iff, h2, add_sub_cancel_left]
    refine ⟨xStar, hsol, fun y hy ↦ ?_⟩
    exact eq_of_isAVESolution_of_isRegularInterval
      (isRegularInterval_of_perronRoot_entrywiseAbs_inv_lt_one hA hρ) hy hsol

/-- If `A` is nonsingular and `Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3`, then for every
right-hand side `b` and initial vector `x₀`, the generalized Newton sequence is globally
well-defined, converges to the unique solution `xStar` of `A *ᵥ x - |x| = b`, and terminates at
`xStar` in finitely many iterations. -/
theorem gnmSeq_converges_of_perronRoot_entrywiseAbs_inv_lt_one_third
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hρ : Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3) (b x₀ : ι → ℝ) :
    IsGNMWellDefined A b x₀ ∧
      (∃! xStar : ι → ℝ, IsAVESolution A b xStar) ∧
      ∀ xStar : ι → ℝ, IsAVESolution A b xStar →
        Filter.Tendsto (gnmSeq A b x₀) Filter.atTop (nhds xStar) ∧
        ∀ᶠ i in Filter.atTop, gnmSeq A b x₀ i = xStar := by
  have hρ1 : Matrix.perronRoot A⁻¹.entrywiseAbs < 1 := by linarith
  have hreg : IsRegularInterval A :=
    isRegularInterval_of_perronRoot_entrywiseAbs_inv_lt_one hA hρ1
  have hdef : IsGNMWellDefined A b x₀ := hreg.isGNMWellDefined b x₀
  have hexu : ∃! xStar : ι → ℝ, IsAVESolution A b xStar :=
    existsUnique_isAVESolution_of_perronRoot_entrywiseAbs_inv_lt_one hA hρ1 b
  refine ⟨hdef, hexu, fun xStar hsol ↦ ?_⟩
  set L : Matrix ι ι ℝ := A⁻¹.entrywiseAbs
  have hL : L.IsEntrywiseNonneg := Matrix.entrywiseAbs_isEntrywiseNonneg _
  have h1L_nn : ((1 : Matrix ι ι ℝ) - L)⁻¹.IsEntrywiseNonneg :=
    fun i j ↦ Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (fun a b ↦ hL a b) hρ1 i j
  have hu1L : IsUnit ((1 : Matrix ι ι ℝ) - L) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ1
  have hdet1L : IsUnit ((1 : Matrix ι ι ℝ) - L).det := (Matrix.isUnit_iff_isUnit_det _).mp hu1L
  set B : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - L)⁻¹ * L
  have hB_nn : B.IsEntrywiseNonneg := fun i j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (h1L_nn i k) (hL k j)
  have h2B_nn : ((2 : ℝ) • B).IsEntrywiseNonneg := fun i j ↦
    mul_nonneg (by norm_num) (hB_nn i j)
  have hinv_dom : ∀ x : ι → ℝ, ∀ p q : ι, (A - diagSign x)⁻¹.entrywiseAbs p q ≤ B p q := by
    intro x p q
    set M : Matrix ι ι ℝ := A⁻¹ * diagSign x
    have hML : ∀ r s, M.entrywiseAbs r s ≤ L r s := entrywiseAbs_mul_diagSign_le A⁻¹ x
    have hρM : Matrix.perronRoot M < 1 :=
      (perronRoot_le_perronRoot_abs M).trans_lt ((perronRoot_mono_of_nonneg
        (Matrix.entrywiseAbs_isEntrywiseNonneg M) hML).trans_lt hρ1)
    have hu1M : IsUnit ((1 : Matrix ι ι ℝ) - M) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρM
    have hdet1M : IsUnit ((1 : Matrix ι ι ℝ) - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu1M
    set R : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - M)⁻¹
    have hR_id : R = 1 + M * R := by
      have hmul : ((1 : Matrix ι ι ℝ) - M) * R = 1 := Matrix.mul_nonsing_inv _ hdet1M
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at hmul
      exact hmul
    have hR_step : ∀ r s, (((1 : Matrix ι ι ℝ) - L) * R.entrywiseAbs) r s ≤
        (1 : Matrix ι ι ℝ) r s := by
      intro r s
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_le_iff_le_add]
      have h1 : R.entrywiseAbs r s = (1 + M * R).entrywiseAbs r s := by rw [← hR_id]
      rw [h1]
      calc (1 + M * R).entrywiseAbs r s
          ≤ (1 : Matrix ι ι ℝ).entrywiseAbs r s + (M * R).entrywiseAbs r s :=
            Matrix.entrywiseAbs_add_le _ _ r s
        _ ≤ (1 : Matrix ι ι ℝ) r s + (M.entrywiseAbs * R.entrywiseAbs) r s := by
            rw [Matrix.entrywiseAbs_one]
            exact add_le_add le_rfl (Matrix.entrywiseAbs_mul_le M R r s)
        _ ≤ (1 : Matrix ι ι ℝ) r s + (L * R.entrywiseAbs) r s := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
            exact mul_le_mul_of_nonneg_right (hML r k) (norm_nonneg _)
    have hR_dom : ∀ r s, R.entrywiseAbs r s ≤ ((1 : Matrix ι ι ℝ) - L)⁻¹ r s := by
      intro r s
      have hleft : ((1 : Matrix ι ι ℝ) - L)⁻¹ * (((1 : Matrix ι ι ℝ) - L) * R.entrywiseAbs) =
          R.entrywiseAbs := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet1L, Matrix.one_mul]
      calc R.entrywiseAbs r s
          = (((1 : Matrix ι ι ℝ) - L)⁻¹ * (((1 : Matrix ι ι ℝ) - L) * R.entrywiseAbs)) r s :=
            (congr_fun₂ hleft r s).symm
        _ ≤ (((1 : Matrix ι ι ℝ) - L)⁻¹ * (1 : Matrix ι ι ℝ)) r s :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hR_step k s) (h1L_nn r k)
        _ = ((1 : Matrix ι ι ℝ) - L)⁻¹ r s := by rw [Matrix.mul_one]
    rw [inv_sub_diagSign_eq hA hu1M]
    calc (R * A⁻¹).entrywiseAbs p q
        ≤ (R.entrywiseAbs * L) p q := Matrix.entrywiseAbs_mul_le R A⁻¹ p q
      _ ≤ B p q := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hR_dom p k) (hL k q)
  have hstep_abs : ∀ i : ℕ, |gnmSeq A b x₀ (i + 1) - xStar| ≤
      ((2 : ℝ) • B) *ᵥ |gnmSeq A b x₀ i - xStar| := by
    intro i j
    set xi := gnmSeq A b x₀ i
    let w : ι → ℝ := diagSign xi *ᵥ (xStar - xi) + (|xi| - |xStar|)
    have hw_le : ∀ k : ι, ‖w k‖ ≤ 2 * |xi k - xStar k| := by
      intro k
      have h1 : |diagSign xi k k * (xStar k - xi k)| ≤ |xi k - xStar k| := by
        rw [diagSign_apply_self, abs_mul, abs_sub_comm (xStar k) (xi k)]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_signVec_le_one xi k)
      have h2 : |(|xi k| - |xStar k|)| ≤ |xi k - xStar k| := abs_abs_sub_abs_le (xi k) (xStar k)
      have hd_mul : (diagSign xi *ᵥ (xStar - xi)) k = diagSign xi k k * (xStar k - xi k) := by
        rw [diagSign_apply_self]
        rw [diagSign_def, Matrix.mulVec_diagonal, Pi.sub_apply]
      have hwk : w k = diagSign xi k k * (xStar k - xi k) + (|xi k| - |xStar k|) := by
        change (diagSign xi *ᵥ (xStar - xi)) k + (|xi| - |xStar|) k = _
        rw [hd_mul, Pi.sub_apply, Pi.abs_apply, Pi.abs_apply]
      rw [hwk, Real.norm_eq_abs]
      linarith [abs_add_le (diagSign xi k k * (xStar k - xi k)) (|xi k| - |xStar k|)]
    have hres := congrFun (residual_gnmSeq_succ_sub_isAVESolution (hdef.isUnit i) hsol) j
    rw [Pi.abs_apply, hres, ← Real.norm_eq_abs]
    calc ‖((A - diagSign xi)⁻¹ *ᵥ w) j‖
        ≤ ((A - diagSign xi)⁻¹.entrywiseAbs *ᵥ fun k ↦ ‖w k‖) j :=
          Matrix.entrywiseAbs_mulVec_le _ w j
      _ ≤ (B *ᵥ fun k ↦ 2 * |xi k - xStar k|) j :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hinv_dom xi j k) (hw_le k) (norm_nonneg _)
            (hB_nn j k)
      _ = (((2 : ℝ) • B) *ᵥ |xi - xStar|) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.abs_apply,
            Pi.sub_apply]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hpow_abs : ∀ i : ℕ, |gnmSeq A b x₀ i - xStar| ≤
      (((2 : ℝ) • B) ^ i) *ᵥ |x₀ - xStar| := by
    intro i
    induction i with
    | zero => intro j; simp
    | succ i ih =>
      intro j
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hstep_abs i j).trans <|
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k) (h2B_nn j k)
  have hρB : Matrix.perronRoot B < 1 / 2 := by
    rw [perronRoot_inv_one_sub_mul_eq hL hρ1]
    have h1ρ : 0 < 1 - Matrix.perronRoot L := sub_pos.mpr hρ1
    rw [div_lt_iff₀ h1ρ]
    linarith
  have hρ2B : Matrix.perronRoot ((2 : ℝ) • B) < 1 := by
    rw [Matrix.perronRoot_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hpow_zero : Tendsto (fun i : ℕ ↦ ((2 : ℝ) • B) ^ i) atTop (𝓝 0) :=
    Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ2B
  have hvec_zero : Tendsto (fun i : ℕ ↦ (((2 : ℝ) • B) ^ i) *ᵥ |x₀ - xStar|) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M *ᵥ |x₀ - xStar|) :=
      continuous_id.matrix_mulVec (continuous_const (y := |x₀ - xStar|))
    have h := (hcont.tendsto (0 : Matrix ι ι ℝ)).comp hpow_zero
    rw [Function.comp_def, Matrix.zero_mulVec] at h
    exact h
  have hlim : Tendsto (gnmSeq A b x₀) atTop (𝓝 xStar) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    have hsub_zero : Tendsto (fun i ↦ gnmSeq A b x₀ i j - xStar j) atTop (𝓝 0) :=
      squeeze_zero_norm (fun i ↦ by rw [Real.norm_eq_abs]; exact hpow_abs i j)
        (tendsto_pi_nhds.mp hvec_zero j)
    simpa using hsub_zero.add (tendsto_const_nhds (x := xStar j))
  exact ⟨hlim, (isAVESolution_and_eventually_eq_of_tendsto_gnmSeq hdef hlim).2⟩

/-! ### 4. Separation between `‖A⁻¹‖` and `Matrix.perronRoot A⁻¹.entrywiseAbs` -/

/-- The `n × n` unit upper-triangular matrix with `1` on the main diagonal, `-1` strictly above
the diagonal, and `0` strictly below the diagonal. -/
def example2Matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i = j then 1 else if i < j then -1 else 0

/-- Definitional expansion of `example2Matrix`. -/
theorem example2Matrix_def (n : ℕ) :
    example2Matrix n = fun i j ↦ if i = j then 1 else if i < j then -1 else 0 := by
  rfl

/-- Explicit inverse of `example2Matrix n`: `1` on the diagonal, `2 ^ (j - i - 1)` for `i < j`,
and `0` for `j < i`. -/
def example2MatrixInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i = j then 1 else if (i : ℕ) < (j : ℕ) then (2 : ℝ) ^ ((j : ℕ) - (i : ℕ) - 1) else 0

/-- Definitional expansion of `example2MatrixInv`. -/
theorem example2MatrixInv_def (n : ℕ) :
    example2MatrixInv n =
      fun (i j : Fin n) ↦
        if i = j then 1
        else if (i : ℕ) < (j : ℕ) then (2 : ℝ) ^ ((j : ℕ) - (i : ℕ) - 1) else 0 := by
  rfl

private lemma example2Matrix_apply (n : ℕ) (i j : Fin n) :
    example2Matrix n i j = if i = j then 1 else if i < j then -1 else 0 :=
  rfl

private lemma example2MatrixInv_apply (n : ℕ) (i j : Fin n) :
    example2MatrixInv n i j =
      if i = j then 1 else if (i : ℕ) < (j : ℕ) then (2 : ℝ) ^ ((j : ℕ) - (i : ℕ) - 1) else 0 :=
  rfl

private lemma geom_sum_two_pow : ∀ m : ℕ, (∑ t ∈ Finset.range m, (2 : ℝ) ^ t) = (2 : ℝ) ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, geom_sum_two_pow m, pow_succ]
    ring

/-- Right-inverse identity `example2Matrix n * example2MatrixInv n = 1` for every `n : ℕ`. -/
theorem example2Matrix_mul_example2MatrixInv (n : ℕ) :
    example2Matrix n * example2MatrixInv n = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij_eq | hji
  · have hij_ne : i ≠ j := Fin.ne_of_val_ne hij.ne
    rw [Matrix.one_apply_ne hij_ne]
    let m : ℕ := (j : ℕ) - (i : ℕ) - 1
    have hm_rel : (j : ℕ) = (i : ℕ) + 1 + m := by omega
    have hsplit : ∑ k : Fin n, example2Matrix n i k * example2MatrixInv n k j =
        example2Matrix n i i * example2MatrixInv n i j +
          (example2Matrix n i j * example2MatrixInv n j j +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)),
              example2Matrix n i k * example2MatrixInv n k j) := by
      have hmem_i : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      rw [← Finset.add_sum_erase _ _ hmem_i]
      congr 1
      have hmem_j : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hmem_j]
      congr 1
      symm
      refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
      · obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne hk2.ne,
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne hk1.ne', Finset.mem_univ k⟩⟩
      · obtain ⟨hk_ne_j, hk_er_i⟩ := Finset.mem_erase.mp hk
        obtain ⟨hk_ne_i, _⟩ := Finset.mem_erase.mp hk_er_i
        have hnot_mid : ¬ ((i : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)) := fun hmid ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmid⟩)
        rcases lt_trichotomy (k : ℕ) (i : ℕ) with hki | hki_eq | hik
        · have hik_not : ¬ (i < k) := not_lt.mpr hki.le
          simp [example2Matrix_apply, hk_ne_i.symm, hik_not]
        · exact absurd (Fin.ext hki_eq) hk_ne_i
        · have hkj_not : ¬ ((k : ℕ) < (j : ℕ)) := fun hkj ↦ hnot_mid ⟨hik, hkj⟩
          simp [example2MatrixInv_apply, hk_ne_j, hkj_not]
    rw [hsplit]
    have hterm_i : example2Matrix n i i * example2MatrixInv n i j = (2 : ℝ) ^ m := by
      simp [example2Matrix_apply, example2MatrixInv_apply, hij_ne, hij, m]
    have hterm_j : example2Matrix n i j * example2MatrixInv n j j = -1 := by
      have hij_fin : i < j := hij
      simp [example2Matrix_apply, example2MatrixInv_apply, hij_ne, hij_fin]
    have hmid_sum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) < (k : ℕ) ∧ (k : ℕ) < (j : ℕ)),
            example2Matrix n i k * example2MatrixInv n k j) =
          -(∑ t ∈ Finset.range m, (2 : ℝ) ^ t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ ↦ (j : ℕ) - (k : ℕ) - 1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨_, _, hk₁2⟩ := Finset.mem_filter.mp hk₁
        obtain ⟨_, _, hk₂2⟩ := Finset.mem_filter.mp hk₂
        ext
        omega
      · intro t ht
        rw [Finset.mem_range] at ht
        let val : ℕ := (j : ℕ) - 1 - t
        have hval_lt : val < n := lt_of_lt_of_le (by omega) j.isLt
        refine ⟨⟨val, hval_lt⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp [val]; omega, by dsimp [val]; omega⟩
        · dsimp [val]; omega
      · intro k hk
        obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
        have hik_ne : i ≠ k := Fin.ne_of_val_ne hk1.ne
        have hik_fin : i < k := hk1
        have hkj_ne : k ≠ j := Fin.ne_of_val_ne hk2.ne
        simp [example2Matrix_apply, example2MatrixInv_apply, hik_ne, hik_fin, hkj_ne, hk2]
    rw [hterm_i, hterm_j, hmid_sum, geom_sum_two_pow m]
    ring
  · have hij : i = j := Fin.ext hij_eq
    subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · simp [example2Matrix_apply, example2MatrixInv_apply]
    · intro k _ hki
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
      · have hik_not : ¬ (i < k) := not_lt.mpr hlt.le
        simp [example2Matrix_apply, hki.symm, hik_not]
      · have hki_not : ¬ ((k : ℕ) < (i : ℕ)) := not_lt.mpr hgt.le
        simp [example2MatrixInv_apply, hki, hki_not]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · have hij_ne : i ≠ j := Fin.ne_of_val_ne hji.ne'
    rw [Matrix.one_apply_ne hij_ne]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · have hkj_gt : (j : ℕ) < (k : ℕ) := lt_of_lt_of_le hji hik
      have hkj_ne : k ≠ j := Fin.ne_of_val_ne hkj_gt.ne'
      have hkj_not : ¬ ((k : ℕ) < (j : ℕ)) := not_lt.mpr hkj_gt.le
      simp [example2MatrixInv_apply, hkj_ne, hkj_not]
    · have hki : (k : ℕ) < (i : ℕ) := Nat.lt_of_not_ge hik
      have hik_ne : i ≠ k := Fin.ne_of_val_ne hki.ne'
      have hik_not : ¬ (i < k) := not_lt.mpr hki.le
      simp [example2Matrix_apply, hik_ne, hik_not]

/-- `example2Matrix n` is nonsingular for every `n : ℕ`. -/
theorem isUnit_example2Matrix (n : ℕ) : IsUnit (example2Matrix n) := by
  have hdet : (example2Matrix n * example2MatrixInv n).det = 1 := by
    rw [example2Matrix_mul_example2MatrixInv, Matrix.det_one]
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- The inverse of `example2Matrix n` equals `example2MatrixInv n`. -/
theorem inv_example2Matrix (n : ℕ) : (example2Matrix n)⁻¹ = example2MatrixInv n :=
  Matrix.inv_eq_right_inv (example2Matrix_mul_example2MatrixInv n)

/-- For every nonzero dimension `n`, the entrywise absolute value of `(example2Matrix n)⁻¹` has
spectral radius `1`. -/
theorem perronRoot_entrywiseAbs_inv_example2Matrix (n : ℕ) [NeZero n] :
    Matrix.perronRoot (example2Matrix n)⁻¹.entrywiseAbs = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [inv_example2Matrix]
  have hnn : (example2MatrixInv n).entrywiseAbs.IsEntrywiseNonneg :=
    Matrix.entrywiseAbs_isEntrywiseNonneg _
  have htri : (example2MatrixInv n).entrywiseAbs.IsUpperTriangular := by
    intro i j hij
    have hij_val : (j : ℕ) < (i : ℕ) := hij
    have hij_ne : i ≠ j := hij.ne'
    have hij_not : ¬ ((i : ℕ) < (j : ℕ)) := not_lt.mpr hij_val.le
    simp [Matrix.entrywiseAbs_apply, example2MatrixInv_apply, hij_ne, hij_not]
  rw [Matrix.perronRoot_of_isUpperTriangular hnn htri]
  have hdiag : ∀ i : Fin n, (example2MatrixInv n).entrywiseAbs i i = 1 := fun i ↦ by
    simp [Matrix.entrywiseAbs_apply, example2MatrixInv_apply]
  refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hdiag i).le) ?_
  have h0 : (example2MatrixInv n).entrywiseAbs ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos n⟩ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ (example2MatrixInv n).entrywiseAbs i i) :=
    Finset.le_sup' (f := fun i : Fin n ↦ (example2MatrixInv n).entrywiseAbs i i)
      (Finset.mem_univ ⟨0, NeZero.pos n⟩)
  rwa [hdiag] at h0

open scoped Matrix.Norms.L2Operator in
/-- For every nonzero dimension `n`, acting by `(example2Matrix n)⁻¹` on the last standard basis
vector `eLast` yields Euclidean norm strictly larger than `2 ^ ((n : ℤ) - 2)`, providing the lower
bound `2 ^ ((n : ℤ) - 2) < ‖(example2Matrix n)⁻¹‖`. -/
theorem l2_opNorm_inv_example2Matrix_gt (n : ℕ) [NeZero n] :
    let eLast : Fin n → ℝ := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
    (2 : ℝ) ^ ((n : ℤ) - 2) < ‖WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)‖ ∧
      ‖WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)‖ ≤ ‖(example2Matrix n)⁻¹‖ := by
  intro eLast
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have heLast_eq : eLast = Pi.single iLast 1 := rfl
  have hcol : ∀ i : Fin n, ((example2Matrix n)⁻¹ *ᵥ eLast) i = example2MatrixInv n i iLast := by
    intro i
    rw [inv_example2Matrix]
    change ∑ j : Fin n, example2MatrixInv n i j * eLast j = example2MatrixInv n i iLast
    rw [Finset.sum_eq_single iLast]
    · rw [heLast_eq, Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [heLast_eq, Pi.single_eq_of_ne hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ iLast) h
  have heLast_norm : ‖WithLp.toLp 2 eLast‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 eLast‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single iLast]
      · simp [heLast_eq]
      · intro j _ hj
        simp [heLast_eq, Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ iLast) h
    have hnn : 0 ≤ ‖WithLp.toLp 2 eLast‖ := norm_nonneg _
    nlinarith
  have hle_op : ‖WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)‖ ≤ ‖(example2Matrix n)⁻¹‖ := by
    calc ‖WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (example2Matrix n)⁻¹ (WithLp.toLp 2 eLast)‖ := rfl
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (example2Matrix n)⁻¹‖ * ‖WithLp.toLp 2 eLast‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(example2Matrix n)⁻¹‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, heLast_norm, mul_one]
  refine ⟨?_, hle_op⟩
  have hpow_pos : 0 < (2 : ℝ) ^ ((n : ℤ) - 2) := zpow_pos (by norm_num) _
  rw [← sq_lt_sq₀ hpow_pos.le (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  have hn_pos : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    have hval : ((example2Matrix 1)⁻¹ *ᵥ eLast) iLast = 1 := by
      rw [hcol]
      simp [example2MatrixInv_apply]
    have hsum :
        (∑ i : Fin 1, ((WithLp.toLp 2 ((example2Matrix 1)⁻¹ *ᵥ eLast)).ofLp i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single iLast]
      · rw [WithLp.ofLp_toLp, hval]
        norm_num
      · intro j _ hj; exact absurd (Subsingleton.elim j iLast) hj
      · intro h; exact absurd (Finset.mem_univ iLast) h
    rw [hsum]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    let iZero : Fin n := ⟨0, hn_pos⟩
    have hne : iZero ≠ iLast := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [iZero, iLast] at hv
      omega
    have hlt : (iZero : ℕ) < (iLast : ℕ) := by dsimp [iZero, iLast]; omega
    have hval0 : ((example2Matrix n)⁻¹ *ᵥ eLast) iZero = (2 : ℝ) ^ (n - 2) := by
      have hexp : (iLast : ℕ) - (iZero : ℕ) - 1 = n - 2 := by
        dsimp [iZero, iLast]; omega
      rw [hcol, example2MatrixInv_apply]
      simp [hne, hlt, hexp]
    have hvalLast : ((example2Matrix n)⁻¹ *ᵥ eLast) iLast = 1 := by
      rw [hcol]
      simp [example2MatrixInv_apply]
    have hpair_le :
        ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp iZero) ^ 2 +
          ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp iLast) ^ 2 ≤
          ∑ i : Fin n, ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp i) ^ 2 := by
      have hpair_eq :
          ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp iZero) ^ 2 +
            ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp iLast) ^ 2 =
            ∑ i ∈ ({iZero, iLast} : Finset (Fin n)),
              ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp i) ^ 2 := by
        rw [Finset.sum_pair hne]
      rw [hpair_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hzpow_eq : (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ (n - 2) := by
      have hcast : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
      rw [hcast, zpow_natCast]
    rw [hzpow_eq]
    have h0_sq : ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp iZero) ^ 2 =
        ((2 : ℝ) ^ (n - 2)) ^ 2 := by
      rw [WithLp.ofLp_toLp, hval0]
    have hL_sq : ((WithLp.toLp 2 ((example2Matrix n)⁻¹ *ᵥ eLast)).ofLp iLast) ^ 2 = 1 := by
      rw [WithLp.ofLp_toLp, hvalLast, one_pow]
    linarith

/-! ### 5. Concrete `Fin 3` joint non-vacuity witness -/

open scoped Matrix.Norms.L2Operator in
/-- Concrete `3 × 3` non-diagonal witness `A = ![![5, -1, 0], ![0, 5, -1], ![0, 0, 5]]` jointly
inhabiting the hypotheses of both convergence theorems (`IsUnit A`, `¬ Matrix.IsDiag A`,
`‖A⁻¹‖ < 1 / 3`, and `Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3`). -/
theorem exists_fin3_convergence_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : Fin 3 → ℝ),
      IsUnit A ∧ ¬ Matrix.IsDiag A ∧ ‖A⁻¹‖ < 1 / 3 ∧
        Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3 ∧
        IsGNMWellDefined A b x₀ ∧
        ∃! xStar : Fin 3 → ℝ, IsAVESolution A b xStar := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let A : Matrix (Fin 3) (Fin 3) ℝ := (5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - N
  let Ainv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 / 5 : ℝ), 1 / 25, 1 / 125], ![0, 1 / 5, 1 / 25], ![0, 0, 1 / 5]]
  have hmul : A * Ainv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, N, Ainv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hA : IsUnit A := by
    have hdet : (A * Ainv).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)
  have hAinv : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hmul
  have hnotDiag : ¬ Matrix.IsDiag A := by
    intro hD
    have h01 : A 0 1 = 0 := hD (by decide)
    have h01_val : A 0 1 = -1 := by simp [A, N]
    linarith
  have hAinv_nn : Ainv.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Ainv]
  have habs_eq : A⁻¹.entrywiseAbs = Ainv := by
    rw [hAinv]
    exact Matrix.entrywiseAbs_eq_self_of_isEntrywiseNonneg hAinv_nn
  have htri : Ainv.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Ainv]
  have hρ : Matrix.perronRoot A⁻¹.entrywiseAbs < 1 / 3 := by
    rw [habs_eq, Matrix.perronRoot_of_isUpperTriangular hAinv_nn htri]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ Ainv i i) = 1 / 5 := by
      refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_) ?_
      · fin_cases i <;> simp [Ainv]
      · exact Finset.le_sup' (f := fun i : Fin 3 ↦ Ainv i i) (Finset.mem_univ 0)
    rw [hsup]
    norm_num
  have hnorm : ‖A⁻¹‖ < 1 / 3 := by
    have hbound : ‖Ainv‖ ≤ 31 / 125 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
      have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) Ainv x).ofLp 0 =
          (1 / 5) * x.ofLp 0 + (1 / 25) * x.ofLp 1 + (1 / 125) * x.ofLp 2 := by
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Ainv]
      have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) Ainv x).ofLp 1 =
          (1 / 5) * x.ofLp 1 + (1 / 25) * x.ofLp 2 := by
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Ainv]
      have h2 : (Matrix.toEuclideanCLM (𝕜 := ℝ) Ainv x).ofLp 2 = (1 / 5) * x.ofLp 2 := by
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Ainv]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
      have hnonneg :
          0 ≤ (186 / 15625 : ℝ) * (x.ofLp 0) ^ 2 + (56 / 15625) * (x.ofLp 1) ^ 2 +
            (155 / 15625) * (x.ofLp 2) ^ 2 + (1 / 125) * (x.ofLp 0 - x.ofLp 1) ^ 2 +
            (1 / 625) * (x.ofLp 0 - x.ofLp 2) ^ 2 +
            (26 / 3125) * (x.ofLp 1 - x.ofLp 2) ^ 2 := by positivity
      have hid :
          ((31 / 125 : ℝ) ^ 2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2)) -
            (((1 / 5) * x.ofLp 0 + (1 / 25) * x.ofLp 1 + (1 / 125) * x.ofLp 2) ^ 2 +
              ((1 / 5) * x.ofLp 1 + (1 / 25) * x.ofLp 2) ^ 2 +
              ((1 / 5) * x.ofLp 2) ^ 2) =
            (186 / 15625 : ℝ) * (x.ofLp 0) ^ 2 + (56 / 15625) * (x.ofLp 1) ^ 2 +
              (155 / 15625) * (x.ofLp 2) ^ 2 + (1 / 125) * (x.ofLp 0 - x.ofLp 1) ^ 2 +
              (1 / 625) * (x.ofLp 0 - x.ofLp 2) ^ 2 +
              (26 / 3125) * (x.ofLp 1 - x.ofLp 2) ^ 2 := by ring
      linarith
    rw [hAinv]
    linarith
  obtain ⟨hdef, hexu, _⟩ :=
    gnmSeq_converges_of_l2_opNorm_inv_lt_one_third hA hnorm ![(1 : ℝ), -2, 3] ![(0 : ℝ), 0, 0]
  exact ⟨A, ![(1 : ℝ), -2, 3], ![(0 : ℝ), 0, 0], hA, hnotDiag, hnorm, hρ, hdef, hexu⟩

end Papers.arxiv_2401_12407
