module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.Defs
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complexity Analysis, Rank-Revealing Tridiagonalization, and Karcher Mean (`§6–§7`)

Formalization of Sections `§6` and `§7` of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `§6.1–§6.3` Best-case (`eq:best_cost`), real-eigenvalue-dependent (`eq:cost_alpha`,
  `eq:alpha_polynomial`), and worst-case (`eq:worst_cost`) cubic flop counts, odd/even discrepancy
  and asymptotic `14/3 * n^3` limit, and global minimization of `alphaCostPoly` on `[0, 1]` at
  `alphaOptimal = (√33 - 5) / 8`.
* `§6.2` Remark `rem:low_rank`: tridiagonal rank-revealing inequality `(subdiagSupport T).card ≤
  T.rank`, kernel-dimension bound `n - dim ker`, and `(skewPart A).rank = 2 * p = n - r` for
  normal matrices in real Schur form.
* `§7` Karcher mean objective on `SO(n)` (`eq:karcher_mean`), orthogonal invariance, `exp` closure
  on skew-symmetric matrices in `SO(n)`, gradient step invariance (`eq:gradient_step`), connection
  to `eq_exp_of_orthogonalSchur` (paired `-1` eigenvalues via `θ = π`), one-step constant
  recovery, and a `3 × 3` witness.

## Main declarations

* `Papers.arxiv_2410_12421.bestCaseFlops`, `Papers.arxiv_2410_12421.best_case_flop_count`,
  `Papers.arxiv_2410_12421.best_case_flop_count_odd`,
  `Papers.arxiv_2410_12421.tendsto_best_case_flop_ratio`.
* `Papers.arxiv_2410_12421.costAlphaFlops`, `Papers.arxiv_2410_12421.alphaCostPoly`,
  `Papers.arxiv_2410_12421.cost_alpha_eq`, `Papers.arxiv_2410_12421.alphaOptimal`,
  `Papers.arxiv_2410_12421.alphaCostPoly_alphaOptimal_le`,
  `Papers.arxiv_2410_12421.alphaCostPoly_alphaOptimal_lt`,
  `Papers.arxiv_2410_12421.worstCaseFlops`, `Papers.arxiv_2410_12421.worst_case_flop_count`.
* `Papers.arxiv_2410_12421.subdiagSupport`,
  `Papers.arxiv_2410_12421.linearIndependent_cols_of_isTridiagonal`,
  `Papers.arxiv_2410_12421.card_subdiagSupport_le_rank_of_isTridiagonal`,
  `Papers.arxiv_2410_12421.card_subdiagSupport_orth_conj_le_sub_ker`,
  `Papers.arxiv_2410_12421.rank_skewPart_of_realNormalSchur`,
  `Papers.arxiv_2410_12421.card_subdiagSupport_skewPart_tridiag_le`.
* `Papers.arxiv_2410_12421.karcherObjective`,
  `Papers.arxiv_2410_12421.karcherObjective_conj_orth`,
  `Papers.arxiv_2410_12421.exp_skewSymm_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2410_12421.karcher_gradient_step_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2410_12421.karcher_gradient_step_of_orthogonalSchur`.

## Source correspondence

- `ELA9957.tex`, Sections `§6–§7` (`arXiv:2410.12421v1`):
  - `§6.1` (`subsec:best_complexity`, `eq:best_cost`): `bestCaseFlops`, `best_case_flop_count`,
    `best_case_flop_count_odd`, `best_case_flop_count_nat`, `tendsto_best_case_flop_ratio`.
  - `§6.2` (`subsec:oddity`, `eq:cost_alpha`, `eq:alpha_polynomial`): `costAlphaFlops`,
    `alphaCostPoly`, `cost_alpha_eq`, `alphaOptimal`, `alphaCostPoly_alphaOptimal_le`,
    `alphaCostPoly_alphaOptimal_lt`, `alphaCostPoly_alphaOptimal_lt_best`.
  - `§6.2` (`rem:low_rank`): `subdiagSupport`, `linearIndependent_cols_of_isTridiagonal`,
    `card_subdiagSupport_le_rank_of_isTridiagonal`,
    `card_subdiagSupport_orth_conj_le_sub_ker`, `rank_skewPart_of_realNormalSchur`,
    `card_subdiagSupport_skewPart_tridiag_le`.
  - `§6.3` (`subsec:worst_complexity`, `eq:worst_cost`): `worstCaseFlops`,
    `worst_case_flop_count`, `worstCaseFlops_eq`.
  - `§7` (`sec:karcher_mean`, `eq:karcher_mean`, `eq:gradient_step`): `karcherObjective`,
    `karcherObjective_conj_orth`, `exp_skewSymm_mem_specialOrthogonalGroup`,
    `karcher_gradient_step_mem_specialOrthogonalGroup`,
    `karcher_gradient_step_of_orthogonalSchur`, `karcher_gradient_step_const_eq`,
    `karcher_gradient_step_so3_paired_neg_one_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix

/-! ### 1. Complexity Analysis (`§6.1–§6.3`) -/

section ComplexityAnalysis

/-- Leading flop count `(8 / 3) * n^3 + 4 * n * p^2 + 2 * n^2 * p` in the best case
(`eq:best_cost`). -/
def bestCaseFlops (n p : ℝ) : ℝ :=
  (8 / 3 : ℝ) * n ^ 3 + 4 * n * p ^ 2 + 2 * n ^ 2 * p

/-- Definitional expansion of `bestCaseFlops`. -/
theorem bestCaseFlops_def (n p : ℝ) :
    bestCaseFlops n p = (8 / 3 : ℝ) * n ^ 3 + 4 * n * p ^ 2 + 2 * n ^ 2 * p := by rfl

/-- Exact best-case leading cubic flop identity when `n = 2 * p` (`eq:best_cost`). -/
theorem best_case_flop_count {n p : ℝ} (h : 2 * p = n) :
    (8 / 3 : ℝ) * n ^ 3 + 4 * n * p ^ 2 + 2 * n ^ 2 * p = (14 / 3 : ℝ) * n ^ 3 := by
  have hp : p = n / 2 := by linarith
  rw [hp]; ring

/-- Odd-dimension best-case flop count when `n = 2 * p + 1`, differing from `(14 / 3) * n^3`
by lower-order `O(n^2)` terms `-3 * n^2 + n`. -/
theorem best_case_flop_count_odd {n p : ℝ} (h : n = 2 * p + 1) :
    (8 / 3 : ℝ) * n ^ 3 + 4 * n * p ^ 2 + 2 * n ^ 2 * p =
      (14 / 3 : ℝ) * n ^ 3 - 3 * n ^ 2 + n := by
  have hp : p = (n - 1) / 2 := by linarith
  rw [hp]; ring

/-- Exact parity formula for `bestCaseFlops n (n / 2)` over `n : ℕ`. -/
theorem best_case_flop_count_nat (n : ℕ) :
    bestCaseFlops (n : ℝ) ((n / 2 : ℕ) : ℝ) =
      if Even n then (14 / 3 : ℝ) * (n : ℝ) ^ 3
      else (14 / 3 : ℝ) * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + (n : ℝ) := by
  rw [bestCaseFlops_def]
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [show (k + k) / 2 = k by omega]; apply best_case_flop_count; push_cast; ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    rw [show (2 * k + 1) / 2 = k by omega]; apply best_case_flop_count_odd; push_cast; ring

/-- The parity discrepancy between `bestCaseFlops n (n / 2)` and `(14 / 3) * n^3` is at most
`3 * n^2`. -/
theorem best_case_flop_count_nat_sub_le (n : ℕ) :
    |bestCaseFlops (n : ℝ) ((n / 2 : ℕ) : ℝ) - (14 / 3 : ℝ) * (n : ℝ) ^ 3| ≤
      3 * (n : ℝ) ^ 2 := by
  rw [best_case_flop_count_nat]
  split_ifs with hn
  · simp only [sub_self, abs_zero]; positivity
  · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [h0]; exact ⟨0, rfl⟩)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
    have h_nonneg : (n : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
    have hdiff : (14 / 3 : ℝ) * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + (n : ℝ) -
        (14 / 3 : ℝ) * (n : ℝ) ^ 3 = -(3 * (n : ℝ) ^ 2 - (n : ℝ)) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (sub_nonneg.mpr h_nonneg)]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

/-- Asymptotic equivalence `bestCaseFlops n (n / 2) ~ (14 / 3) * n^3` as `n → ∞`. -/
theorem tendsto_best_case_flop_ratio :
    Filter.Tendsto
      (fun n : ℕ ↦
        bestCaseFlops (n : ℝ) ((n / 2 : ℕ) : ℝ) / ((14 / 3 : ℝ) * (n : ℝ) ^ 3))
      Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (9 / 14 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (14 / 3 : ℝ) * (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_eq_abs, div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |bestCaseFlops (n : ℝ) ((n / 2 : ℕ) : ℝ) - (14 / 3 : ℝ) * (n : ℝ) ^ 3|
      ≤ 3 * (n : ℝ) ^ 2 := best_case_flop_count_nat_sub_le n
    _ = (9 / 14 : ℝ) / (n : ℝ) * ((14 / 3 : ℝ) * (n : ℝ) ^ 3) := by
      field_simp [hn_pos.ne']; ring

/-- Pessimistic leading cubic flop count in `n` and real-eigenvalue count `r`
(`eq:cost_alpha`). -/
def costAlphaFlops (n r : ℝ) : ℝ :=
  (8 / 3 : ℝ) * (n ^ 3 + r ^ 3) + n * (n - r) ^ 2 + n ^ 2 * (n - r) +
    2 * n ^ 2 * r + 4 * n * r ^ 2

/-- Definitional expansion of `costAlphaFlops`. -/
theorem costAlphaFlops_def (n r : ℝ) :
    costAlphaFlops n r = (8 / 3 : ℝ) * (n ^ 3 + r ^ 3) + n * (n - r) ^ 2 +
      n ^ 2 * (n - r) + 2 * n ^ 2 * r + 4 * n * r ^ 2 := by rfl

/-- Cubic complexity polynomial `(8 / 3) * α^3 + 5 * α^2 - α + 14 / 3`
(`eq:alpha_polynomial`). -/
def alphaCostPoly (α : ℝ) : ℝ := (8 / 3 : ℝ) * α ^ 3 + 5 * α ^ 2 - α + 14 / 3

/-- Definitional expansion of `alphaCostPoly`. -/
theorem alphaCostPoly_def (α : ℝ) :
    alphaCostPoly α = (8 / 3 : ℝ) * α ^ 3 + 5 * α ^ 2 - α + 14 / 3 := by rfl

/-- Reduction of `costAlphaFlops n r` to `alphaCostPoly α * n^3` when `r = α * n`
(`eq:cost_alpha`, `eq:alpha_polynomial`). -/
theorem cost_alpha_eq {n r α : ℝ} (hr : r = α * n) :
    costAlphaFlops n r = alphaCostPoly α * n ^ 3 := by
  rw [hr, costAlphaFlops_def, alphaCostPoly_def]; ring

/-- Optimal real-eigenvalue proportion `α* = (√33 - 5) / 8 ≈ 0.093` minimizing
`alphaCostPoly` on `[0, 1]` (`§6.2`). -/
def alphaOptimal : ℝ := (Real.sqrt 33 - 5) / 8

/-- Definitional expansion of `alphaOptimal`. -/
theorem alphaOptimal_def : alphaOptimal = (Real.sqrt 33 - 5) / 8 := by rfl

/-- `0 < alphaOptimal`. -/
theorem alphaOptimal_pos : 0 < alphaOptimal := by
  rw [alphaOptimal_def]
  have h : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `alphaOptimal < 1`. -/
theorem alphaOptimal_lt_one : alphaOptimal < 1 := by
  rw [alphaOptimal_def]
  have h : Real.sqrt 33 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Exact factorization of `alphaCostPoly α - alphaCostPoly alphaOptimal` at the critical
point `alphaOptimal`. -/
theorem alphaCostPoly_sub_alphaOptimal (α : ℝ) :
    alphaCostPoly α - alphaCostPoly alphaOptimal =
      (1 / 3 : ℝ) * (α - alphaOptimal) ^ 2 * (8 * α + 5 + 2 * Real.sqrt 33) := by
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hcu : Real.sqrt 33 ^ 3 = 33 * Real.sqrt 33 := by rw [pow_succ, hsq]
  rw [alphaCostPoly_def, alphaCostPoly_def, alphaOptimal_def]
  ring_nf; rw [hcu, hsq]; ring

/-- Global minimum of `alphaCostPoly` on `[0, 1]` at `alphaOptimal`. -/
theorem alphaCostPoly_alphaOptimal_le :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, alphaCostPoly alphaOptimal ≤ alphaCostPoly α := by
  intro α hα
  have hpos : 0 < 8 * α + 5 + 2 * Real.sqrt 33 := by
    linarith [hα.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 33)]
  have hdiff : 0 ≤ alphaCostPoly α - alphaCostPoly alphaOptimal := by
    rw [alphaCostPoly_sub_alphaOptimal]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hpos.le
  linarith

/-- Strict minimality of `alphaOptimal` for `alphaCostPoly` on `[0, 1]`. -/
theorem alphaCostPoly_alphaOptimal_lt :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ alphaOptimal →
      alphaCostPoly alphaOptimal < alphaCostPoly α := by
  intro α hα hne
  have hpos : 0 < 8 * α + 5 + 2 * Real.sqrt 33 := by
    linarith [hα.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 33)]
  have hdiff : 0 < alphaCostPoly α - alphaCostPoly alphaOptimal := by
    rw [alphaCostPoly_sub_alphaOptimal]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hpos
  linarith

/-- The optimal complexity coefficient `alphaCostPoly alphaOptimal` is strictly below `14 / 3`. -/
theorem alphaCostPoly_alphaOptimal_lt_best :
    alphaCostPoly alphaOptimal < 14 / 3 := by
  have h0 : alphaCostPoly 0 = 14 / 3 := by simp [alphaCostPoly_def]
  rw [← h0]
  exact alphaCostPoly_alphaOptimal_lt 0 ⟨le_rfl, zero_le_one⟩ alphaOptimal_pos.ne

/-- Leading cubic flop sum in the worst case (`eq:worst_cost`). -/
def worstCaseFlops (n : ℝ) : ℝ :=
  (8 / 3 + 1 : ℝ) * n ^ 3 + (4 * n ^ 3 + 14 / 3 * n ^ 3 + 2 * n ^ 3)

/-- Definitional expansion of `worstCaseFlops`. -/
theorem worstCaseFlops_def (n : ℝ) :
    worstCaseFlops n = (8 / 3 + 1 : ℝ) * n ^ 3 +
      (4 * n ^ 3 + 14 / 3 * n ^ 3 + 2 * n ^ 3) := by rfl

/-- Exact worst-case leading cubic flop identity `(43 / 3) * n^3` (`§6.3`). -/
theorem worst_case_flop_count (n : ℝ) :
    (8 / 3 + 1 : ℝ) * n ^ 3 + (4 * n ^ 3 + 14 / 3 * n ^ 3 + 2 * n ^ 3) =
      (43 / 3 : ℝ) * n ^ 3 := by ring

/-- `worstCaseFlops n` equals `(43 / 3) * n^3`. -/
theorem worstCaseFlops_eq (n : ℝ) : worstCaseFlops n = (43 / 3 : ℝ) * n ^ 3 :=
  worst_case_flop_count n

end ComplexityAnalysis

/-! ### 2. Exact-Arithmetic Rank-Revealing Tridiagonalization (`rem:low_rank`) -/

section RankRevealingTridiagonal

/-- Support of the strict first subdiagonal of `T : Matrix (Fin n) (Fin n) ℝ`, i.e., indices
`i : Fin (n - 1)` with `T (i + 1) i ≠ 0` (`rem:low_rank`). -/
def subdiagSupport {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) ↦ T ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ≠ 0

/-- Definitional characterization of `subdiagSupport`. -/
theorem subdiagSupport_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    subdiagSupport T =
      Finset.univ.filter fun i : Fin (n - 1) ↦ T ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ≠ 0 :=
  by rfl

/-- Membership criterion for `subdiagSupport`. -/
@[simp]
theorem mem_subdiagSupport_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {i : Fin (n - 1)} :
    i ∈ subdiagSupport T ↔ T ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ≠ 0 := by
  simp [subdiagSupport_def]

/-- In any real tridiagonal matrix `T`, the columns indexed by `subdiagSupport T` are linearly
independent over `ℝ`, because each such column `i` is nonzero in row `i + 1` while all earlier
columns `k < i` vanish in row `i + 1` (`rem:low_rank`). -/
theorem linearIndependent_cols_of_isTridiagonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsTridiagonal) :
    LinearIndependent ℝ (fun i : subdiagSupport T ↦ T.col ⟨i.1.1, by omega⟩) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  let t : Finset (subdiagSupport T) := s.filter fun x ↦ g x ≠ 0
  let vals : Finset (Fin (n - 1)) := t.image Subtype.val
  obtain ⟨m, hm_t, hm_eq⟩ := Finset.mem_image.mp
    (Finset.max'_mem vals ⟨i.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hgi⟩)⟩)
  have hm_s : m ∈ s := (Finset.mem_filter.mp hm_t).1
  have hrow := congrFun hg ⟨m.1.1 + 1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
    at hrow
  have hsum_single :
      (∑ x ∈ s, g x * T ⟨m.1.1 + 1, by omega⟩ ⟨x.1.1, by omega⟩) =
        g m * T ⟨m.1.1 + 1, by omega⟩ ⟨m.1.1, by omega⟩ := by
    rw [Finset.sum_eq_single m]
    · intro x hx hxm
      by_cases hgx : g x = 0
      · simp [hgx]
      · have hx_le : x.1 ≤ m.1 := by
          rw [hm_eq]
          exact Finset.le_max' vals x.1
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hgx⟩))
        have hx_lt : x.1 < m.1 := lt_of_le_of_ne hx_le fun h ↦ hxm (Subtype.ext h)
        have hzero : T ⟨m.1.1 + 1, by omega⟩ ⟨x.1.1, by omega⟩ = 0 :=
          (Matrix.isTridiagonal_iff.mp hT) ⟨m.1.1 + 1, by omega⟩ ⟨x.1.1, by omega⟩
            (Or.inr (by dsimp; omega))
        simp [hzero]
    · exact fun hms ↦ absurd hm_s hms
  rw [hsum_single] at hrow
  exact (mul_eq_zero.mp hrow).elim (Finset.mem_filter.mp hm_t).2
    (mem_subdiagSupport_iff.mp m.2)

/-- A tridiagonal matrix `T` has rank at least the number of nonzero subdiagonal entries
(`rem:low_rank`). -/
theorem card_subdiagSupport_le_rank_of_isTridiagonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsTridiagonal) : (subdiagSupport T).card ≤ T.rank := by
  rw [← Fintype.card_coe (subdiagSupport T),
    ← finrank_span_eq_card (linearIndependent_cols_of_isTridiagonal hT),
    Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.1.1, by omega⟩, rfl⟩

/-- Orthogonal conjugation preserves matrix rank. -/
theorem rank_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    (Qᵀ * A * Q).rank = A.rank := by
  have hQ_det : IsUnit Q.det :=
    Matrix.isUnit_det_of_right_inverse ((mem_orthogonalGroup_iff _ _).mp hQ)
  have hQT_det : IsUnit Qᵀ.det := by simpa using hQ_det
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Q _ hQ_det,
    Matrix.rank_mul_eq_right_of_isUnit_det Qᵀ A hQT_det]

/-- Any orthogonal tridiagonalization `Qᵀ * Ω * Q` of `Ω` has at most
`n - dim ker Ω` nonzero subdiagonal entries (`rem:low_rank`). -/
theorem card_subdiagSupport_orth_conj_le_sub_ker {n : ℕ} {Q Ω : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (hT : (Qᵀ * Ω * Q).IsTridiagonal) :
    (subdiagSupport (Qᵀ * Ω * Q)).card ≤ n - Module.finrank ℝ (LinearMap.ker Ω.mulVecLin) := by
  have hcard := card_subdiagSupport_le_rank_of_isTridiagonal hT
  rw [rank_conj_orthogonal hQ Ω] at hcard
  have hrn := LinearMap.finrank_range_add_finrank_ker Ω.mulVecLin
  rw [← Matrix.rank, Module.finrank_fin_fun] at hrn
  omega

private def swapOuterBlockEquiv (p r : ℕ) :
    Fin p ⊕ Fin r ⊕ Fin p ≃ Fin p ⊕ Fin r ⊕ Fin p where
  toFun := Sum.elim (fun j ↦ Sum.inr (Sum.inr j)) (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl)
  invFun := Sum.elim (fun j ↦ Sum.inr (Sum.inr j)) (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl)
  left_inv x := by rcases x with j | k | j <;> rfl
  right_inv x := by rcases x with j | k | j <;> rfl

private lemma skewPart_conj {n : Type*} [Fintype n] (Q M : Matrix n n ℝ) :
    skewPart (Q * M * Qᵀ) = Q * skewPart M * Qᵀ := by
  rw [skewPart_def, skewPart_def, transpose_mul, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc Q Mᵀ Qᵀ, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul]

/-- If `A` is a normal matrix with real normal Schur decomposition `(p, r, e, Q, lam, θ, μ)`
(`0 < lam j`, `θ j ∈ (0, π)`), then `skewPart A` has rank `2 * p`, kernel dimension `r`, and
`Fintype.card n - r = 2 * p` (`rem:low_rank`). -/
theorem rank_skewPart_of_realNormalSchur {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    (skewPart A).rank = 2 * p ∧
      Module.finrank ℝ (LinearMap.ker (skewPart A).mulVecLin) = r ∧
      Fintype.card n - r = 2 * p := by
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  have hb_ne : ∀ j : Fin p, b j ≠ 0 := fun j ↦
    mul_ne_zero (hlam j).ne' (Real.sin_pos_of_mem_Ioo (hθ j)).ne'
  have hskew_sub : ∀ M : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ,
      skewPart (M.submatrix e.symm e.symm) = (skewPart M).submatrix e.symm e.symm := fun M ↦ by
    ext x y; simp [skewPart_apply]
  let S₀ : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ :=
    realNormalSchurBlock 0 b (0 : Fin r → ℝ)
  have hskew : skewPart A = Q * S₀.submatrix e.symm e.symm * Qᵀ := by
    rw [hA, skewPart_conj, hskew_sub, realNormalSchurBlock_skewPart]
  have hQT_orth : Qᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hQ
  have hrank_skew : (skewPart A).rank = S₀.rank := by
    have hconj := rank_conj_orthogonal hQT_orth (S₀.submatrix e.symm e.symm)
    rw [transpose_transpose] at hconj
    rw [hskew, hconj, Matrix.rank_submatrix]
  let d : Fin p ⊕ Fin r ⊕ Fin p → ℝ := Sum.elim (-b) (Sum.elim 0 b)
  have hdiag_eq : S₀.submatrix id (swapOuterBlockEquiv p r) = Matrix.diagonal d := by
    ext (i | k | i) (j | l | j)
    · by_cases hij : i = j <;> simp [S₀, swapOuterBlockEquiv, d, hij]
    all_goals simp [S₀, swapOuterBlockEquiv, d, diagonal_apply, eq_comm]
  have hrank_blk : S₀.rank = 2 * p := by
    have hr1 : S₀.rank = (S₀.submatrix id (swapOuterBlockEquiv p r)).rank :=
      (Matrix.rank_submatrix S₀ (Equiv.refl _) (swapOuterBlockEquiv p r)).symm
    rw [hr1, hdiag_eq, Matrix.rank_diagonal]
    let e_nz : {x : Fin p ⊕ Fin r ⊕ Fin p // d x ≠ 0} ≃ Fin p ⊕ Fin p :=
      { toFun := fun x ↦ match hx : x.1 with
          | Sum.inl j => Sum.inl j
          | Sum.inr (Sum.inl _) => absurd (by simp [d, hx] : d x.1 = 0) x.2
          | Sum.inr (Sum.inr j) => Sum.inr j
        invFun := Sum.elim (fun j ↦ ⟨Sum.inl j, by simp [d, hb_ne j]⟩)
          (fun j ↦ ⟨Sum.inr (Sum.inr j), by simp [d, hb_ne j]⟩)
        left_inv := by rintro ⟨j | k | j, hx⟩ <;> [rfl; exact absurd (by simp [d]) hx; rfl]
        right_inv := by rintro (j | j) <;> rfl }
    rw [Fintype.card_congr e_nz, Fintype.card_sum, Fintype.card_fin]; ring
  have hrank : (skewPart A).rank = 2 * p := hrank_skew.trans hrank_blk
  have hcard_n : Fintype.card n = 2 * p + r := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]; ring
  have hrn := LinearMap.finrank_range_add_finrank_ker (skewPart A).mulVecLin
  rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, hcard_n] at hrn
  exact ⟨hrank, by omega, by omega⟩

/-- For a normal matrix `A` with `r` real eigenvalues and `p` conjugate complex pairs
(`2 * p + r = n`), any orthogonal tridiagonalization `Qtildeᵀ * skewPart A * Qtilde` has at most
`n - r = 2 * p` nonzero subdiagonal entries (`rem:low_rank`). -/
theorem card_subdiagSupport_skewPart_tridiag_le {n p r : ℕ}
    (e : Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n) {Q A Qtilde : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hQtilde : Qtilde ∈ orthogonalGroup (Fin n) ℝ)
    (hT : (Qtildeᵀ * skewPart A * Qtilde).IsTridiagonal) :
    (subdiagSupport (Qtildeᵀ * skewPart A * Qtilde)).card ≤ n - r ∧ n - r = 2 * p := by
  obtain ⟨_, hker, hnr⟩ := rank_skewPart_of_realNormalSchur e hQ hlam hθ hA
  have hle := card_subdiagSupport_orth_conj_le_sub_ker hQtilde hT
  rw [hker] at hle
  rw [Fintype.card_fin] at hnr
  exact ⟨hle, hnr⟩

end RankRevealingTridiagonal

/-! ### 3. Riemannian Barycenter / Karcher Mean and Gradient Descent (`§7`) -/

section KarcherObjective

open scoped Matrix.Norms.Frobenius

/-- Karcher / Fréchet objective `(1 / 2) * ∑ i, ‖L i‖_F^2` evaluated on a family of chosen real
matrix logarithms `L i` satisfying `exp (L i) = X_iᵀ * X` (`eq:karcher_mean`). -/
def karcherObjective {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (logs : Fin N → Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ‖logs i‖ ^ 2

/-- Definitional expansion of `karcherObjective`. -/
theorem karcherObjective_def {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (logs : Fin N → Matrix n n ℝ) :
    karcherObjective logs = (1 / 2 : ℝ) * ∑ i : Fin N, ‖logs i‖ ^ 2 := by rfl

/-- `karcherObjective` vanishes at `0`. -/
@[simp]
theorem karcherObjective_zero {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ} :
    karcherObjective (0 : Fin N → Matrix n n ℝ) = 0 := by
  simp [karcherObjective_def]

/-- `karcherObjective` is always nonnegative. -/
theorem karcherObjective_nonneg {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (logs : Fin N → Matrix n n ℝ) : 0 ≤ karcherObjective logs := by
  rw [karcherObjective_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Orthogonal conjugation `L i ↦ Q iᵀ * L i * Q i` preserves `karcherObjective`. -/
theorem karcherObjective_conj_orth {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    {Q L : Fin N → Matrix n n ℝ} (hQ : ∀ i : Fin N, Q i ∈ orthogonalGroup n ℝ) :
    karcherObjective (fun i ↦ (Q i)ᵀ * L i * Q i) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ‖L i‖ ^ 2 := by
  rw [karcherObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQT_orth : (Q i)ᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp (hQ i)
  have hnorm := Matrix.frobenius_norm_unitary_conj (𝕜 := ℝ) ⟨(Q i)ᵀ, hQT_orth⟩ (L i)
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hnorm
  rw [hnorm]

/-- Orthogonal conjugation `L i ↦ Q i * L i * Q iᵀ` (`eq:log_normal`) preserves
`karcherObjective`. -/
theorem karcherObjective_mul_conj_transpose {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    {Q L : Fin N → Matrix n n ℝ} (hQ : ∀ i : Fin N, Q i ∈ orthogonalGroup n ℝ) :
    karcherObjective (fun i ↦ Q i * L i * (Q i)ᵀ) = karcherObjective L := by
  rw [karcherObjective_def, karcherObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm := Matrix.frobenius_norm_unitary_conj (𝕜 := ℝ) ⟨Q i, hQ i⟩ (L i)
  simp only [conjTranspose_eq_transpose_of_trivial] at hnorm
  rw [hnorm]

end KarcherObjective

section KarcherGradientStep

/-- The matrix exponential of any real skew-symmetric matrix `K` (`Kᵀ = -K`) belongs to
`Matrix.specialOrthogonalGroup n ℝ`. -/
theorem exp_skewSymm_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : Kᵀ = -K) :
    NormedSpace.exp K ∈ specialOrthogonalGroup n ℝ := by
  rw [mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hK]
    exact Matrix.exp_mul_exp_neg K
  · have hdiag : ∀ i : n, K i i = 0 := fun i ↦ by
      have hi := congrFun (congrFun hK i) i
      simp only [transpose_apply, Matrix.neg_apply] at hi
      linarith
    have htr : K.trace = 0 := by simp [Matrix.trace, hdiag]
    rw [Matrix.det_exp, htr, NormedSpace.exp_zero]

/-- If `Xc ∈ SO(n)` (`N > 0`) and each logarithm `L i` is skew-symmetric (`(L i)ᵀ = -L i`), then
the Riemannian gradient descent iterate `Xc * exp (- (1 / N) * ∑ i, L i)` (`eq:gradient_step`)
remains in `SO(n)`. -/
theorem karcher_gradient_step_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} (_hN : 0 < N) {Xc : Matrix n n ℝ} (hXc : Xc ∈ specialOrthogonalGroup n ℝ)
    {L : Fin N → Matrix n n ℝ} (hL : ∀ i : Fin N, (L i)ᵀ = -L i) :
    Xc * NormedSpace.exp (-((N : ℝ)⁻¹ • ∑ i : Fin N, L i)) ∈ specialOrthogonalGroup n ℝ := by
  let K : Matrix n n ℝ := -((N : ℝ)⁻¹ • ∑ i : Fin N, L i)
  have hK : Kᵀ = -K := by
    simp only [K, transpose_neg, transpose_smul, transpose_sum, hL, Finset.sum_neg_distrib,
      smul_neg, neg_neg]
  exact mul_mem hXc (exp_skewSymm_mem_specialOrthogonalGroup hK)

/-- Connection between `eq_exp_of_orthogonalSchur` (`eq:log_normal`) and the Riemannian gradient
descent step `eq:gradient_step` on `SO(n)`: when each relative rotation `X_iᵀ * Xc` admits an
orthogonal real normal Schur decomposition with `1`-eigenvalues on `Fin (r i)` (and paired
`-1` eigenvalues via `θ = π`), `L i = Q i * block(0, θ i, 0) * Q iᵀ` is skew-symmetric,
exponentiates to `X_iᵀ * Xc`, and keeps the Riemannian gradient iterate inside `SO(n)`. -/
theorem karcher_gradient_step_of_orthogonalSchur {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} (hN : 0 < N) {Xc : Matrix n n ℝ} (hXc : Xc ∈ specialOrthogonalGroup n ℝ)
    (X : Fin N → Matrix n n ℝ)
    {p r : Fin N → ℕ} (e : ∀ i : Fin N, Fin (p i) ⊕ Fin (r i) ⊕ Fin (p i) ≃ n)
    {Q : Fin N → Matrix n n ℝ} (hQ : ∀ i : Fin N, Q i ∈ orthogonalGroup n ℝ)
    (θ : ∀ i : Fin N, Fin (p i) → ℝ)
    (hrel : ∀ i : Fin N, (X i)ᵀ * Xc =
      Q i * (realNormalSchurBlock (fun j ↦ Real.cos (θ i j))
        (fun j ↦ Real.sin (θ i j)) (fun _ : Fin (r i) ↦ (1 : ℝ))).submatrix
          (e i).symm (e i).symm * (Q i)ᵀ) :
    let L : Fin N → Matrix n n ℝ := fun i ↦
      Q i * (realNormalSchurBlock 0 (θ i) (0 : Fin (r i) → ℝ)).submatrix
        (e i).symm (e i).symm * (Q i)ᵀ
    (∀ i : Fin N, (L i)ᵀ = -L i) ∧
    (∀ i : Fin N, NormedSpace.exp (L i) = (X i)ᵀ * Xc) ∧
    Xc * NormedSpace.exp (-((N : ℝ)⁻¹ • ∑ i : Fin N, L i)) ∈ specialOrthogonalGroup n ℝ := by
  intro L
  have hL_skew : ∀ i : Fin N, (L i)ᵀ = -L i := fun i ↦ by
    have hblk : (realNormalSchurBlock 0 (θ i) (0 : Fin (r i) → ℝ))ᵀ =
        -realNormalSchurBlock 0 (θ i) (0 : Fin (r i) → ℝ) := by
      rw [← realNormalSchurBlock_skewPart (0 : Fin (p i) → ℝ) (θ i) (0 : Fin (r i) → ℝ),
        transpose_skewPart]
    have hsub : (-realNormalSchurBlock 0 (θ i) (0 : Fin (r i) → ℝ)).submatrix
        (e i).symm (e i).symm =
        -((realNormalSchurBlock 0 (θ i) (0 : Fin (r i) → ℝ)).submatrix
          (e i).symm (e i).symm) := by ext r s; rfl
    dsimp [L]
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_submatrix, hblk, hsub,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hL_exp : ∀ i : Fin N, NormedSpace.exp (L i) = (X i)ᵀ * Xc := fun i ↦
    (eq_exp_of_orthogonalSchur (e i) (hQ i)
      (logμ := (0 : Fin (r i) → ℝ)) (fun _ ↦ Real.exp_zero) (hrel i)).1.symm
  exact ⟨hL_skew, hL_exp, karcher_gradient_step_mem_specialOrthogonalGroup hN hXc hL_skew⟩

/-- Consistency check for `eq:gradient_step`: when `N > 0` and every sample has the same
skew-symmetric logarithm `L₀` with `exp L₀ = X₀ᵀ * Xc` (`X₀, Xc ∈ O(n)`), a single Riemannian
gradient step recovers `X₀` exactly. -/
theorem karcher_gradient_step_const_eq {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} (hN : 0 < N) {X₀ Xc L₀ : Matrix n n ℝ}
    (hX₀ : X₀ ∈ orthogonalGroup n ℝ) (hXc : Xc ∈ orthogonalGroup n ℝ)
    (hexp : NormedSpace.exp L₀ = X₀ᵀ * Xc) :
    Xc * NormedSpace.exp (-((N : ℝ)⁻¹ • ∑ _ : Fin N, L₀)) = X₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have havg : (N : ℝ)⁻¹ • ∑ _ : Fin N, L₀ = L₀ := by
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N L₀, smul_smul,
      inv_mul_cancel₀ hN_ne, one_smul]
  have hXcT : Xcᵀ * Xc = 1 := (mem_orthogonalGroup_iff' _ _).mp hXc
  have hXc_mul : Xc * Xcᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hXc
  have hinv : (Xcᵀ * X₀) * (X₀ᵀ * Xc) = 1 := by
    calc (Xcᵀ * X₀) * (X₀ᵀ * Xc) = Xcᵀ * (X₀ * X₀ᵀ) * Xc := by simp only [Matrix.mul_assoc]
      _ = Xcᵀ * Xc := by rw [(mem_orthogonalGroup_iff _ _).mp hX₀, Matrix.mul_one]
      _ = 1 := hXcT
  have hexp_neg : NormedSpace.exp (-L₀) = Xcᵀ * X₀ := by
    calc NormedSpace.exp (-L₀) = 1 * NormedSpace.exp (-L₀) := (Matrix.one_mul _).symm
      _ = ((Xcᵀ * X₀) * (X₀ᵀ * Xc)) * NormedSpace.exp (-L₀) := by rw [hinv]
      _ = (Xcᵀ * X₀) * (NormedSpace.exp L₀ * NormedSpace.exp (-L₀)) := by
          rw [hexp, Matrix.mul_assoc]
      _ = Xcᵀ * X₀ := by rw [Matrix.exp_mul_exp_neg, Matrix.mul_one]
  rw [havg, hexp_neg, ← Matrix.mul_assoc, hXc_mul, Matrix.one_mul]

/-- Non-vacuity witness on `SO(3)`: a `3 × 3` rotation `X₀ = diag(-1, 1, -1)` with a paired `-1`
eigenvalue represented via `θ = π` satisfies `karcher_gradient_step_of_orthogonalSchur`. -/
theorem karcher_gradient_step_so3_paired_neg_one_witness :
    let e : Fin 1 ⊕ Fin 1 ⊕ Fin 1 ≃ Fin 3 := finThreeBlockEquiv (by norm_num)
    let X₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      (realNormalSchurBlock (fun _ ↦ Real.cos Real.pi) (fun _ ↦ Real.sin Real.pi)
        (fun _ ↦ (1 : ℝ))).submatrix e.symm e.symm
    let Xc : Matrix (Fin 3) (Fin 3) ℝ := 1
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      1 * (realNormalSchurBlock 0 (fun _ ↦ Real.pi) (0 : Fin 1 → ℝ)).submatrix
        e.symm e.symm * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
    X₀ = diagonal ![-1, 1, -1] ∧ X₀ ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      Lᵀ = -L ∧ NormedSpace.exp L = X₀ᵀ * Xc ∧
      Xc * NormedSpace.exp (-((1 : ℝ)⁻¹ • L)) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  intro e X₀ Xc L
  have he0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr (by rw [finThreeBlockEquiv_inl]; rfl)
  have he1 : e.symm 1 = Sum.inr (Sum.inl 0) :=
    e.symm_apply_eq.mpr (by rw [finThreeBlockEquiv_inr_inl]; rfl)
  have he2 : e.symm 2 = Sum.inr (Sum.inr 0) :=
    e.symm_apply_eq.mpr (by rw [finThreeBlockEquiv_inr_inr]; rfl)
  have hX₀_diag : X₀ = diagonal ![-1, 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₀, submatrix_apply, he0, he1, he2]
  have hX₀_so : X₀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [hX₀_diag, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [Fin.prod_univ_three]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hrel : ∀ _ : Fin 1, X₀ᵀ * Xc =
      1 * (realNormalSchurBlock (fun _ ↦ Real.cos Real.pi) (fun _ ↦ Real.sin Real.pi)
        (fun _ : Fin 1 ↦ (1 : ℝ))).submatrix e.symm e.symm * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
    fun _ ↦ by
      rw [hX₀_diag]; ext i j
      fin_cases i <;> fin_cases j <;> simp [Xc, submatrix_apply, he0, he1, he2]
  obtain ⟨hL_skew, hL_exp, hstep⟩ := karcher_gradient_step_of_orthogonalSchur (n := Fin 3)
    Nat.one_pos (one_mem (specialOrthogonalGroup (Fin 3) ℝ)) (fun _ ↦ X₀)
    (fun _ ↦ e) (fun _ ↦ one_mem (orthogonalGroup (Fin 3) ℝ)) (fun _ _ ↦ Real.pi) hrel
  exact ⟨hX₀_diag, hX₀_so, hL_skew 0, hL_exp 0, by simpa [L, Xc] using hstep⟩

/-- Karcher objective evaluated directly on sample matrices `X : Fin N → Matrix n n ℝ` at `Xc`
given skew-symmetric logarithms `L i` satisfying `exp (L i) = (X i)ᵀ * Xc` (`eq:karcher_mean`). -/
def karcherObjectiveOfOrthogonal {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (X : Fin N → Matrix n n ℝ) (Xc : Matrix n n ℝ)
    (L : Fin N → Matrix n n ℝ) (_hL : ∀ i : Fin N, NormedSpace.exp (L i) = (X i)ᵀ * Xc) : ℝ :=
  karcherObjective L

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `karcherObjectiveOfOrthogonal`. -/
theorem karcherObjectiveOfOrthogonal_def {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (X : Fin N → Matrix n n ℝ) (Xc : Matrix n n ℝ)
    (L : Fin N → Matrix n n ℝ) (hL : ∀ i : Fin N, NormedSpace.exp (L i) = (X i)ᵀ * Xc) :
    karcherObjectiveOfOrthogonal X Xc L hL = (1 / 2 : ℝ) * ∑ i : Fin N, ‖L i‖ ^ 2 := by
  rfl

end KarcherGradientStep

end Papers.arxiv_2410_12421
