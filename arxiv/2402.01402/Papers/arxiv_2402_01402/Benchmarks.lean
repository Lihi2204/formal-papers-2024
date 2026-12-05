module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Papers.arxiv_2402_01402.SDREAndTwoBoxes

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerical Benchmarks, Academic SDRE Verification, and Allen–Cahn Equilibria

Lean 4 formalization of the numerical test suites, evaluation metrics, analytical benchmark
properties, academic optimal control example, and finite-difference Allen–Cahn system from
Section 4 (`\label{sec:NE}`, Eqs. `\label{eq:test_error}`, lines 589–1138) of
Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised learning
techniques for the approximation of high dimensional functions and feedback control*
(`arXiv:2402.01402v1`).

## Main declarations

* Error metrics (lines 596–608):
  `Papers.arxiv_2402_01402.Benchmarks.relL2Error`,
  `Papers.arxiv_2402_01402.Benchmarks.relL2Error_nonneg`,
  `Papers.arxiv_2402_01402.Benchmarks.relL2Error_eq_zero_iff`,
  `Papers.arxiv_2402_01402.Benchmarks.relL2Error_smul`,
  `Papers.arxiv_2402_01402.Benchmarks.costError`,
  `Papers.arxiv_2402_01402.Benchmarks.costError_nonneg`,
  `Papers.arxiv_2402_01402.Benchmarks.costError_eq_zero_iff`.
* Subsection 4.1 (`\label{low_rank_test}`, lines 626–644):
  `Papers.arxiv_2402_01402.Benchmarks.lowRankExpSum`,
  `Papers.arxiv_2402_01402.Benchmarks.highRankExpProd`,
  `Papers.arxiv_2402_01402.Benchmarks.lowRankExpSum_eq_prod`,
  `Papers.arxiv_2402_01402.Benchmarks.lowRankExpSum_mem_Icc`,
  `Papers.arxiv_2402_01402.Benchmarks.highRankExpProd_mem_Icc_unitCube`,
  `Papers.arxiv_2402_01402.Benchmarks.highRankExpProd_mem_Icc_twoCube`.
* Subsection 4.2 (`\label{subsec:reg_test}`, lines 735–744):
  `Papers.arxiv_2402_01402.Benchmarks.regularityTestFun`,
  `Papers.arxiv_2402_01402.Benchmarks.continuous_regularityTestFun`,
  `Papers.arxiv_2402_01402.Benchmarks.regularityTestFun_pure_quad`,
  `Papers.arxiv_2402_01402.Benchmarks.not_differentiableAt_regularityTestFun_kink`.
* Subsection 4.3 (`\label{dyn_academic}`,
  lines 848–932):
  `Papers.arxiv_2402_01402.Benchmarks.academicStageCost`,
  `Papers.arxiv_2402_01402.Benchmarks.hjbResidual_academic_eq_zero`,
  `Papers.arxiv_2402_01402.Benchmarks.academicDiagonalQ`,
  `Papers.arxiv_2402_01402.Benchmarks.academicDiagonalP`,
  `Papers.arxiv_2402_01402.Benchmarks.academic_sdre_algebraic_eq`,
  `Papers.arxiv_2402_01402.Benchmarks.academic_sdreFeedback_eq_neg_gradV`,
  `Papers.arxiv_2402_01402.Benchmarks.academic_literal_formula_eq_neg_quarter_gradV`,
  `Papers.arxiv_2402_01402.Benchmarks.academicGaussianValueFun`,
  `Papers.arxiv_2402_01402.Benchmarks.academicGaussianValueFun_eq_quadForm`.
* Subsection 4.4 (`\label{y0_fourier}`, lines 980–1138):
  `Papers.arxiv_2402_01402.Benchmarks.neumannLaplacian1D`,
  `Papers.arxiv_2402_01402.Benchmarks.neumannLaplacian1D_isSymm`,
  `Papers.arxiv_2402_01402.Benchmarks.dotProduct_neumannLaplacian1D_mulVec_eq`,
  `Papers.arxiv_2402_01402.Benchmarks.allenCahnMatrix`,
  `Papers.arxiv_2402_01402.Benchmarks.allenCahnDrift`,
  `Papers.arxiv_2402_01402.Benchmarks.allenCahnDrift_zero`,
  `Papers.arxiv_2402_01402.Benchmarks.allenCahnDrift_ones`,
  `Papers.arxiv_2402_01402.Benchmarks.allenCahnJacobianZero_mulVec_ones`,
  `Papers.arxiv_2402_01402.Benchmarks.dotProduct_allenCahnJacobianOnes_mulVec_lt_zero`,
  `Papers.arxiv_2402_01402.Benchmarks.allenCahnFourierIC`,
  `Papers.arxiv_2402_01402.Benchmarks.abs_allenCahnFourierIC_le_of_beta_three`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Section 4 (`\label{eq:test_error}`, lines 596–608): `relL2Error`, `costError`, and properties.
  - Subsection 4.1 (`\label{low_rank_test}`, lines 626–644): `lowRankExpSum`, `highRankExpProd`,
    rank-1 product factorization, and hypercube range bounds.
  - Subsection 4.2 (`\label{subsec:reg_test}`, lines 735–744): `regularityTestFun`, continuity,
    quadratic specialization, and localized non-differentiability at `y₁`.
  - Subsection 4.3 (`\label{dyn_academic}`,
    lines 848–932): `academicStageCost`, HJB verification, diagonal SDRE factorization, line-908
    factor discrepancy witness, and `academicGaussianValueFun`.
  - Subsection 4.4 (`\label{y0_fourier}`, lines 980–1138): `neumannLaplacian1D`,
    `allenCahnMatrix`, `allenCahnDrift`, equilibrium stability/instability, and
    `allenCahnFourierIC`.

## Formalization Notes

* Subsection 4.3 (line 908): for `R = (1/2) I_d` and `P(x) = (1/2) diag(∂_{x_i} V / x_i)`,
  `sdreFeedback` gives `-R⁻¹ Bᵀ P(x) x = -2 P(x) x = -∇V(x)` (matching `\label{optc}`), whereas
  line 908 prints `-(1/2) P(x) x = -(1/4) ∇V` (`academic_sdreFeedback_eq_neg_gradV`,
  `academic_literal_formula_eq_neg_quarter_gradV`).
-/

public section

namespace Papers.arxiv_2402_01402.Benchmarks

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Topology

/-! ### 1. Discrete Relative `ℓ²` Error and Trajectory Cost Error -/

section ErrorMetrics

/-- The **relative discrete `ℓ²` approximation error**
`√((∑ j, (y j - s j) ^ 2) / ∑ j, y j ^ 2)` between target values `y` and surrogate
predictions `s`. -/
@[expose] noncomputable def relL2Error {ι : Type*} [Fintype ι] (y s : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ j : ι, (y j - s j) ^ 2) / ∑ j : ι, y j ^ 2)

/-- Definitional formula for `Benchmarks.relL2Error`. -/
theorem relL2Error_def {ι : Type*} [Fintype ι] (y s : ι → ℝ) :
    relL2Error y s = Real.sqrt ((∑ j : ι, (y j - s j) ^ 2) / ∑ j : ι, y j ^ 2) := rfl

/-- `Benchmarks.relL2Error` is always nonnegative. -/
theorem relL2Error_nonneg {ι : Type*} [Fintype ι] (y s : ι → ℝ) :
    0 ≤ relL2Error y s :=
  Real.sqrt_nonneg _

/-- Exact recovery (`s = y`) yields zero relative `ℓ²` error. -/
@[simp]
theorem relL2Error_self {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    relL2Error y y = 0 := by
  simp [relL2Error_def]

/-- **Zero-error characterization**: when the target vector `y` has at least one nonzero entry,
`relL2Error y s = 0` holds if and only if `s = y`. -/
theorem relL2Error_eq_zero_iff {ι : Type*} [Fintype ι] {y s : ι → ℝ} (hy : ∃ j : ι, y j ≠ 0) :
    relL2Error y s = 0 ↔ s = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ relL2Error_self y⟩
  have hnum_nn : 0 ≤ ∑ j : ι, (y j - s j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hden_pos : 0 < ∑ j : ι, y j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := hy
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  rw [relL2Error_def, Real.sqrt_eq_zero (div_nonneg hnum_nn hden_pos.le),
    div_eq_zero_iff] at h
  have hsum_zero : ∑ j : ι, (y j - s j) ^ 2 = 0 := h.resolve_right hden_pos.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at hsum_zero
  ext j
  have hj := sq_eq_zero_iff.mp (hsum_zero j (Finset.mem_univ j))
  linarith

/-- **Scale invariance of `relL2Error`**: rescaling both `y` and `s` by any nonzero scalar `c`
leaves `relL2Error` unchanged. -/
theorem relL2Error_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0) (y s : ι → ℝ) :
    relL2Error (c • y) (c • s) = relL2Error y s := by
  rw [relL2Error_def, relL2Error_def]
  congr 1
  have hnum : (∑ j : ι, ((c • y) j - (c • s) j) ^ 2) = c ^ 2 * ∑ j : ι, (y j - s j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hden : (∑ j : ι, (c • y) j ^ 2) = c ^ 2 * ∑ j : ι, y j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **Positive-scale invariance of `relL2Error`**. -/
theorem relL2Error_smul_of_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) (y s : ι → ℝ) :
    relL2Error (c • y) (c • s) = relL2Error y s :=
  relL2Error_smul hc.ne' y s

/-- The **total-cost discrepancy** `|cost_SDRE x - cost_surr x|` at initial condition `x`
(Section 4, lines 605–608). -/
@[expose] def costError {α : Type*} (cost_SDRE cost_surr : α → ℝ) (x : α) : ℝ :=
  |cost_SDRE x - cost_surr x|

/-- Definitional formula for `Benchmarks.costError`. -/
theorem costError_def {α : Type*} (cost_SDRE cost_surr : α → ℝ) (x : α) :
    costError cost_SDRE cost_surr x = |cost_SDRE x - cost_surr x| := rfl

/-- Evaluation lemma for `Benchmarks.costError`. -/
@[simp, grind =]
theorem costError_apply {α : Type*} (cost_SDRE cost_surr : α → ℝ) (x : α) :
    costError cost_SDRE cost_surr x = |cost_SDRE x - cost_surr x| := rfl

/-- `Benchmarks.costError` is always nonnegative. -/
theorem costError_nonneg {α : Type*} (cost_SDRE cost_surr : α → ℝ) (x : α) :
    0 ≤ costError cost_SDRE cost_surr x :=
  abs_nonneg _

/-- `Benchmarks.costError` vanishes at `x` if and only if `cost_SDRE x = cost_surr x`. -/
theorem costError_eq_zero_iff {α : Type*} (cost_SDRE cost_surr : α → ℝ) (x : α) :
    costError cost_SDRE cost_surr x = 0 ↔ cost_SDRE x = cost_surr x := by
  rw [costError_def, abs_eq_zero, sub_eq_zero]

end ErrorMetrics

/-! ### 2. Subsection 4.1: Low-Rank vs. High-Rank Exponential Benchmarks -/

section LowVsHighRank

/-- Case (a) benchmark function of Subsection 4.1 (`\label{low_rank_test}`, line 635):
`f(x) = exp(-(∑_{i=1}^d x_i) / (2d))`. -/
@[expose] noncomputable def lowRankExpSum (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin d, x i) / (2 * (d : ℝ)))

/-- Definitional formula for `Benchmarks.lowRankExpSum`. -/
theorem lowRankExpSum_def (d : ℕ) (x : Fin d → ℝ) :
    lowRankExpSum d x = Real.exp (-(∑ i : Fin d, x i) / (2 * (d : ℝ))) := rfl

/-- Evaluation lemma for `Benchmarks.lowRankExpSum`. -/
@[simp, grind =]
theorem lowRankExpSum_apply (d : ℕ) (x : Fin d → ℝ) :
    lowRankExpSum d x = Real.exp (-(∑ i : Fin d, x i) / (2 * (d : ℝ))) := rfl

/-- Case (b)/(c) benchmark function of Subsection 4.1 (`\label{low_rank_test}`, lines 636–637):
`f(x) = exp(-∏_{i=1}^d x_i)`. -/
@[expose] noncomputable def highRankExpProd (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-∏ i : Fin d, x i)

/-- Definitional formula for `Benchmarks.highRankExpProd`. -/
theorem highRankExpProd_def (d : ℕ) (x : Fin d → ℝ) :
    highRankExpProd d x = Real.exp (-∏ i : Fin d, x i) := rfl

/-- Evaluation lemma for `Benchmarks.highRankExpProd`. -/
@[simp, grind =]
theorem highRankExpProd_apply (d : ℕ) (x : Fin d → ℝ) :
    highRankExpProd d x = Real.exp (-∏ i : Fin d, x i) := rfl

/-- **Exact rank-1 separation of variables for Case (a)** (Subsection 4.1, line 640):
for `0 < d`, `lowRankExpSum d x` factors as the univariate product
`∏ i : Fin d, Real.exp (-x i / (2 * d))`. -/
theorem lowRankExpSum_eq_prod {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    lowRankExpSum d x = ∏ i : Fin d, Real.exp (-x i / (2 * (d : ℝ))) := by
  have _ := hd
  rw [lowRankExpSum_def, ← Real.exp_sum]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (neg_div _ _).symm

/-- Sampling `lowRankExpSum d` on any tensor-product grid `grid` produces a rank-1 tensor train
(`AdmitsTTWithRanks (fun _ ↦ 1) _`). -/
theorem lowRankExpSum_grid_admitsTTWithRanks_one {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    (grid : (p : Fin d) → Fin (n p) → ℝ) :
    TensorTrain.AdmitsTTWithRanks (fun _ ↦ 1)
      (fun idx : (p : Fin d) → Fin (n p) ↦ lowRankExpSum d fun p ↦ grid p (idx p)) := by
  have heq : (fun idx : (p : Fin d) → Fin (n p) ↦ lowRankExpSum d fun p ↦ grid p (idx p)) =
      Matrix.outerProd (R := ℝ) fun p j ↦ Real.exp (-grid p j / (2 * (d : ℝ))) := by
    ext idx
    rw [lowRankExpSum_eq_prod hd, Matrix.outerProd_apply]
  rw [heq]
  exact TensorTrain.admitsTTWithRanks_outerProd _

/-- **Range bound for Case (a) on `[-1, 1]^d`**: `lowRankExpSum d x ∈ [exp(-1/2), exp(1/2)]`
for every `x ∈ [-1, 1]^d`. -/
theorem lowRankExpSum_mem_Icc (d : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    lowRankExpSum d x ∈ Set.Icc (Real.exp (-(1 / 2 : ℝ))) (Real.exp (1 / 2 : ℝ)) := by
  rw [lowRankExpSum_def, Set.mem_Icc]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, CharP.cast_eq_zero, mul_zero,
      div_zero]
    exact ⟨Real.exp_le_exp.mpr (by norm_num), Real.exp_le_exp.mpr (by norm_num)⟩
  · have hd_pos : 0 < (2 * (d : ℝ)) := by positivity
    have hsum_lo : -(d : ℝ) ≤ ∑ i : Fin d, x i := by
      calc -(d : ℝ) = ∑ _i : Fin d, (-1 : ℝ) := by simp
        _ ≤ ∑ i : Fin d, x i := Finset.sum_le_sum fun i _ ↦ (hx i).1
    have hsum_hi : ∑ i : Fin d, x i ≤ (d : ℝ) := by
      calc ∑ i : Fin d, x i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hx i).2
        _ = (d : ℝ) := by simp
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · rw [show -(1 / 2 : ℝ) = (-1 : ℝ) / 2 by norm_num, div_le_div_iff₀ (by norm_num) hd_pos]
      nlinarith
    · rw [div_le_div_iff₀ hd_pos (by norm_num)]
      nlinarith

/-- **Range bound for Case (b) on `[-1, 1]^d`**: `highRankExpProd d x ∈ [exp(-1), exp(1)]`
for every `x ∈ [-1, 1]^d`. -/
theorem highRankExpProd_mem_Icc_unitCube (d : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1) :
    highRankExpProd d x ∈ Set.Icc (Real.exp (-1)) (Real.exp 1) := by
  have habs : |∏ i : Fin d, x i| ≤ 1 := by
    rw [Finset.abs_prod]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.prod_univ_succ]
      have h0 : |x 0| ≤ 1 := abs_le.mpr (hx 0)
      have hrest : ∏ i : Fin d, |x i.succ| ≤ 1 := ih fun i ↦ hx i.succ
      have hnn : 0 ≤ ∏ i : Fin d, |x i.succ| := Finset.prod_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [abs_nonneg (x 0)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  rw [highRankExpProd_def, Set.mem_Icc]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- **Range bound for Case (c) on `[0, 2]^d`** (line 643):
`highRankExpProd d x ∈ [exp(-2^d), 1]` for every `x ∈ [0, 2]^d`. -/
theorem highRankExpProd_mem_Icc_twoCube (d : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 2) :
    highRankExpProd d x ∈ Set.Icc (Real.exp (-(2 : ℝ) ^ d)) 1 := by
  have hprod_nn : 0 ≤ ∏ i : Fin d, x i := Finset.prod_nonneg fun i _ ↦ (hx i).1
  have hprod_le : ∏ i : Fin d, x i ≤ (2 : ℝ) ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.prod_univ_succ, pow_succ']
      have h0 : x 0 ≤ 2 := (hx 0).2
      have hnn : 0 ≤ ∏ i : Fin d, x i.succ := Finset.prod_nonneg fun i _ ↦ (hx i.succ).1
      have hrest : ∏ i : Fin d, x i.succ ≤ (2 : ℝ) ^ d := ih (fun i ↦ hx i.succ) hnn
      nlinarith [(hx 0).1]
  rw [highRankExpProd_def, Set.mem_Icc, ← Real.exp_zero]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

end LowVsHighRank

/-! ### 3. Subsection 4.2: Regularity Test Family and Localized Kink -/

section RegularityTest

/-- The parametric regularity test family (`\label{subsec:reg_test}`, line 740)
`f(x) = λ₀ ‖x‖₂² + λ₁ ‖x - y₁‖₂ + λ₂ √‖x - y₂‖₂`, where `y₁ = (1/2, …, 1/2)` and
`y₂ = (-1/2, …, -1/2)`. -/
@[expose] noncomputable def regularityTestFun (d : ℕ) (lam₀ lam₁ lam₂ : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  lam₀ * ‖WithLp.toLp 2 x‖ ^ 2 +
    lam₁ * ‖WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))‖ +
    lam₂ * Real.sqrt ‖WithLp.toLp 2 (x - fun _ ↦ -(1 / 2 : ℝ))‖

/-- Definitional formula for `Benchmarks.regularityTestFun`. -/
theorem regularityTestFun_def (d : ℕ) (lam₀ lam₁ lam₂ : ℝ) (x : Fin d → ℝ) :
    regularityTestFun d lam₀ lam₁ lam₂ x =
      lam₀ * ‖WithLp.toLp 2 x‖ ^ 2 +
        lam₁ * ‖WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))‖ +
        lam₂ * Real.sqrt ‖WithLp.toLp 2 (x - fun _ ↦ -(1 / 2 : ℝ))‖ := rfl

/-- Evaluation lemma for `Benchmarks.regularityTestFun`. -/
@[simp, grind =]
theorem regularityTestFun_apply (d : ℕ) (lam₀ lam₁ lam₂ : ℝ) (x : Fin d → ℝ) :
    regularityTestFun d lam₀ lam₁ lam₂ x =
      lam₀ * ‖WithLp.toLp 2 x‖ ^ 2 +
        lam₁ * ‖WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))‖ +
        lam₂ * Real.sqrt ‖WithLp.toLp 2 (x - fun _ ↦ -(1 / 2 : ℝ))‖ := rfl

/-- Every function in the regularity test family is continuous on `Fin d → ℝ`. -/
theorem continuous_regularityTestFun (d : ℕ) (lam₀ lam₁ lam₂ : ℝ) :
    Continuous (regularityTestFun d lam₀ lam₁ lam₂) := by
  have htoLp : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 _
  have h0 : Continuous fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 2 :=
    (continuous_norm.comp htoLp).pow 2
  have h1 : Continuous fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))‖ :=
    continuous_norm.comp (htoLp.comp (continuous_id.sub continuous_const))
  have h2 : Continuous fun x : Fin d → ℝ ↦
      Real.sqrt ‖WithLp.toLp 2 (x - fun _ ↦ -(1 / 2 : ℝ))‖ :=
    Real.continuous_sqrt.comp
      (continuous_norm.comp (htoLp.comp (continuous_id.sub continuous_const)))
  exact ((continuous_const.mul h0).add (continuous_const.mul h1)).add (continuous_const.mul h2)

/-- For `(λ₀, λ₁, λ₂) = (1, 0, 0)`, `regularityTestFun` reduces to the squared Euclidean norm
`∑ i : Fin d, x i ^ 2`. -/
theorem regularityTestFun_pure_quad (d : ℕ) (x : Fin d → ℝ) :
    regularityTestFun d 1 0 0 x = ∑ i : Fin d, x i ^ 2 := by
  rw [regularityTestFun_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Non-differentiability at the localized kink `y₁ = (1/2, …, 1/2)`** (Subsection 4.2,
Figure 3, lines 755–758): for `0 < d`, `regularityTestFun d 0 (1 / 2) 0` is not Fréchet
differentiable at `y₁`. -/
theorem not_differentiableAt_regularityTestFun_kink {d : ℕ} (hd : 0 < d) :
    let y₁ : Fin d → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ¬DifferentiableAt ℝ (regularityTestFun d 0 (1 / 2) 0) y₁ := by
  intro y₁ hdiff
  have : NeZero d := ⟨hd.ne'⟩
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  let shift : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun u ↦ y₁ + e u
  have hshift_diff : DifferentiableAt ℝ shift 0 :=
    (differentiableAt_const y₁).add e.differentiableAt
  have hshift_zero : shift 0 = y₁ := by
    simp [shift]
  have hdiff_at : DifferentiableAt ℝ (regularityTestFun d 0 (1 / 2) 0) (shift 0) := by
    rwa [hshift_zero]
  have hcomp : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
      regularityTestFun d 0 (1 / 2) 0 (shift u)) 0 :=
    hdiff_at.comp 0 hshift_diff
  have hnorm_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖) =
      fun u : EuclideanSpace ℝ (Fin d) ↦ 2 * regularityTestFun d 0 (1 / 2) 0 (shift u) := by
    ext u
    have hsub : shift u - (fun _ ↦ (1 / 2 : ℝ)) = u.ofLp := by
      ext i
      simp [shift, y₁, e]
    simp only [regularityTestFun_def, zero_mul, zero_add, add_zero, hsub, WithLp.toLp_ofLp]
    ring
  have hnorm_diff : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖) 0 := by
    rw [hnorm_eq]
    exact hcomp.const_mul 2
  exact not_differentiableAt_norm_zero (E := EuclideanSpace ℝ (Fin d)) hnorm_diff

end RegularityTest

/-! ### 4. Subsection 4.3: Academic Optimal Control Example and Diagonal SDRE -/

section AcademicExample

/-- The inverse-designed stage cost `r(x) = (1 / 2) ‖∇V(x)‖₂²` for the academic optimal control
problem (Subsection 4.3, line 867). -/
@[expose] noncomputable def academicStageCost {n : Type*} [Fintype n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (gradV x)‖ ^ 2

/-- Definitional formula for `Benchmarks.academicStageCost`. -/
theorem academicStageCost_def {n : Type*} [Fintype n] (gradV : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) :
    academicStageCost gradV x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (gradV x)‖ ^ 2 := rfl

/-- Evaluation lemma for `Benchmarks.academicStageCost`. -/
@[simp, grind =]
theorem academicStageCost_apply {n : Type*} [Fintype n] (gradV : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) :
    academicStageCost gradV x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (gradV x)‖ ^ 2 := rfl

private lemma half_eye_inv {n : Type*} [Fintype n] [DecidableEq n] :
    ((1 / 2 : ℝ) • (1 : Matrix n n ℝ))⁻¹ = (2 : ℝ) • (1 : Matrix n n ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

/-- **Exact HJB verification for the academic inverse design** (Subsection 4.3, lines 864–868):
with `f = 0`, `B = I`, `R = (1 / 2) I`, and `r(x) = (1 / 2) ‖∇V(x)‖₂²`, the reduced HJB
residual vanishes identically. -/
theorem hjbResidual_academic_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    OptimalControl.hjbResidual 0 (fun _ ↦ (1 : Matrix n n ℝ)) (academicStageCost gradV)
      ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)) gradV x = 0 := by
  rw [OptimalControl.hjbResidual_def, academicStageCost_def, half_eye_inv,
    EuclideanSpace.norm_sq_eq]
  have hmul : (((1 : Matrix n n ℝ) * ((2 : ℝ) • (1 : Matrix n n ℝ)) * (1 : Matrix n n ℝ)ᵀ) *ᵥ
      gradV x) = (2 : ℝ) • gradV x := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  rw [Pi.zero_apply, dotProduct_zero, hmul, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Real.norm_eq_abs, abs_mul_abs_self, sq]
  ring

/-- The diagonal state-weight matrix `Q(x) = (1 / 2) diag((∂_{x_i} V(x))² / x_i²)` for the
academic SDRE representation (Subsection 4.3, lines 890–896). -/
@[expose] noncomputable def academicDiagonalQ {n : Type*} [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • Matrix.diagonal fun i ↦ gradV x i ^ 2 / x i ^ 2

/-- Definitional formula for `Benchmarks.academicDiagonalQ`. -/
theorem academicDiagonalQ_def {n : Type*} [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    academicDiagonalQ gradV x =
      (1 / 2 : ℝ) • Matrix.diagonal fun i ↦ gradV x i ^ 2 / x i ^ 2 := rfl

/-- The diagonal positive-root SDRE solution `P(x) = (1 / 2) diag(∂_{x_i} V(x) / x_i)`
(Subsection 4.3, lines 898–905). -/
@[expose] noncomputable def academicDiagonalP {n : Type*} [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • Matrix.diagonal fun i ↦ gradV x i / x i

/-- Definitional formula for `Benchmarks.academicDiagonalP`. -/
theorem academicDiagonalP_def {n : Type*} [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    academicDiagonalP gradV x =
      (1 / 2 : ℝ) • Matrix.diagonal fun i ↦ gradV x i / x i := rfl

/-- Away from the coordinate hyperplanes (`∀ i, x i ≠ 0`), `xᵀ Q(x) x` recovers the stage cost
`academicStageCost gradV x` (line 878). -/
theorem dotProduct_academicDiagonalQ_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) {x : n → ℝ} (hx : ∀ i : n, x i ≠ 0) :
    x ⬝ᵥ (academicDiagonalQ gradV x *ᵥ x) = academicStageCost gradV x := by
  rw [academicDiagonalQ_def, academicStageCost_def, EuclideanSpace.norm_sq_eq,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi : x i ≠ 0 := hx i
  field_simp [hxi]

/-- **Algebraic SDRE satisfaction** (Subsection 4.3, line 884):
`-2 • (P(x) * P(x)) + Q(x) = 0` holds pointwise for `academicDiagonalP` and
`academicDiagonalQ`. -/
theorem academic_sdre_algebraic_eq {n : Type*} [Fintype n] [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    -(2 : ℝ) • (academicDiagonalP gradV x * academicDiagonalP gradV x) +
      academicDiagonalQ gradV x = 0 := by
  rw [academicDiagonalP_def, academicDiagonalQ_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.diagonal_mul_diagonal, smul_smul, smul_smul]
  have hdiag : (Matrix.diagonal fun i : n ↦ (gradV x i / x i) * (gradV x i / x i)) =
      Matrix.diagonal fun i : n ↦ gradV x i ^ 2 / x i ^ 2 := by
    congr 1
    ext i
    ring
  rw [hdiag, ← add_smul,
    show -(2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by norm_num, zero_smul]

/-- **Exactness of SDRE feedback vs. optimal HJB feedback** (Subsection 4.3, lines 906–910):
when `∀ i, x i ≠ 0`, `OptimalControl.sdreFeedback` with `P = academicDiagonalP gradV` equals
`-gradV x`, matching `OptimalControl.optimalFeedback`. -/
theorem academic_sdreFeedback_eq_neg_gradV {n : Type*} [Fintype n] [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) {x : n → ℝ} (hx : ∀ i : n, x i ≠ 0) :
    OptimalControl.sdreFeedback (fun _ ↦ (1 : Matrix n n ℝ))
        ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)) (academicDiagonalP gradV) x = -gradV x ∧
      -gradV x = OptimalControl.optimalFeedback (fun _ ↦ (1 : Matrix n n ℝ))
        ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)) gradV x := by
  refine ⟨?_, ?_⟩
  · rw [OptimalControl.sdreFeedback_def, half_eye_inv, academicDiagonalP_def,
      Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, Matrix.neg_mulVec]
    ext i
    have hxi : x i ≠ 0 := hx i
    simp only [Pi.neg_apply, Matrix.mulVec_diagonal]
    field_simp [hxi]
  · rw [OptimalControl.optimalFeedback_def, half_eye_inv]
    ext i
    simp only [Pi.neg_apply, Pi.smul_apply, Matrix.transpose_one, Matrix.one_mulVec,
      Matrix.smul_mulVec, smul_eq_mul]
    ring

/-- **Line-908 printed formula discrepancy witness**: the literal expression
`-(1 / 2) • (P(x) *ᵥ x)` printed on line 908 evaluates to `-(1 / 4) • gradV x` (differing from
the true optimal feedback `-gradV x` whenever `gradV x ≠ 0`). -/
theorem academic_literal_formula_eq_neg_quarter_gradV {n : Type*} [Fintype n] [DecidableEq n]
    (gradV : (n → ℝ) → (n → ℝ)) {x : n → ℝ} (hx : ∀ i : n, x i ≠ 0) :
    -(1 / 2 : ℝ) • (academicDiagonalP gradV x *ᵥ x) = -(1 / 4 : ℝ) • gradV x ∧
      (gradV x ≠ 0 → -(1 / 2 : ℝ) • (academicDiagonalP gradV x *ᵥ x) ≠ -gradV x) := by
  have hval : -(1 / 2 : ℝ) • (academicDiagonalP gradV x *ᵥ x) = -(1 / 4 : ℝ) • gradV x := by
    rw [academicDiagonalP_def, Matrix.smul_mulVec, smul_smul]
    ext i
    have hxi : x i ≠ 0 := hx i
    simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    field_simp [hxi]
    ring
  refine ⟨hval, fun hne heq ↦ ?_⟩
  rw [hval] at heq
  have hzero : (3 / 4 : ℝ) • gradV x = 0 := by
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  rcases smul_eq_zero.mp hzero with hc | hg
  · norm_num at hc
  · exact hne hg

/-- The Gaussian-modulated quadratic value function (`\label{eq:vf_academic}`, line 917)
`V(x) = ‖x‖₂² (exp(-‖x - μ₁‖₂² / σ₁²) + exp(-‖x - μ₂‖₂² / σ₂²))`. -/
@[expose] noncomputable def academicGaussianValueFun (d : ℕ) (μ₁ μ₂ : Fin d → ℝ) (σ₁ σ₂ : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖ ^ 2 *
    (Real.exp (-‖WithLp.toLp 2 (x - μ₁)‖ ^ 2 / σ₁ ^ 2) +
      Real.exp (-‖WithLp.toLp 2 (x - μ₂)‖ ^ 2 / σ₂ ^ 2))

/-- Definitional formula for `Benchmarks.academicGaussianValueFun`. -/
theorem academicGaussianValueFun_def (d : ℕ) (μ₁ μ₂ : Fin d → ℝ) (σ₁ σ₂ : ℝ)
    (x : Fin d → ℝ) :
    academicGaussianValueFun d μ₁ μ₂ σ₁ σ₂ x =
      ‖WithLp.toLp 2 x‖ ^ 2 *
        (Real.exp (-‖WithLp.toLp 2 (x - μ₁)‖ ^ 2 / σ₁ ^ 2) +
          Real.exp (-‖WithLp.toLp 2 (x - μ₂)‖ ^ 2 / σ₂ ^ 2)) := rfl

/-- **State-dependent quadratic factorization of `academicGaussianValueFun`**
(Subsection 4.3, lines 920–928): `V(x) = x ⬝ᵥ (P_quad(x) *ᵥ x)` where `P_quad(x)` is the scalar
multiple of `I_d` by `exp(-‖x - μ₁‖₂² / σ₁²) + exp(-‖x - μ₂‖₂² / σ₂²)`. -/
theorem academicGaussianValueFun_eq_quadForm (d : ℕ) (μ₁ μ₂ : Fin d → ℝ) (σ₁ σ₂ : ℝ)
    (x : Fin d → ℝ) :
    let w : ℝ := Real.exp (-‖WithLp.toLp 2 (x - μ₁)‖ ^ 2 / σ₁ ^ 2) +
      Real.exp (-‖WithLp.toLp 2 (x - μ₂)‖ ^ 2 / σ₂ ^ 2)
    let P_quad : Matrix (Fin d) (Fin d) ℝ := w • (1 : Matrix (Fin d) (Fin d) ℝ)
    academicGaussianValueFun d μ₁ μ₂ σ₁ σ₂ x = x ⬝ᵥ (P_quad *ᵥ x) := by
  intro w P_quad
  rw [academicGaussianValueFun_def, EuclideanSpace.norm_sq_eq, mul_comm]
  dsimp only [P_quad]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, abs_mul_abs_self, sq]

end AcademicExample

/-! ### 5. Subsection 4.4: 1D Neumann Allen–Cahn Semi-Discretization and Equilibria -/

section AllenCahn

/-- The tridiagonal finite-difference discrete 1D Laplacian `A₀ ∈ ℝ^{d × d}` with homogeneous
Neumann boundary conditions (Subsection 4.4, line 1001). -/
@[expose] def neumannLaplacian1D (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      -((if 0 < i.1 then (1 : ℝ) else 0) + (if i.1 + 1 < d then (1 : ℝ) else 0))
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

/-- Entrywise evaluation of `Benchmarks.neumannLaplacian1D`. -/
@[simp, grind =]
theorem neumannLaplacian1D_apply (d : ℕ) (i j : Fin d) :
    neumannLaplacian1D d i j =
      if i = j then
        -((if 0 < i.1 then (1 : ℝ) else 0) + (if i.1 + 1 < d then (1 : ℝ) else 0))
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0 := rfl

/-- The discrete 1D Neumann Laplacian `neumannLaplacian1D d` is symmetric. -/
theorem neumannLaplacian1D_isSymm (d : ℕ) : (neumannLaplacian1D d).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, neumannLaplacian1D_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false, or_comm]

/-- **Discrete summation by parts and negative semidefiniteness of `neumannLaplacian1D`**:
`y ⬝ᵥ (neumannLaplacian1D d *ᵥ y) = -∑ i : Fin (d - 1), (y_{i+1} - y_i)² ≤ 0`. -/
theorem dotProduct_neumannLaplacian1D_mulVec_eq (d : ℕ) (y : Fin d → ℝ) :
    y ⬝ᵥ (neumannLaplacian1D d *ᵥ y) =
      -∑ i : Fin (d - 1),
        (y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩) ^ 2 ∧
      y ⬝ᵥ (neumannLaplacian1D d *ᵥ y) ≤ 0 := by
  suffices hmain :
      y ⬝ᵥ (neumannLaplacian1D d *ᵥ y) =
        -∑ i : Fin (d - 1), (y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩) ^ 2 by
    refine ⟨hmain, ?_⟩
    rw [hmain]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases d with _ | _ | m
  · simp
  · simp [dotProduct, Matrix.mulVec, neumannLaplacian1D]
  · have hrow : ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2), neumannLaplacian1D (m + 2) i j * y j) =
          (if hi0 : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ - y i else 0) +
          (if hid : i.1 + 1 < m + 2 then y ⟨i.1 + 1, hid⟩ - y i else 0) := by
      intro i
      have hdecomp : ∀ j : Fin (m + 2), neumannLaplacian1D (m + 2) i j * y j =
          (if j = i then neumannLaplacian1D (m + 2) i i * y i else 0) +
          (if j.1 + 1 = i.1 then y j else 0) +
          (if i.1 + 1 = j.1 then y j else 0) := by
        intro j
        rw [neumannLaplacian1D_apply]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          by_cases h1 : i.1 + 1 = j.1
          · have h2 : ¬(j.1 + 1 = i.1) := by omega
            simp [hij, hji, h1, h2]
          · by_cases h2 : j.1 + 1 = i.1
            · simp [hij, hji, h1, h2]
            · simp [hij, hji, h1, h2]
      rw [Finset.sum_congr rfl fun j _ ↦ hdecomp j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      have hs1 : (∑ j : Fin (m + 2), if j.1 + 1 = i.1 then y j else 0) =
          if hi0 : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ else 0 := by
        by_cases hi0 : 0 < i.1
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ j.1 + 1 = i.1) =
              {⟨i.1 - 1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [← Finset.sum_filter, hset]
          simp [hi0]
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ j.1 + 1 = i.1) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [← Finset.sum_filter, hset]
          simp [hi0]
      have hs2 : (∑ j : Fin (m + 2), if i.1 + 1 = j.1 then y j else 0) =
          if hid : i.1 + 1 < m + 2 then y ⟨i.1 + 1, hid⟩ else 0 := by
        by_cases hid : i.1 + 1 < m + 2
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ i.1 + 1 = j.1) =
              {⟨i.1 + 1, hid⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [← Finset.sum_filter, hset]
          simp [hid]
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ i.1 + 1 = j.1) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [← Finset.sum_filter, hset]
          simp [hid]
      rw [hs1, hs2, neumannLaplacian1D_apply]
      by_cases hi0 : 0 < i.1 <;> by_cases hid : i.1 + 1 < m + 2 <;>
        simp [hi0, hid] <;> ring
    simp only [dotProduct, Matrix.mulVec, hrow, mul_add, Finset.sum_add_distrib]
    have hsum1 :
        (∑ i : Fin (m + 2),
          y i * if hi0 : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ - y i else 0) =
        ∑ k : Fin (m + 1),
          y ⟨k.1 + 1, by omega⟩ * (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) := by
      rw [Fin.sum_univ_succ]
      have h0 : (if hi0 : 0 < (0 : Fin (m + 2)).1 then
          y ⟨(0 : Fin (m + 2)).1 - 1, by omega⟩ - y 0 else 0) = 0 :=
        dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _)
      rw [h0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (if hi0 : 0 < k.succ.1 then y ⟨k.succ.1 - 1, by omega⟩ - y k.succ else 0) =
          y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩ := by
        split_ifs with h
        · rfl
        · exact absurd (Nat.zero_lt_succ k.1) h
      rw [hk]
      rfl
    have hsum2 :
        (∑ i : Fin (m + 2),
          y i * if hid : i.1 + 1 < m + 2 then y ⟨i.1 + 1, hid⟩ - y i else 0) =
        ∑ k : Fin (m + 1),
          y ⟨k.1, by omega⟩ * (y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (if hid : (Fin.last (m + 1)).1 + 1 < m + 2 then
          y ⟨(Fin.last (m + 1)).1 + 1, hid⟩ - y (Fin.last (m + 1)) else 0) = 0 :=
        dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _)
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (if hid : k.castSucc.1 + 1 < m + 2 then
          y ⟨k.castSucc.1 + 1, hid⟩ - y k.castSucc else 0) =
          y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩ := by
        split_ifs with h
        · rfl
        · exact absurd (Nat.add_lt_add_right k.2 1) h
      rw [hk]
      rfl
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- The constant vector `𝟏` lies in the kernel of `neumannLaplacian1D d`. -/
theorem neumannLaplacian1D_mulVec_ones (d : ℕ) :
    neumannLaplacian1D d *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
  ext i
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  rcases d with _ | _ | m
  · exact Fin.elim0 i
  · fin_cases i; simp [neumannLaplacian1D]
  · have hrow : (∑ j : Fin (m + 2), neumannLaplacian1D (m + 2) i j * 1) =
        neumannLaplacian1D (m + 2) i i +
          (if hi0 : 0 < i.1 then neumannLaplacian1D (m + 2) i ⟨i.1 - 1, by omega⟩ else 0) +
          (if hid : i.1 + 1 < m + 2 then neumannLaplacian1D (m + 2) i ⟨i.1 + 1, hid⟩ else 0) := by
      have hdecomp : ∀ j : Fin (m + 2), neumannLaplacian1D (m + 2) i j * 1 =
          (if j = i then neumannLaplacian1D (m + 2) i i else 0) +
          (if j.1 + 1 = i.1 then 1 else 0) +
          (if i.1 + 1 = j.1 then 1 else 0) := by
        intro j
        rw [mul_one, neumannLaplacian1D_apply]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          by_cases h1 : i.1 + 1 = j.1
          · have h2 : ¬(j.1 + 1 = i.1) := by omega
            simp [hij, hji, h1, h2]
          · by_cases h2 : j.1 + 1 = i.1
            · simp [hij, hji, h1, h2]
            · simp [hij, hji, h1, h2]
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      · congr 1
        by_cases hi0 : 0 < i.1
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ j.1 + 1 = i.1) =
              {⟨i.1 - 1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          have hne : i ≠ ⟨i.1 - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hi0, hset, neumannLaplacian1D, hne, show i.1 - 1 + 1 = i.1 by omega]
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ j.1 + 1 = i.1) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          simp [hi0, hset]
      · by_cases hid : i.1 + 1 < m + 2
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ i.1 + 1 = j.1) =
              {⟨i.1 + 1, hid⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          have hne : i ≠ ⟨i.1 + 1, hid⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hid, hset, neumannLaplacian1D, hne]
        · have hset : Finset.univ.filter (fun j : Fin (m + 2) ↦ i.1 + 1 = j.1) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          simp [hid, hset]
    rw [hrow, neumannLaplacian1D_apply]
    by_cases hi0 : 0 < i.1 <;> by_cases hid : i.1 + 1 < m + 2
    · have hne1 : i ≠ ⟨i.1 - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨i.1 + 1, hid⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsub1 : i.1 - 1 + 1 = i.1 := by omega
      simp [hi0, hid, hne1, hne2, hsub1]
    · have hne1 : i ≠ ⟨i.1 - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsub1 : i.1 - 1 + 1 = i.1 := by omega
      simp [hi0, hid, hne1, hsub1]
    · have hne2 : i ≠ ⟨i.1 + 1, hid⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hi0, hid, hne2]
    · simp [hi0, hid]

/-- The state-dependent Allen–Cahn semilinear matrix
`A(y) = σ A₀ + I_d - diag(y ⊙ y)` (Subsection 4.4, line 999). -/
@[expose] def allenCahnMatrix (d : ℕ) (σ : ℝ) (y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  σ • neumannLaplacian1D d + 1 - Matrix.diagonal fun i ↦ y i * y i

/-- Definitional formula for `Benchmarks.allenCahnMatrix`. -/
theorem allenCahnMatrix_def (d : ℕ) (σ : ℝ) (y : Fin d → ℝ) :
    allenCahnMatrix d σ y =
      σ • neumannLaplacian1D d + 1 - Matrix.diagonal fun i ↦ y i * y i := rfl

/-- The uncontrolled finite-difference Allen–Cahn drift `f(y) = A(y) y`
(Subsection 4.4, line 995). -/
@[expose] def allenCahnDrift (d : ℕ) (σ : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  allenCahnMatrix d σ y *ᵥ y

/-- Definitional formula for `Benchmarks.allenCahnDrift`. -/
theorem allenCahnDrift_def (d : ℕ) (σ : ℝ) (y : Fin d → ℝ) :
    allenCahnDrift d σ y = allenCahnMatrix d σ y *ᵥ y := rfl

/-- Componentwise expansion `f(y)_i = σ (A₀ y)_i + y_i (1 - y_i²)` of `allenCahnDrift`. -/
@[simp, grind =]
theorem allenCahnDrift_apply (d : ℕ) (σ : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    allenCahnDrift d σ y i = σ * (neumannLaplacian1D d *ᵥ y) i + y i * (1 - y i ^ 2) := by
  rw [allenCahnDrift_def, allenCahnMatrix_def, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  ring

/-- The spatially homogeneous zero state `\overline{y}_2 ≡ 0` is an equilibrium of the
uncontrolled Allen–Cahn system (Subsection 4.4, line 1126). -/
theorem allenCahnDrift_zero (d : ℕ) (σ : ℝ) :
    allenCahnDrift d σ 0 = 0 := by
  ext i
  simp

/-- The spatially homogeneous state `\overline{y}_1 ≡ 1` is an equilibrium of the uncontrolled
Allen–Cahn system (Subsection 4.4, line 1123). -/
theorem allenCahnDrift_ones (d : ℕ) (σ : ℝ) :
    allenCahnDrift d σ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  rw [allenCahnDrift_apply, neumannLaplacian1D_mulVec_ones]
  simp

/-- **Linear instability of `\overline{y}_2 ≡ 0`** (Subsection 4.4, line 1126):
the Jacobian `A(0) = σ A₀ + I_d` at `0` has the constant vector `𝟏` as an eigenvector with
eigenvalue `+1 > 0`. -/
theorem allenCahnJacobianZero_mulVec_ones (d : ℕ) (σ : ℝ) :
    allenCahnMatrix d σ 0 *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ : Fin d ↦ (1 : ℝ)) := by
  rw [allenCahnMatrix_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, neumannLaplacian1D_mulVec_ones, smul_zero, zero_add]
  ext i
  simp

/-- **Strict negative definiteness of the Allen–Cahn Jacobian `σ A₀ - 2 I_d` at
`\overline{y}_1 ≡ 1`** (Subsection 4.4, line 1123): for `0 < σ` and `v ≠ 0`,
`v ⬝ᵥ ((σ A₀ - 2 I_d) v) < 0`. -/
theorem dotProduct_allenCahnJacobianOnes_mulVec_lt_zero {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ ((σ • neumannLaplacian1D d - (2 : ℝ) • 1) *ᵥ v) < 0 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hlap_nonpos : v ⬝ᵥ (neumannLaplacian1D d *ᵥ v) ≤ 0 :=
    (dotProduct_neumannLaplacian1D_mulVec_eq d v).2
  have hv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  nlinarith

/-- The four-mode Fourier initial condition (`\label{y0_fourier}`, line 1003)
`y₀(x_j) = ∑_{k=1}^4 (a_k / 2) cos(2 π k x_j) k^{-β}`. -/
@[expose] noncomputable def allenCahnFourierIC (d : ℕ) (β : ℝ) (a : Fin 4 → ℝ) (x : Fin d → ℝ)
    (j : Fin d) : ℝ :=
  ∑ k : Fin 4, (a k / 2) * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j) *
    (((k.1 + 1 : ℕ) : ℝ) ^ (-β))

/-- Definitional formula for `Benchmarks.allenCahnFourierIC`. -/
theorem allenCahnFourierIC_def (d : ℕ) (β : ℝ) (a : Fin 4 → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    allenCahnFourierIC d β a x j =
      ∑ k : Fin 4, (a k / 2) * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j) *
        (((k.1 + 1 : ℕ) : ℝ) ^ (-β)) := rfl

/-- **Uniform `L^∞` bound inside `(-1, 1)^d` for `β = 3`** (Subsection 4.4, lines 1003–1010):
whenever `a_k ∈ {0, 1}` for `k ∈ {1, 2, 3, 4}`, every grid entry of `allenCahnFourierIC d 3 a x`
satisfies `|y₀(x_j)| ≤ (1 / 2) (1 + 1/8 + 1/27 + 1/64) < 1`. -/
theorem abs_allenCahnFourierIC_le_of_beta_three {d : ℕ} {a : Fin 4 → ℝ}
    (ha : ∀ k : Fin 4, a k ∈ ({0, 1} : Set ℝ)) (x : Fin d → ℝ) (j : Fin d) :
    |allenCahnFourierIC d 3 a x j| ≤ (1 / 2 : ℝ) * (1 + 1 / 8 + 1 / 27 + 1 / 64) ∧
      (1 / 2 : ℝ) * (1 + 1 / 8 + 1 / 27 + 1 / 64) < 1 := by
  refine ⟨?_, by norm_num⟩
  have hterm : ∀ k : Fin 4,
      |(a k / 2) * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j) *
          (((k.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))| ≤
        (1 / 2 : ℝ) * (((k.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
    intro k
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hak : |a k| ≤ 1 := by
      have hk := ha k
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with h0 | h1
      · simp [h0]
      · simp [h1]
    have hcos : |Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j)| ≤ 1 :=
      Real.abs_cos_le_one _
    have hprod1 : |a k| / 2 * |Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j)| ≤ 1 / 2 := by
      nlinarith [abs_nonneg (a k), abs_nonneg (Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j))]
    exact mul_le_mul_of_nonneg_right hprod1
      (Real.rpow_nonneg (by positivity) _)
  rw [allenCahnFourierIC_def]
  calc |∑ k : Fin 4, (a k / 2) * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j) *
          (((k.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))|
      ≤ ∑ k : Fin 4, |(a k / 2) * Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * x j) *
          (((k.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 4, (1 / 2 : ℝ) * (((k.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 / 2 : ℝ) * (1 + 1 / 8 + 1 / 27 + 1 / 64) := by
        rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.cast_one,
          Nat.cast_ofNat]
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
        norm_num

end AllenCahn

end Papers.arxiv_2402_01402.Benchmarks
