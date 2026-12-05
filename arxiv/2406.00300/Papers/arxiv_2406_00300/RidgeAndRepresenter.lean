module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v1), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2406_00300.SobolevPrelim

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Order.Compact

/-!
# Ridge Weight Shrinkage, RKHS Encoder Representer, and Berrut Coded Computing Rate

Formalizes the spectral condition-number and ridge-regression weight upper bounds via
Rayleigh--Ritz bounds and the
Guggenheimer--Edelman--Johnson determinant--Frobenius condition-number inequality, the
Schölkopf--Herbrich--Smola generalized representer theorem and variational existence for the
regularized encoder objective, and
the Appendix C.1 `L^2` error bound and asymptotic rate comparison for Berrut coded computing.

## Main declarations
* `spdLambdaMax`, `spdLambdaMin`, `spdConditionNumber`, `matrixFrobNormSq`: extreme eigenvalues,
  spectral condition number `\kappa(\Phi)`, and squared Frobenius norm `\|\Phi\|_F^2`.
* `spdLambdaMin_pos`, `spdLambdaMin_le_quadForm`, `quadForm_le_spdLambdaMax`: positivity and
  two-sided Rayleigh--Ritz quadratic-form bounds for symmetric positive definite matrices.
* `guggenheimer_cond_lt`: strict Guggenheimer--Edelman--Johnson inequality
  `\kappa(\Phi) < (2 / |\mathrm{det}\,\Phi|) (\|\Phi\|_F^2 / d)^{d / 2}` for `d \ge 1`.
* `lem6_ridge_weight_upperbound`, `lem6_ridge_weight_lt_of_mulVec_ne_zero`: ridge-regression
  `\Phi`-norm shrinkage and Euclidean weight bounds.
* `encoderRegObjective`, `thm3_encoder_representer_span`, `exists_isMinOn_encoderRegObjective`,
  `intervalHmKernel_symm`: RKHS encoder representer span characterization, global minimizer
  existence, and kernel symmetry.
* `berrutR`, `berrut_l2_error_bound_odd`, `berrut_l2_error_bound_even`, `berrut_l2_error_bound`:
  Berrut coded computing `L^2((-1, 1))` error bounds.

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v1`):
* `\label{lem:ridge_reg_weight_upperbound}`, `\label{eq:ridge_w_2}`:
  `spdLambdaMax`, `spdLambdaMin`, `spdConditionNumber`, `matrixFrobNormSq`, `spdLambdaMin_pos`,
  `spdLambdaMin_le_quadForm`, `quadForm_le_spdLambdaMax`, `guggenheimer_cond_lt`,
  `lem6_ridge_weight_upperbound`, `lem6_ridge_weight_lt_of_mulVec_ne_zero`.
* `\label{th:optimcal_encdoer}`, `\label{eq:optimcal_encdoer}`: `encoderRegObjective`,
  `intervalHmKernel_symm`, `thm3_encoder_representer_span`, `exists_isMinOn_encoderRegObjective`.
* `\label{app:comp_berrut}`, `\label{app:comp_berrut_conv_rate}`: `berrutR`,
  `berrut_l2_error_bound_odd`, `berrut_l2_error_bound_even`, `berrut_l2_error_bound`.

## Formalization Notes
* In `\label{lem:ridge_reg_weight_upperbound}`, the statement writes dimension `K` in
  `(\|\Phi\|_F^2 / K)^{K / 2}` whereas the proof (line 1986) applies the
  Guggenheimer--Edelman--Johnson bound to `\Phi \in \mathbb{R}^{(K + 4) \times (K + 4)}`; we
  state the bound for general `\Phi \in \mathbb{R}^{d \times d}` (`d \ge 1`) with divisor and
  exponent `d / 2`. Moreover, the strict second inequality requires `\tilde{\xi} \neq 0` (at
  `\mathbf{x} = 0`, `\|\tilde{\xi}\|_2^2 = 0`); we establish both unconditional `\le` and strict
  `<` under `\tilde{\xi} \neq 0` (equivalently `\mathbf{N}^T \mathbf{x} \neq 0`).
* In `\label{app:comp_berrut_conv_rate}` (line 2071), since `R = (S + 1)(S + 3)\pi^2 / 4 = O(S^2)`
  and `\sin((S + 1)\pi / (2N)) = O(S / N)`, squaring `2(1 + R)\sin((S + 1)\pi / (2N))` gives
  `O((S + 1)^6 / N^2)` rather than `O(S^4 N^{-2})` (and `O(N^{-2})` for fixed `S` as
  `N \to \infty`; see `README.md#formalization-notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### 1. Spectral Condition Number, Guggenheimer Bound, and Ridge Weight Shrinkage -/

/-- Largest eigenvalue `\lambda_{\max}^\Phi` of a symmetric positive definite `d \times d` matrix
`\Phi` (`1 \le d`). -/
def spdLambdaMax {d : ℕ} (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hΦ.isHermitian.eigenvalues

/-- Smallest eigenvalue `\lambda_{\min}^\Phi` of a symmetric positive definite `d \times d` matrix
`\Phi` (`1 \le d`). -/
def spdLambdaMin {d : ℕ} (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hΦ.isHermitian.eigenvalues

/-- Spectral condition number `\kappa(\Phi) = \lambda_{\max}^\Phi / \lambda_{\min}^\Phi` of a
symmetric positive definite matrix `\Phi`. -/
def spdConditionNumber {d : ℕ} (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) : ℝ :=
  spdLambdaMax hd hΦ / spdLambdaMin hd hΦ

/-- Squared Frobenius norm `\|M\|_F^2 = \sum_{i, j} M_{i, j}^2` of a real matrix `M`. -/
def matrixFrobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

theorem spdLambdaMax_def {d : ℕ} (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) :
    spdLambdaMax hd hΦ =
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hΦ.isHermitian.eigenvalues := by rfl

theorem spdLambdaMin_def {d : ℕ} (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) :
    spdLambdaMin hd hΦ =
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hΦ.isHermitian.eigenvalues := by rfl

theorem spdConditionNumber_def {d : ℕ} (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ}
    (hΦ : Φ.PosDef) : spdConditionNumber hd hΦ = spdLambdaMax hd hΦ / spdLambdaMin hd hΦ := by rfl

theorem matrixFrobNormSq_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobNormSq M = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by rfl

section RidgeAndConditionNumber
variable {d : ℕ}

/-- Strict positivity `0 < \lambda_{\min}^\Phi` for positive definite `\Phi` (`1 \le d`). -/
theorem spdLambdaMin_pos (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) :
    0 < spdLambdaMin hd hΦ :=
  (Finset.lt_inf'_iff ⟨⟨0, hd⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hΦ.eigenvalues_pos i

/-- Ordering `\lambda_{\min}^\Phi \le \lambda_{\max}^\Phi` for positive definite `\Phi`. -/
theorem spdLambdaMin_le_spdLambdaMax (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ}
    (hΦ : Φ.PosDef) : spdLambdaMin hd hΦ ≤ spdLambdaMax hd hΦ :=
  (Finset.inf'_le hΦ.isHermitian.eigenvalues (Finset.mem_univ ⟨0, hd⟩)).trans
    (Finset.le_sup' hΦ.isHermitian.eigenvalues (Finset.mem_univ ⟨0, hd⟩))

/-- The spectral condition number satisfies `1 \le \kappa(\Phi)`. -/
theorem one_le_spdConditionNumber (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) :
    1 ≤ spdConditionNumber hd hΦ := by
  rw [spdConditionNumber_def, one_le_div (spdLambdaMin_pos hd hΦ)]
  exact spdLambdaMin_le_spdLambdaMax hd hΦ

private lemma quadForm_and_norm_eq_sum_eigenvalues {Φ : Matrix (Fin d) (Fin d) ℝ}
    (hΦ : Φ.PosDef) (v : Fin d → ℝ) :
    dotProduct v (Φ *ᵥ v) = ∑ j : Fin d, hΦ.isHermitian.eigenvalues j *
        (⟪hΦ.isHermitian.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℝ) ^ 2 ∧
      (∑ i : Fin d, (v i) ^ 2) =
        ∑ j : Fin d, (⟪hΦ.isHermitian.eigenvectorBasis j, WithLp.toLp 2 v⟫_ℝ) ^ 2 := by
  let b := hΦ.isHermitian.eigenvectorBasis
  let ev := hΦ.isHermitian.eigenvalues
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw_sum : ∑ j : Fin d, ⟪b j, w⟫_ℝ • b j = w := b.sum_repr' w
  have hv_sum : v = ∑ j : Fin d, ⟪b j, w⟫_ℝ • (b j).ofLp := by
    ext i; have h := congrFun (congrArg WithLp.ofLp hw_sum) i; simpa [w] using h.symm
  have hmul : Φ *ᵥ v = ∑ j : Fin d, (⟪b j, w⟫_ℝ * ev j) • (b j).ofLp := by
    conv_lhs => rw [hv_sum]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, hΦ.isHermitian.mulVec_eigenvectorBasis j, smul_smul]
  have hinner_eq : ∀ u : Fin d → ℝ, dotProduct v u = ⟪w, WithLp.toLp 2 u⟫_ℝ := fun u ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [w, RCLike.inner_apply, mul_comm]
  have htoLp_sum : ∀ c : Fin d → ℝ,
      WithLp.toLp 2 (∑ j : Fin d, c j • (b j).ofLp) = ∑ j : Fin d, c j • b j :=
    fun _ ↦ by ext i; simp
  refine ⟨?_, ?_⟩
  · dsimp only [b, ev, w] at *; rw [hinner_eq, hmul, htoLp_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm (WithLp.toLp 2 v) (hΦ.isHermitian.eigenvectorBasis j)]
    ring
  · have hvv : (∑ i : Fin d, (v i) ^ 2) = dotProduct v v := by simp only [dotProduct, sq]
    dsimp only [b, w] at hw_sum hinner_eq ⊢; rw [hvv, hinner_eq]
    conv_lhs => enter [2]; rw [← hw_sum]
    rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, sq]

/-- Rayleigh--Ritz lower bound `\lambda_{\min}^\Phi \|v\|_2^2 \le v^T \Phi v`. -/
theorem spdLambdaMin_le_quadForm (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ}
    (hΦ : Φ.PosDef) (v : Fin d → ℝ) :
    spdLambdaMin hd hΦ * (∑ i : Fin d, (v i) ^ 2) ≤ dotProduct v (Φ *ᵥ v) := by
  obtain ⟨hq, hn⟩ := quadForm_and_norm_eq_sum_eigenvalues hΦ v
  rw [hq, hn, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (Finset.inf'_le hΦ.isHermitian.eigenvalues (Finset.mem_univ j)) (sq_nonneg _)

/-- Rayleigh--Ritz upper bound `v^T \Phi v \le \lambda_{\max}^\Phi \|v\|_2^2`. -/
theorem quadForm_le_spdLambdaMax (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ}
    (hΦ : Φ.PosDef) (v : Fin d → ℝ) :
    dotProduct v (Φ *ᵥ v) ≤ spdLambdaMax hd hΦ * (∑ i : Fin d, (v i) ^ 2) := by
  obtain ⟨hq, hn⟩ := quadForm_and_norm_eq_sum_eigenvalues hΦ v
  rw [hq, hn, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (Finset.le_sup' hΦ.isHermitian.eigenvalues (Finset.mem_univ j)) (sq_nonneg _)

private lemma matrixFrobNormSq_eq_sum_eigenvalues_sq {Φ : Matrix (Fin d) (Fin d) ℝ}
    (hΦ : Φ.PosDef) : matrixFrobNormSq Φ = ∑ j : Fin d, (hΦ.isHermitian.eigenvalues j) ^ 2 := by
  have hsym : Φᵀ = Φ := Matrix.isHermitian_iff_isSymm.mp hΦ.isHermitian
  have htr : matrixFrobNormSq Φ = (Φ * Φ).trace := by
    rw [matrixFrobNormSq_def, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Φ j i = Φ i j := by simpa using congrFun (congrFun hsym i) j
    rw [hij, sq]
  let U : Matrix (Fin d) (Fin d) ℝ := hΦ.isHermitian.eigenvectorUnitary
  let ev := hΦ.isHermitian.eigenvalues
  have hspec : Φ = U * Matrix.diagonal ev * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hΦ.isHermitian.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hΦ.isHermitian.eigenvectorUnitary
  have hsq : Φ * Φ = U * Matrix.diagonal (fun j ↦ (ev j) ^ 2) * star U := by
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal ev * star U) * (U * Matrix.diagonal ev * star U)
        = U * Matrix.diagonal ev * (star U * U) * Matrix.diagonal ev * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) * star U := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j ↦ (ev j) ^ 2) * star U := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
  rw [htr, hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg hfs), ih hfs]

private lemma prod_le_mean_sq_rpow (hd : 1 ≤ d) {y : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (∏ i : Fin d, y i) ≤ ((∑ i : Fin d, (y i) ^ 2) / (d : ℝ)) ^ ((d : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hw_sum : ∑ _ ∈ (Finset.univ : Finset (Fin d)), (1 : ℝ) / (d : ℝ) = 1 := by simp [hd_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d ↦ (1 : ℝ) / (d : ℝ)) (fun i : Fin d ↦ (y i) ^ 2)
    (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ sq_nonneg (y i))
  rw [← Finset.mul_sum, one_div_mul_eq_div] at hamgm
  have hrpow := Real.rpow_le_rpow
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sq_nonneg (y i)) _) hamgm
    (by positivity : 0 ≤ (d : ℝ) / 2)
  have hlhs_eq : (∏ i : Fin d, ((y i) ^ 2) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d : ℝ) / 2) =
      ∏ i : Fin d, y i := by
    rw [finset_prod_rpow_nonneg Finset.univ _ (fun i _ ↦ Real.rpow_nonneg (sq_nonneg (y i)) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (sq_nonneg (y i)),
      show ((1 : ℝ) / (d : ℝ)) * ((d : ℝ) / 2) = (1 : ℝ) / 2 by field_simp [hd_ne],
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (hy i)]
  rwa [hlhs_eq] at hrpow

/-- **Guggenheimer--Edelman--Johnson strict condition-number bound** (1995): for any symmetric
positive definite `d \times d` matrix `\Phi` (`1 \le d`),
`\kappa(\Phi) < (2 / |\mathrm{det}\,\Phi|) (\|\Phi\|_F^2 / d)^{d / 2}`. -/
theorem guggenheimer_cond_lt (hd : 1 ≤ d) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef) :
    spdConditionNumber hd hΦ <
      (2 / |Φ.det|) * (matrixFrobNormSq Φ / (d : ℝ)) ^ ((d : ℝ) / 2) := by
  classical
  let ev := hΦ.isHermitian.eigenvalues
  have hdet_pos : 0 < Φ.det := hΦ.det_pos
  have hdet_prod : Φ.det = ∏ j : Fin d, ev j := by
    simpa using hΦ.isHermitian.det_eq_prod_eigenvalues
  rw [abs_of_pos hdet_pos, matrixFrobNormSq_eq_sum_eigenvalues_sq hΦ]
  by_cases heq : spdLambdaMin hd hΦ = spdLambdaMax hd hΦ
  · have hκ : spdConditionNumber hd hΦ = 1 := by
      rw [spdConditionNumber_def, ← heq, div_self (spdLambdaMin_pos hd hΦ).ne']
    have hprod_le := prod_le_mean_sq_rpow hd (y := ev) fun i ↦ (hΦ.eigenvalues_pos i).le
    rw [← hdet_prod] at hprod_le
    have htwo : 2 ≤ (2 / Φ.det) * ((∑ j : Fin d, (ev j) ^ 2) / (d : ℝ)) ^ ((d : ℝ) / 2) :=
      calc (2 : ℝ) = (2 / Φ.det) * Φ.det := by field_simp [hdet_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith
  · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ ev
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ ev
    have hi_ne : i_max ≠ i_min := fun h ↦ heq (by subst h; exact hi_min.trans hi_max.symm)
    let m_pair : ℝ := ((ev i_max) ^ 2 + (ev i_min) ^ 2) / 2
    have hm_nn : 0 ≤ m_pair := by positivity
    let s_pair : ℝ := Real.sqrt m_pair
    let y : Fin d → ℝ := fun j ↦ if j = i_max ∨ j = i_min then s_pair else ev j
    have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ by
      dsimp only [y]; split_ifs
      · exact Real.sqrt_nonneg _
      · exact (hΦ.eigenvalues_pos j).le
    let P : Finset (Fin d) := {i_max, i_min}
    have hsum_y : (∑ j : Fin d, (y j) ^ 2) = ∑ j : Fin d, (ev j) ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ P), ← Finset.sum_sdiff (s₁ := P)
        (s₂ := Finset.univ) (f := fun j ↦ (ev j) ^ 2) (Finset.subset_univ P)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : ¬(j = i_max ∨ j = i_min) := by simpa [P] using (Finset.mem_sdiff.mp hj).2
        simp [y, hj']
      · rw [Finset.sum_pair hi_ne, Finset.sum_pair hi_ne]
        simp only [y, s_pair, or_true, true_or, ↓reduceIte, Real.sq_sqrt hm_nn, m_pair]; ring
    have hprod_rel : (∏ j : Fin d, y j) * (ev i_max * ev i_min) = Φ.det * m_pair := by
      rw [hdet_prod, ← Finset.prod_sdiff (Finset.subset_univ P),
        ← Finset.prod_sdiff (s₁ := P) (s₂ := Finset.univ) (f := ev) (Finset.subset_univ P)]
      have hsdiff_eq : (∏ j ∈ Finset.univ \ P, y j) = ∏ j ∈ Finset.univ \ P, ev j :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hj' : ¬(j = i_max ∨ j = i_min) := by simpa [P] using (Finset.mem_sdiff.mp hj).2
          simp [y, hj']
      rw [hsdiff_eq, Finset.prod_pair hi_ne, Finset.prod_pair hi_ne]
      have hsp : y i_max * y i_min = m_pair := by
        simp only [y, s_pair, or_true, true_or, ↓reduceIte, Real.mul_self_sqrt hm_nn]
      rw [hsp]; ring
    have hy_le := prod_le_mean_sq_rpow hd hy_nn; rw [hsum_y] at hy_le
    have hmax_pos : 0 < ev i_max := hΦ.eigenvalues_pos i_max
    have hmin_pos : 0 < ev i_min := hΦ.eigenvalues_pos i_min
    have hratio : (2 / Φ.det) * (∏ j : Fin d, y j) =
        ev i_max / ev i_min + ev i_min / ev i_max := by
      have h1 : (2 / Φ.det) * ((∏ j : Fin d, y j) * (ev i_max * ev i_min)) = 2 * m_pair := by
        rw [hprod_rel]; field_simp [hdet_pos.ne']
      have h2 : (2 * m_pair) / (ev i_max * ev i_min) =
          ev i_max / ev i_min + ev i_min / ev i_max := by
        dsimp only [m_pair]; field_simp [hmax_pos.ne', hmin_pos.ne']
      rw [← h2, ← h1]; field_simp [hmax_pos.ne', hmin_pos.ne']
    have hκ_eq : spdConditionNumber hd hΦ = ev i_max / ev i_min := by
      rw [spdConditionNumber_def, spdLambdaMax_def, spdLambdaMin_def]
      dsimp only [ev] at hi_max hi_min; rw [hi_max, hi_min]
    have hlt_step : spdConditionNumber hd hΦ < (2 / Φ.det) * (∏ j : Fin d, y j) := by
      rw [hκ_eq, hratio]; linarith [div_pos hmin_pos hmax_pos]
    exact hlt_step.trans_le (mul_le_mul_of_nonneg_left hy_le (by positivity))

private lemma posDef_mul_inv_mulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) : A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]

private lemma quadForm_symm_sub_identity {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.IsHermitian)
    (u v : Fin d → ℝ) : dotProduct u (Φ *ᵥ u) - dotProduct v (Φ *ᵥ v) =
      dotProduct (u - v) (Φ *ᵥ (u - v)) + 2 * dotProduct (u - v) (Φ *ᵥ v) := by
  have hcomm : dotProduct v (Φ *ᵥ u) = dotProduct u (Φ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.isHermitian_iff_isSymm.mp hΦ, dotProduct_comm]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]; ring

/-- **Ridge-regression weight shrinkage and condition-number upper bound**: for full-column-rank
design matrix `N_mat`, positive
definite penalty `\Phi`, and `\lambda \ge 0`, both `N_matᵀ * N_mat` and
`N_matᵀ * N_mat + lam • Φ` are invertible, the ridge weights `\xi_{\mathrm{ridge}}` shrink the
`\Phi`-quadratic form relative to the ordinary least-squares weights `\xi_{\mathrm{ols}}`, and
`\|\xi_{\mathrm{ridge}}\|_2^2 \le \kappa(\Phi) \|\xi_{\mathrm{ols}}\|_2^2 \le
(2 / |\mathrm{det}\,\Phi|) (\|\Phi\|_F^2 / d)^{d / 2} \|\xi_{\mathrm{ols}}\|_2^2`, with strict
second inequality whenever `\xi_{\mathrm{ols}} \neq 0`. -/
theorem lem6_ridge_weight_upperbound {K d : ℕ} (hd : 1 ≤ d)
    (N_mat : Matrix (Fin K) (Fin d) ℝ) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef)
    (hNN : (N_matᵀ * N_mat).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin K → ℝ) :
    let ξ_ols := (N_matᵀ * N_mat)⁻¹ *ᵥ (N_matᵀ *ᵥ x)
    let ξ_ridge := (N_matᵀ * N_mat + lam • Φ)⁻¹ *ᵥ (N_matᵀ *ᵥ x)
    IsUnit (N_matᵀ * N_mat) ∧ IsUnit (N_matᵀ * N_mat + lam • Φ) ∧
      dotProduct ξ_ridge (Φ *ᵥ ξ_ridge) ≤ dotProduct ξ_ols (Φ *ᵥ ξ_ols) ∧
      (∑ i : Fin d, (ξ_ridge i) ^ 2) ≤ spdConditionNumber hd hΦ * (∑ i : Fin d, (ξ_ols i) ^ 2) ∧
      spdConditionNumber hd hΦ * (∑ i : Fin d, (ξ_ols i) ^ 2) ≤
        (2 / |Φ.det|) * (matrixFrobNormSq Φ / (d : ℝ)) ^ ((d : ℝ) / 2) *
          (∑ i : Fin d, (ξ_ols i) ^ 2) ∧
      (ξ_ols ≠ 0 → spdConditionNumber hd hΦ * (∑ i : Fin d, (ξ_ols i) ^ 2) <
        (2 / |Φ.det|) * (matrixFrobNormSq Φ / (d : ℝ)) ^ ((d : ℝ) / 2) *
          (∑ i : Fin d, (ξ_ols i) ^ 2)) := by
  dsimp only
  set A := N_matᵀ * N_mat; set B := A + lam • Φ; set b := N_matᵀ *ᵥ x
  set ξ_ols := A⁻¹ *ᵥ b; set ξ_ridge := B⁻¹ *ᵥ b
  have hB : B.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr <| by
       rw [Matrix.IsSymm, show B = A + lam • Φ from rfl, Matrix.transpose_add,
         Matrix.transpose_smul, Matrix.isHermitian_iff_isSymm.mp hNN.isHermitian,
         Matrix.isHermitian_iff_isSymm.mp hΦ.isHermitian],
     fun v hv ↦ by
       have h1 := hNN.dotProduct_mulVec_pos hv
       have h2 := hΦ.posSemidef.dotProduct_mulVec_nonneg v
       simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
         smul_eq_mul, star_trivial] at h1 h2 ⊢
       nlinarith⟩
  have hshrink : dotProduct ξ_ridge (Φ *ᵥ ξ_ridge) ≤ dotProduct ξ_ols (Φ *ᵥ ξ_ols) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hBA : B = A := by simp [B]
      rw [show ξ_ridge = ξ_ols by simp [ξ_ridge, ξ_ols, hBA]]
    · have hsolA : A *ᵥ ξ_ols = b := posDef_mul_inv_mulVec hNN b
      have hsolB : B *ᵥ ξ_ridge = b := posDef_mul_inv_mulVec hB b
      have hdiff : A *ᵥ (ξ_ols - ξ_ridge) = lam • (Φ *ᵥ ξ_ridge) := by
        have hexp : A *ᵥ ξ_ridge + lam • (Φ *ᵥ ξ_ridge) = b := by
          simpa [B, Matrix.add_mulVec, Matrix.smul_mulVec] using hsolB
        rw [Matrix.mulVec_sub, hsolA]; ext i; simp only [Pi.sub_apply, Pi.smul_apply]
        have hi := congrFun hexp i; simp only [Pi.add_apply, Pi.smul_apply] at hi; linarith
      have hA_nn : 0 ≤ dotProduct (ξ_ols - ξ_ridge) (A *ᵥ (ξ_ols - ξ_ridge)) := by
        simpa using hNN.posSemidef.dotProduct_mulVec_nonneg (ξ_ols - ξ_ridge)
      rw [hdiff, dotProduct_smul, smul_eq_mul] at hA_nn
      have hcross_nn := nonneg_of_mul_nonneg_right hA_nn hlam_pos
      have hΦ_nn : 0 ≤ dotProduct (ξ_ols - ξ_ridge) (Φ *ᵥ (ξ_ols - ξ_ridge)) := by
        simpa using hΦ.posSemidef.dotProduct_mulVec_nonneg (ξ_ols - ξ_ridge)
      linarith [quadForm_symm_sub_identity hΦ.isHermitian ξ_ols ξ_ridge]
  have hbound1 : (∑ i : Fin d, (ξ_ridge i) ^ 2) ≤
      spdConditionNumber hd hΦ * (∑ i : Fin d, (ξ_ols i) ^ 2) := by
    rw [spdConditionNumber_def, div_mul_eq_mul_div, le_div_iff₀ (spdLambdaMin_pos hd hΦ), mul_comm]
    exact (spdLambdaMin_le_quadForm hd hΦ ξ_ridge).trans
      (hshrink.trans (quadForm_le_spdLambdaMax hd hΦ ξ_ols))
  have hgug := guggenheimer_cond_lt hd hΦ
  have hols_nn : 0 ≤ ∑ i : Fin d, (ξ_ols i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hNN.isUnit, hB.isUnit, hshrink, hbound1,
    mul_le_mul_of_nonneg_right hgug.le hols_nn, fun hne ↦ ?_⟩
  have hols_pos : 0 < ∑ i : Fin d, (ξ_ols i) ^ 2 := by
    by_contra hle
    have h0 : ∑ i : Fin d, (ξ_ols i) ^ 2 = 0 := le_antisymm (not_lt.mp hle) hols_nn
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (ξ_ols i))).mp h0
    exact hne (funext fun i ↦ sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
  exact mul_lt_mul_of_pos_right hgug hols_pos

/-- Strict ridge weight upper bound under `N_matᵀ *ᵥ x ≠ 0`. -/
theorem lem6_ridge_weight_lt_of_mulVec_ne_zero {K d : ℕ} (hd : 1 ≤ d)
    (N_mat : Matrix (Fin K) (Fin d) ℝ) {Φ : Matrix (Fin d) (Fin d) ℝ} (hΦ : Φ.PosDef)
    (hNN : (N_matᵀ * N_mat).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {x : Fin K → ℝ}
    (hx : N_matᵀ *ᵥ x ≠ 0) :
    (∑ i : Fin d, (((N_matᵀ * N_mat + lam • Φ)⁻¹ *ᵥ (N_matᵀ *ᵥ x)) i) ^ 2) <
      (2 / |Φ.det|) * (matrixFrobNormSq Φ / (d : ℝ)) ^ ((d : ℝ) / 2) *
        (∑ i : Fin d, (((N_matᵀ * N_mat)⁻¹ *ᵥ (N_matᵀ *ᵥ x)) i) ^ 2) := by
  obtain ⟨_, _, _, hle1, _, hlt2⟩ := lem6_ridge_weight_upperbound hd N_mat hΦ hNN hlam x
  refine hle1.trans_lt (hlt2 fun hzero ↦ hx ?_)
  have hsol := posDef_mul_inv_mulVec hNN (N_matᵀ *ᵥ x)
  rw [hzero, Matrix.mulVec_zero] at hsol; exact hsol.symm

end RidgeAndConditionNumber

/-! ### 2. Generalized Representer Theorem and Minimizer Existence for Encoder Design -/

/-- Regularized encoder design objective on `IntervalH2 (-1) 1 ℝ`. -/
def encoderRegObjective {K : ℕ} (α x : Fin K → ℝ) (q lam_e : ℝ) (g : ℝ → ℝ)
    (u : IntervalH2 (-1) 1 ℝ) : ℝ :=
  (2 * q ^ 2 / (K : ℝ)) * (∑ k : Fin K, (u.eval (α k) - x k) ^ 2) + lam_e * g (‖u‖ ^ 2)

theorem encoderRegObjective_def {K : ℕ} (α x : Fin K → ℝ) (q lam_e : ℝ) (g : ℝ → ℝ)
    (u : IntervalH2 (-1) 1 ℝ) :
    encoderRegObjective α x q lam_e g u =
      (2 * q ^ 2 / (K : ℝ)) * (∑ k : Fin K, (u.eval (α k) - x k) ^ 2) + lam_e * g (‖u‖ ^ 2) := by
  rfl

/-- Symmetry of the second-order Kimeldorf--Wahba reproducing kernel `intervalHmKernel` on `ℝ`. -/
theorem intervalHmKernel_symm (a b t s : ℝ) :
    SmoothingSpline.intervalHmKernel a b 2 t s = SmoothingSpline.intervalHmKernel a b 2 s t := by
  rw [prop2_sobolev_kernel_formula a b (by norm_num : 2 ≤ 2) t s,
    prop2_sobolev_kernel_formula a b (by norm_num : 2 ≤ 2) s t]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_; ring

section EncoderRepresenter
variable {K : ℕ} {α x : Fin K → ℝ}

private def encoderKernelSpan (α : Fin K → ℝ) : Submodule ℝ (IntervalHm (-1) 1 2 ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin K ↦ SmoothingSpline.intervalHmFeature (-1) 1 2 (α k))

private instance instFiniteDimensionalEncoderKernelSpan (α : Fin K → ℝ) :
    FiniteDimensional ℝ (encoderKernelSpan α) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private instance instHasOrthogonalProjectionEncoderKernelSpan (α : Fin K → ℝ) :
    (encoderKernelSpan α).HasOrthogonalProjection := by
  have _ : CompleteSpace (encoderKernelSpan α) := FiniteDimensional.completeSpace ℝ _
  infer_instance

private lemma eval_proj_encoderKernelSpan_eq (hα : ∀ k : Fin K, α k ∈ Icc (-1 : ℝ) 1)
    (u : IntervalH2 (-1) 1 ℝ) (k : Fin K) :
    (IntervalHm.equivIntervalH2 (-1) 1 ℝ ((encoderKernelSpan α).starProjection
      ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u))).eval (α k) = u.eval (α k) := by
  let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ
  let V := encoderKernelSpan α; let u' := E_iso.symm u
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hm : 1 ≤ 2 := by norm_num
  conv_rhs => rw [(E_iso.apply_symm_apply u).symm]
  rw [IntervalHm.equivIntervalH2_eval hle _ (hα k), IntervalHm.equivIntervalH2_eval hle _ (hα k),
    ← SmoothingSpline.inner_intervalHmFeature_eq_eval hm _ (hα k),
    ← SmoothingSpline.inner_intervalHmFeature_eq_eval hm _ (hα k)]
  have horth : u' - V.starProjection u' ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal u'
  have h0 : ⟪u' - V.starProjection u', SmoothingSpline.intervalHmFeature (-1) 1 2 (α k)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' V _).mp horth _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm

private lemma norm_sq_proj_encoderKernelSpan_eq (α : Fin K → ℝ) (u : IntervalH2 (-1) 1 ℝ) :
    ‖u‖ ^ 2 = ‖IntervalHm.equivIntervalH2 (-1) 1 ℝ ((encoderKernelSpan α).starProjection
        ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u))‖ ^ 2 +
      ‖(IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u - (encoderKernelSpan α).starProjection
        ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u)‖ ^ 2 := by
  let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ; let V := encoderKernelSpan α
  rw [(E_iso.symm.norm_map u).symm, E_iso.norm_map _]
  set u' := E_iso.symm u
  have hp_mem : V.starProjection u' ∈ V := Submodule.starProjection_apply V u' ▸ Subtype.coe_prop _
  have hinner : ⟪V.starProjection u', u' - V.starProjection u'⟫_ℝ = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal u') _ hp_mem
  conv_lhs => rw [show u' = V.starProjection u' + (u' - V.starProjection u') by abel]
  rw [norm_add_sq_real, hinner]; ring

private lemma exists_kernel_repr_of_mem_span {v : IntervalHm (-1) 1 2 ℝ}
    (hv : v ∈ encoderKernelSpan α) : ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
      (IntervalHm.equivIntervalH2 (-1) 1 ℝ v).eval t =
        ∑ k : Fin K, z k * SmoothingSpline.intervalHmKernel (-1) 1 2 t (α k) := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  refine ⟨z, fun t ht ↦ ?_⟩
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hm : 1 ≤ 2 := by norm_num
  rw [IntervalHm.equivIntervalH2_eval hle v ht, ← hz,
    ← IntervalHm.evalCLM_apply hle hm t ht, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, IntervalHm.evalCLM_apply, SmoothingSpline.intervalHmFeature_eval hm ht]

/-- **Generalized representer theorem for `LeTCC` encoder design**: for `0 < lam_e` and `g` strictly
increasing on `[0, \infty)`, every global minimizer `u` of `encoderRegObjective` lies in the
finite-dimensional kernel span `\sum_{k = 1}^K z_k \phi(t, \alpha_k)` on `[-1, 1]`. -/
theorem thm3_encoder_representer_span (hα : ∀ k : Fin K, α k ∈ Icc (-1 : ℝ) 1)
    {q lam_e : ℝ} (hlam : 0 < lam_e) {g : ℝ → ℝ} (hg_strict : StrictMonoOn g (Ici 0))
    {u : IntervalH2 (-1) 1 ℝ} (hu : IsMinOn (encoderRegObjective α x q lam_e g) Set.univ u) :
    ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
      u.eval t = ∑ k : Fin K, z k * SmoothingSpline.intervalHmKernel (-1) 1 2 t (α k) := by
  let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ
  let V := encoderKernelSpan α; let u' := E_iso.symm u
  suffices hmem : u' ∈ V by
    obtain ⟨z, hz⟩ := exists_kernel_repr_of_mem_span hmem
    exact ⟨z, fun t ht ↦ by rw [← E_iso.apply_symm_apply u]; exact hz t ht⟩
  by_contra hnot
  let u_proj := E_iso (V.starProjection u')
  have hne : V.starProjection u' ≠ u' := mt Submodule.starProjection_eq_self_iff.mp hnot
  have hrem_pos : 0 < ‖u' - V.starProjection u'‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hpyth := norm_sq_proj_encoderKernelSpan_eq α u
  have hnorm_lt : ‖u_proj‖ ^ 2 < ‖u‖ ^ 2 := by dsimp only [u_proj, u'] at *; linarith
  have hg_lt : g (‖u_proj‖ ^ 2) < g (‖u‖ ^ 2) := hg_strict (sq_nonneg _) (sq_nonneg _) hnorm_lt
  have hdata_eq : (∑ k : Fin K, (u_proj.eval (α k) - x k) ^ 2) =
      ∑ k : Fin K, (u.eval (α k) - x k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [u_proj, u']; rw [eval_proj_encoderKernelSpan_eq hα u k]
  have hobj_lt : encoderRegObjective α x q lam_e g u_proj <
      encoderRegObjective α x q lam_e g u := by
    rw [encoderRegObjective_def, encoderRegObjective_def, hdata_eq]
    linarith [mul_lt_mul_of_pos_left hg_lt hlam]
  exact not_le_of_gt hobj_lt (hu (Set.mem_univ u_proj))

/-- **Existence of a global optimal encoder in the RKHS kernel span**: when `0 < lam_e` and `g`
is continuous, monotone on `[0, \infty)`,
and coercive as `t \to +\infty`, `encoderRegObjective` attains its global minimum over
`IntervalH2 (-1) 1 ℝ` at an element of the `K`-point reproducing-kernel span. -/
theorem exists_isMinOn_encoderRegObjective (hα : ∀ k : Fin K, α k ∈ Icc (-1 : ℝ) 1)
    (q : ℝ) {lam_e : ℝ} (hlam : 0 < lam_e) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : MonotoneOn g (Ici 0))
    (hg_coercive : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q lam_e g) Set.univ u_star ∧
        ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
          u_star.eval t = ∑ k : Fin K, z k * SmoothingSpline.intervalHmKernel (-1) 1 2 t (α k) := by
  let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ; let V := encoderKernelSpan α
  let J := encoderRegObjective α x q lam_e g; let J_V : V → ℝ := fun v ↦ J (E_iso v.1)
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hJ_cont : Continuous J := by
    have hdata : Continuous fun u : IntervalH2 (-1) 1 ℝ ↦
        (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u.eval (α k) - x k) ^ 2 := by
      have heq : (fun u : IntervalH2 (-1) 1 ℝ ↦
          (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u.eval (α k) - x k) ^ 2) =
          fun u ↦ (2 * q ^ 2 / (K : ℝ)) *
            ∑ k : Fin K, (IntervalH2.evalCLM hle (α k) (hα k) u - x k) ^ 2 := by
        ext u; simp only [IntervalH2.evalCLM_apply]
      rw [heq]; fun_prop
    exact hdata.add
      (continuous_const.mul (hg_cont.comp_continuous (continuous_norm.pow 2) fun u ↦ sq_nonneg ‖u‖))
  have hJV_cont : Continuous J_V := hJ_cont.comp (E_iso.continuous.comp continuous_subtype_val)
  let M₀ : ℝ := J_V 0
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hg_coercive (M₀ / lam_e + 1)
  let R : ℝ := Real.sqrt (max B 0); have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have h0_mem : (0 : V) ∈ Metric.closedBall (0 : V) R := Metric.mem_closedBall_self hR_nn
  obtain ⟨v_star, _, hv_min⟩ :=
    (isCompact_closedBall (0 : V) R).exists_isMinOn ⟨0, h0_mem⟩ hJV_cont.continuousOn
  have hv_le_zero : J_V v_star ≤ M₀ := hv_min h0_mem
  have hv_all : ∀ v : V, J_V v_star ≤ J_V v := fun v ↦ by
    by_cases hvB : v ∈ Metric.closedBall (0 : V) R
    · exact hv_min hvB
    · have hgt : R < ‖v‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hvB
      have hsq_gt : max B 0 < ‖v‖ ^ 2 := by
        have h1 := pow_lt_pow_left₀ hgt hR_nn two_ne_zero
        rwa [Real.sq_sqrt (le_max_right B 0)] at h1
      have hB_le : B ≤ ‖E_iso v.1‖ ^ 2 := by
        rw [(E_iso.norm_map v.1).trans rfl]; exact (le_max_left B 0).trans hsq_gt.le
      have hdata_nn : 0 ≤ (2 * q ^ 2 / (K : ℝ)) *
          ∑ k : Fin K, ((E_iso v.1).eval (α k) - x k) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hmul : M₀ + lam_e ≤ lam_e * g (‖E_iso v.1‖ ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left (hB _ hB_le) hlam.le
        rwa [show lam_e * (M₀ / lam_e + 1) = M₀ + lam_e by field_simp [hlam.ne']] at h1
      have hJV_ge : M₀ + lam_e ≤ J_V v := by
        dsimp only [J_V, J]; rw [encoderRegObjective_def]; linarith
      linarith
  refine ⟨E_iso v_star.1, fun u _ ↦ ?_, exists_kernel_repr_of_mem_span v_star.2⟩
  let u' := E_iso.symm u
  let v_p : V := ⟨V.starProjection u', Submodule.starProjection_apply V u' ▸ Subtype.coe_prop _⟩
  have hpyth := norm_sq_proj_encoderKernelSpan_eq α u
  have hrem_nn : 0 ≤ ‖u' - V.starProjection u'‖ ^ 2 := sq_nonneg _
  have hnorm_le : ‖E_iso v_p.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by dsimp only [v_p, u'] at *; linarith
  have hg_le : g (‖E_iso v_p.1‖ ^ 2) ≤ g (‖u‖ ^ 2) :=
    hg_mono (sq_nonneg _) (sq_nonneg _) hnorm_le
  have hdata_eq : (∑ k : Fin K, ((E_iso v_p.1).eval (α k) - x k) ^ 2) =
      ∑ k : Fin K, (u.eval (α k) - x k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [v_p, u']; rw [eval_proj_encoderKernelSpan_eq hα u k]
  have hproj_le : J_V v_p ≤ J u := by
    dsimp only [J_V, J]; rw [encoderRegObjective_def, encoderRegObjective_def, hdata_eq]
    linarith [mul_le_mul_of_nonneg_left hg_le hlam.le]
  exact (hv_all v_p).trans hproj_le

end EncoderRepresenter

/-! ### 3. Appendix C.1 Berrut Coded Computing `L^2` Error Bound -/

/-- Berrut rational interpolation Lebesgue-constant parameter
`R = (S + 1)(S + 3)\pi^2 / 4`. -/
def berrutR (S : ℕ) : ℝ := ((S + 1 : ℝ) * (S + 3 : ℝ) * Real.pi ^ 2) / 4

theorem berrutR_def (S : ℕ) :
    berrutR S = ((S + 1 : ℝ) * (S + 3 : ℝ) * Real.pi ^ 2) / 4 := by rfl

section BerrutComparison

private lemma one_add_berrutR_le (S : ℕ) :
    1 + berrutR S ≤ (1 + 2 * Real.pi ^ 2) * (S + 1 : ℝ) ^ 2 := by
  rw [berrutR_def]; have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  nlinarith [mul_nonneg (sq_nonneg (S : ℝ)) (sq_nonneg Real.pi),
    mul_nonneg hS (sq_nonneg Real.pi), sq_nonneg Real.pi]

private lemma setIntegral_sq_le_two_mul_sq {err : ℝ → ℝ}
    (herr : MemLp err 2 (volume.restrict (Ioo (-1 : ℝ) 1))) {B : ℝ}
    (hbound : ∀ t ∈ Ioo (-1 : ℝ) 1, |err t| ≤ B) :
    (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * B ^ 2 := by
  have hint_const : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    integrable_const (B ^ 2)
  have hmono := setIntegral_mono_on herr.integrable_sq hint_const measurableSet_Ioo fun t ht ↦ by
    rw [← sq_abs (err t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound t ht) 2
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]; norm_num

private lemma berrut_rate_factor_sq_le {N S : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M) :
    2 * (2 * (1 + berrutR S) * |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M) ^ 2 ≤
      2 * Real.pi ^ 2 * (1 + 2 * Real.pi ^ 2) ^ 2 * M ^ 2 * ((S + 1 : ℝ) ^ 6 / (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hθ_nn : 0 ≤ ((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) := by positivity [Real.pi_pos]
  have hsin : |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| ≤
      ((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hθ_nn)
  have hR_nn : 0 ≤ 1 + berrutR S := by rw [berrutR_def]; positivity
  have hprod : 2 * (1 + berrutR S) *
      |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M ≤
      Real.pi * (1 + 2 * Real.pi ^ 2) * M * ((S + 1 : ℝ) ^ 3 / (N : ℝ)) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (one_add_berrutR_le S) zero_le_two) hsin
      (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 hM).trans_eq (by field_simp [hN_pos.ne'])
  have hlhs_nn : 0 ≤ 2 * (1 + berrutR S) *
      |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M := by positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlhs_nn hprod 2) zero_le_two).trans_eq
    (by field_simp [hN_pos.ne'])

/-- **Berrut coded computing `L^2` error bound (odd `N - S` form)**: if `|err(t)| \le 2(1 + R)
|\sin((S + 1)\pi / (2N))| M_2` on
`(-1, 1)`, then `\int_{-1}^1 err(t)^2\,dt \le 2 (2(1 + R) |\sin((S + 1)\pi / (2N))| M_2)^2 \le
2 \pi^2 (1 + 2\pi^2)^2 M_2^2 (S + 1)^6 / N^2`. Note `1 + R = O(S^2)` and
`\sin((S + 1)\pi / (2N)) = O(S / N)` yield `O((S + 1)^6 / N^2)` (rather than the `O(S^4 N^{-2})`
printed at compiled line 2071); for fixed `S` as `N \to \infty` the rate is `O(N^{-2})`, strictly
slower in `N` than `LeTCC`'s `O(N^{-3})`. -/
theorem berrut_l2_error_bound_odd {N S : ℕ} (hN : 1 ≤ N) {err : ℝ → ℝ}
    (herr : MemLp err 2 (volume.restrict (Ioo (-1 : ℝ) 1))) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound : ∀ t ∈ Ioo (-1 : ℝ) 1, |err t| ≤ 2 * (1 + berrutR S) *
      |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M₂) :
    (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * (2 * (1 + berrutR S) *
        |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M₂) ^ 2 ∧
      (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * Real.pi ^ 2 * (1 + 2 * Real.pi ^ 2) ^ 2 *
        M₂ ^ 2 * ((S + 1 : ℝ) ^ 6 / (N : ℝ) ^ 2) := by
  have h1 := setIntegral_sq_le_two_mul_sq herr hbound
  exact ⟨h1, h1.trans (berrut_rate_factor_sq_le hN hM₂)⟩

/-- **Berrut coded computing `L^2` error bound (even `N - S` form)**: analogous `L^2((-1, 1))`
error and `O((S + 1)^6 / N^2)`
rate bound when the uniform error factor is `M_2 + M_1`. -/
theorem berrut_l2_error_bound_even {N S : ℕ} (hN : 1 ≤ N) {err : ℝ → ℝ}
    (herr : MemLp err 2 (volume.restrict (Ioo (-1 : ℝ) 1))) {M₁ M₂ : ℝ} (hM : 0 ≤ M₂ + M₁)
    (hbound : ∀ t ∈ Ioo (-1 : ℝ) 1, |err t| ≤ 2 * (1 + berrutR S) *
      |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * (M₂ + M₁)) :
    (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * (2 * (1 + berrutR S) *
        |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * (M₂ + M₁)) ^ 2 ∧
      (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * Real.pi ^ 2 * (1 + 2 * Real.pi ^ 2) ^ 2 *
        (M₂ + M₁) ^ 2 * ((S + 1 : ℝ) ^ 6 / (N : ℝ) ^ 2) :=
  berrut_l2_error_bound_odd hN herr hM hbound

/-- **Combined parity-aware Berrut coded computing `L^2` error bound**: under the
Jahani-Nezhad--Maddah-Ali (2022) uniform error
bound on `(-1, 1)` for odd `N - S` (with `M_2`) and even `N - S` (with `M_2 + M_1`), establishes
both parity-specific `L^2` bounds together with the uniform `O((S + 1)^6 / N^2)` rate across all
`N \ge 1` and `S`. Note `1 + R = O(S^2)` and `\sin((S + 1)\pi / (2N)) = O(S / N)` yield
`O((S + 1)^6 / N^2)` (rather than `O(S^4 N^{-2})` at compiled line 2071), and `O(N^{-2})` for
fixed `S` as `N \to \infty`. -/
theorem berrut_l2_error_bound {N S : ℕ} (hN : 1 ≤ N) {err : ℝ → ℝ}
    (herr : MemLp err 2 (volume.restrict (Ioo (-1 : ℝ) 1))) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hodd : Odd (N - S) → ∀ t ∈ Ioo (-1 : ℝ) 1, |err t| ≤ 2 * (1 + berrutR S) *
      |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M₂)
    (heven : Even (N - S) → ∀ t ∈ Ioo (-1 : ℝ) 1, |err t| ≤ 2 * (1 + berrutR S) *
      |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * (M₂ + M₁)) :
    (Odd (N - S) →
      (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * (2 * (1 + berrutR S) *
          |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * M₂) ^ 2 ∧
        (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * Real.pi ^ 2 * (1 + 2 * Real.pi ^ 2) ^ 2 *
          M₂ ^ 2 * ((S + 1 : ℝ) ^ 6 / (N : ℝ) ^ 2)) ∧
      (Even (N - S) →
        (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * (2 * (1 + berrutR S) *
            |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * (M₂ + M₁)) ^ 2 ∧
          (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * Real.pi ^ 2 * (1 + 2 * Real.pi ^ 2) ^ 2 *
            (M₂ + M₁) ^ 2 * ((S + 1 : ℝ) ^ 6 / (N : ℝ) ^ 2)) ∧
      (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) ≤ 2 * Real.pi ^ 2 * (1 + 2 * Real.pi ^ 2) ^ 2 *
        (M₂ + M₁) ^ 2 * ((S + 1 : ℝ) ^ 6 / (N : ℝ) ^ 2) := by
  have ho : Odd (N - S) → _ := fun h ↦ berrut_l2_error_bound_odd hN herr hM₂ (hodd h)
  have he : Even (N - S) → _ := fun h ↦
    berrut_l2_error_bound_even hN herr (add_nonneg hM₂ hM₁) (heven h)
  refine ⟨ho, he, ?_⟩
  rcases Nat.even_or_odd (N - S) with hev | hod
  · exact (he hev).2
  · refine (ho hod).2.trans ?_
    have hM_sq : M₂ ^ 2 ≤ (M₂ + M₁) ^ 2 := pow_le_pow_left₀ hM₂ (by linarith) 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_sq (by positivity)) (by positivity)

end BerrutComparison

end Papers.arxiv_2406_00300
