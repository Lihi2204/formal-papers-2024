module

public import Papers.arxiv_2402_00382.MinimaxRate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2402_00382.LassoSuboptimality

/-!
# Polynomial Minimax Separation, Randomized Penalties, and Norm-Constrained Lasso Duality

Explicit polynomial-in-$n$ minimax separation in Corollary 1 ($d = n, B = \sqrt{n}, \sigma = 1$),
risk lower bounds for randomized data-dependent regularization rules, and exact oracle risk
equivalence between the $\ell_1$-norm-constrained Lasso and the $\ell_1$-penalized Lasso.

## Main declarations

- **Minimax rates and polynomial Lasso separation at $d = n, B = \sqrt{n}$**:
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal_example_weak_sparse_le`,
  `Papers.«arxiv-2402.00382».sparseRegMinimaxRiskReal_example_hard_sparse_le`,
  `Papers.«arxiv-2402.00382».polynomial_gap_lasso_suboptimal_example_weak_sparse`,
  `Papers.«arxiv-2402.00382».polynomial_gap_lasso_suboptimal_example_hard_sparse`.
- **Randomized data-dependent regularization rules**:
  `Papers.«arxiv-2402.00382».integrable_lassoEstimate_randomizedDataDependent_sub_sq`,
  `Papers.«arxiv-2402.00382».integral_oracleLassoSqErr_le_randomizedDataDependent`.
- **Norm-constrained Lasso estimator and exact oracle risk duality**:
  `Papers.«arxiv-2402.00382».existsUnique_constrainedLasso_minimizer`,
  `Papers.«arxiv-2402.00382».constrainedLassoEstimate`,
  `Papers.«arxiv-2402.00382».oracleLassoSqErr_le_constrainedLassoEstimate`,
  `Papers.«arxiv-2402.00382».oracleConstrainedLassoSqErr`,
  `Papers.«arxiv-2402.00382».oracleConstrainedLassoSqErr_eq_oracleLassoSqErr`,
  `Papers.«arxiv-2402.00382».sSup_oracleConstrainedLassoSqErr_eq`.

## Source correspondence

Adapted from Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*
(`arXiv:2402.00382v1`, `https://arxiv.org/abs/2402.00382`, CC0 1.0 Universal public-domain
dedication `https://creativecommons.org/publicdomain/zero/1.0/`), file
`lasso_suboptimality.tex`:
- Abstract (lines 97–102) and Section 1.4 (Corollary 1, minimax rate display at
  lines 411–414, randomized/data-dependent penalty discussion at lines 426–429, and
  $\ell_1$-norm-constrained Lasso duality at lines 429–435):
  `sparseRegMinimaxRiskReal_example_weak_sparse_le`,
  `sparseRegMinimaxRiskReal_example_hard_sparse_le`,
  `polynomial_gap_lasso_suboptimal_example_weak_sparse`,
  `polynomial_gap_lasso_suboptimal_example_hard_sparse`,
  `integrable_lassoEstimate_randomizedDataDependent_sub_sq`,
  `integral_oracleLassoSqErr_le_randomizedDataDependent`,
  `existsUnique_constrainedLasso_minimizer`, `constrainedLassoEstimate`,
  `oracleLassoSqErr_le_constrainedLassoEstimate`, `oracleConstrainedLassoSqErr`,
  `oracleConstrainedLassoSqErr_eq_oracleLassoSqErr`, `sSup_oracleConstrainedLassoSqErr_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2402_00382

/-! ### 1. Minimax Rate Upper Bounds and Polynomial Separation at $d = n, B = \sqrt{n}$ -/

section ExamplePolynomialSeparation

private lemma sqrt_one_add_log_div_rpow_sq {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
      (1 + Real.log n) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  rw [div_pow, Real.sq_sqrt (by linarith), ← Real.rpow_two ((n : ℝ) ^ (1 / 4 : ℝ)),
    ← Real.rpow_mul hn_pos.le, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma sqrt_one_add_log_div_rpow_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  have ht4 : t ^ (4 : ℕ) = (n : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hlog_le : 1 + Real.log n ≤ 4 * t := by
    rw [← ht4, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_le_sub_one_of_pos ht_pos]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [sqrt_one_add_log_div_rpow_sq hn, mul_pow,
    ← Real.rpow_two ((n : ℝ) ^ (-(1 / 8 : ℝ))), ← Real.rpow_mul hn_pos.le,
    show -(1 / 8 : ℝ) * 2 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
  have ht2 : t ^ 2 = Real.sqrt n := by
    dsimp [t]; rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [← ht2]; change (1 + Real.log n) / t ^ 2 ≤ (2 : ℝ) ^ 2 * t⁻¹
  rw [div_le_iff₀ (sq_pos_of_pos ht_pos), show (2 : ℝ) ^ 2 * t⁻¹ * t ^ 2 =
    4 * t * (t⁻¹ * t) by ring, inv_mul_cancel₀ ht_pos.ne', mul_one]
  exact hlog_le

/-- Non-asymptotic minimax $\ell_2^2$ estimation rate in the weak-sparsity example regime
$d = n$, $B = \sqrt{n}$, $\sigma = R = 1$: for every $1 \le n$ and $p \in (0, 1]$,
$\mathfrak{M}_{n, n}(p, 1, 1, \sqrt{n}) \le 6 (\sqrt{1 + \log n} / n^{1 / 4})^{2 - p}$. -/
theorem sparseRegMinimaxRiskReal_example_weak_sparse_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    sparseRegMinimaxRiskReal n n p 1 1 (Real.sqrt n) ≤
      6 * (Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 - p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hB : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog_en : Real.log (Real.exp 1 * n) = 1 + Real.log n := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
  set q : ℝ := Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_pow : q ^ (2 - p) = ((1 + Real.log n) / Real.sqrt n) ^ (1 - p / 2) := by
    rw [← sqrt_one_add_log_div_rpow_sq hn, ← Real.rpow_two q, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  rw [hq_pow]
  rcases le_or_gt (1 + Real.log n) (Real.sqrt n) with hreg | hhigh
  · set τn : ℝ := Real.sqrt (1 ^ 2 * Real.sqrt n / (1 ^ 2 * (n : ℝ)))
    have hτn_sq : τn ^ 2 = 1 / Real.sqrt n := by
      dsimp [τn]; rw [Real.sq_sqrt (by positivity), one_pow, one_mul, one_mul,
        div_eq_div_iff hn_pos.ne' hB.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
    have hlo : 1 / (n : ℝ) ^ (2 / p) ≤ τn ^ 2 := by
      rw [hτn_sq]; refine one_div_le_one_div_of_le hB ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by rw [le_div_iff₀ hp.1]; linarith [hp.2])
    have hhi : τn ^ 2 ≤ (Real.log (Real.exp 1 * n))⁻¹ := by
      rw [hτn_sq, hlog_en, one_div]; exact inv_anti₀ (by linarith) hreg
    have hup := (sparseRegMinimaxRiskReal_weak_sparse_bounds hn le_rfl hp one_pos one_pos hB
      hlo hhi).2
    have hτn_pos : 0 < τn := Real.sqrt_pos.mpr (by positivity)
    have hτn_le1 : τn ≤ 1 := (sq_le_one_iff₀ hτn_pos.le).mp
      (hτn_sq.trans_le ((div_le_one hB).mpr (Real.sqrt_one ▸ Real.sqrt_le_sqrt hn1)))
    have hlog_le : Real.log (Real.exp 1 * n * τn ^ p) ≤ 1 + Real.log n :=
      (Real.log_le_log (by positivity) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hτn_pos.le hτn_le1 hp.1.le) (by positivity))).trans_eq hlog_en
    have hprod_le : τn ^ 2 * Real.log (Real.exp 1 * n * τn ^ p) ≤
        (1 + Real.log n) / Real.sqrt n := by
      rw [hτn_sq, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_le hB.le
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * n * τn ^ p) := by
      have h1 : (n : ℝ) ^ (-(2 / p)) ≤ τn ^ 2 := by
        simpa only [one_div, Real.rpow_neg hn_pos.le] using hlo
      have hp2 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) h1 (half_pos hp.1).le
      rw [← Real.rpow_mul hn_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp.1.ne'],
        Real.rpow_neg_one, ← Real.rpow_two τn, ← Real.rpow_mul hτn_pos.le,
        show (2 : ℝ) * (p / 2) = p by ring] at hp2
      have hntp := (mul_inv_cancel₀ hn_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hp2 hn_pos.le)
      rw [mul_assoc]
      exact (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le hntp))
    have hprod_nn : 0 ≤ τn ^ 2 * Real.log (Real.exp 1 * n * τn ^ p) :=
      mul_nonneg (sq_nonneg τn) (zero_le_one.trans hlog_ge1)
    exact hup.trans ((by ring_nf : 6 * (1 : ℝ) ^ 2 *
      (τn ^ 2 * Real.log (Real.exp 1 * n * τn ^ p)) ^ (1 - p / 2) =
      6 * (τn ^ 2 * Real.log (Real.exp 1 * n * τn ^ p)) ^ (1 - p / 2)).trans_le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hprod_nn hprod_le (by linarith [hp.2]))
        (by norm_num)))
  · have hzero_le : sparseRegMinimaxRisk n n p 1 1 (Real.sqrt n) ≤ 1 := by
      rw [sparseRegMinimaxRisk_def]
      refine (iInf₂_le (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
        (fun _ _ ↦ measurable_const)).trans (iSup₂_le fun X _ ↦ iSup₂_le fun θstar hθ ↦ ?_)
      have hnorm : ‖(0 : EuclideanSpace ℝ (Fin n)) - θstar‖ ^ 2 ≤ 1 := by
        rw [zero_sub, norm_neg]
        exact (sq_le_one_iff₀ (norm_nonneg _)).mpr
          ((EuclideanSpace.norm_le_lpQuasiNorm ⟨hp.1, hp.2.trans (by norm_num)⟩ θstar).trans hθ)
      refine (lintegral_mono fun _ ↦ (ENNReal.ofReal_le_ofReal hnorm).trans_eq
        ENNReal.ofReal_one).trans_eq ?_
      rw [lintegral_const, measure_univ, mul_one]
    have hreal_le : sparseRegMinimaxRiskReal n n p 1 1 (Real.sqrt n) ≤ 1 := by
      rw [sparseRegMinimaxRiskReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hzero_le).trans_eq ENNReal.toReal_one
    have hone_le : 1 ≤ ((1 + Real.log n) / Real.sqrt n) ^ (1 - p / 2) :=
      Real.one_le_rpow ((one_le_div hB).mpr hhigh.le) (by linarith [hp.2])
    linarith

/-- Non-asymptotic minimax $\ell_2^2$ estimation rate in the hard-sparsity example regime
$d = n$, $B = \sqrt{n}$, $\sigma = 1$, $s = 1$: for every $1 \le n$,
$\mathfrak{M}_{n, n}(0, 1, 1, \sqrt{n}) \le 2 (\sqrt{1 + \log n} / n^{1 / 4})^2$. -/
theorem sparseRegMinimaxRiskReal_example_hard_sparse_le {n : ℕ} (hn : 1 ≤ n) :
    sparseRegMinimaxRiskReal n n 0 1 1 (Real.sqrt n) ≤
      2 * (Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hup := (sparseRegMinimaxRiskReal_hard_sparse_bounds (n := n) (d := n) (s := 1) hn le_rfl
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) one_pos hB).2
  rw [Nat.cast_one] at hup
  refine hup.trans_eq ?_
  rw [sqrt_one_add_log_div_rpow_sq hn, div_one,
    Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
  have hdiv : Real.sqrt n / (n : ℝ) = 1 / Real.sqrt n := by
    rw [div_eq_div_iff hn_pos.ne' hB.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
  rw [one_pow, one_mul, mul_one, hdiv]; ring

/-- Explicit polynomial-in-$n$ multiplicative suboptimality separation between the Lasso and
minimax risk under weak sparsity at $d = n$, $B = \sqrt{n}$, $\sigma = R = 1$ ($p \in (0, 1]$). -/
theorem polynomial_gap_lasso_suboptimal_example_weak_sparse {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    sparseRegMinimaxRiskReal n n p 1 1 (Real.sqrt n) ≤
        24 * (n : ℝ) ^ (-(2 - p) / 8) ∧
      (3 / 160000 : ℝ) * (n : ℝ) ^ ((2 - p) / 8) *
          sparseRegMinimaxRiskReal n n p 1 1 (Real.sqrt n) ≤
        sSup ((fun X ↦ sSup ((fun θstar ↦
            ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar 1) ''
          EuclideanSpace.lpQuasiBall (ι := Fin n) p 1)) '' designClass n n (Real.sqrt n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_nn : 0 ≤ 2 - p := by linarith [hp.2]
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hpow_le : (Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 - p) ≤
      4 * (n : ℝ) ^ (-(2 - p) / 8) := by
    calc
      (Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 - p)
          ≤ (2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) ^ (2 - p) :=
            Real.rpow_le_rpow (by positivity) (sqrt_one_add_log_div_rpow_le hn) hexp_nn
      _ = (2 : ℝ) ^ (2 - p) * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ (2 - p) :=
            Real.mul_rpow zero_le_two (Real.rpow_nonneg hn_pos.le _)
      _ ≤ 4 * (n : ℝ) ^ (-(2 - p) / 8) := by
            rw [← Real.rpow_mul hn_pos.le, show -(1 / 8 : ℝ) * (2 - p) = -(2 - p) / 8 by ring]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [hp.1] : 2 - p ≤ 2)).trans_eq (by norm_num)
  have hminimax_le : sparseRegMinimaxRiskReal n n p 1 1 (Real.sqrt n) ≤
      24 * (n : ℝ) ^ (-(2 - p) / 8) :=
    (sparseRegMinimaxRiskReal_example_weak_sparse_le hn hp).trans (by linarith)
  refine ⟨hminimax_le, ?_⟩
  have hprod := mul_le_mul_of_nonneg_left hminimax_le
    (by positivity : 0 ≤ (3 / 160000 : ℝ) * (n : ℝ) ^ ((2 - p) / 8))
  have hcancel : (3 / 160000 : ℝ) * (n : ℝ) ^ ((2 - p) / 8) *
      (24 * (n : ℝ) ^ (-(2 - p) / 8)) = 9 / 20000 := by
    rw [show (3 / 160000 : ℝ) * (n : ℝ) ^ ((2 - p) / 8) * (24 * (n : ℝ) ^ (-(2 - p) / 8)) =
      (9 / 20000 : ℝ) * ((n : ℝ) ^ ((2 - p) / 8) * (n : ℝ) ^ (-(2 - p) / 8)) by ring,
      ← Real.rpow_add hn_pos, show (2 - p) / 8 + -(2 - p) / 8 = 0 by ring, Real.rpow_zero, mul_one]
  exact (hprod.trans_eq hcancel).trans (lasso_suboptimal_example_weak_sparse hn hp)

/-- Explicit polynomial-in-$n$ multiplicative suboptimality separation between the Lasso and
minimax risk under hard sparsity at $d = n$, $B = \sqrt{n}$, $\sigma = 1$, $s = 1$. -/
theorem polynomial_gap_lasso_suboptimal_example_hard_sparse {n : ℕ} (hn : 1 ≤ n) :
    sparseRegMinimaxRiskReal n n 0 1 1 (Real.sqrt n) ≤
        8 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      (9 / 160000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
          sparseRegMinimaxRiskReal n n 0 1 1 (Real.sqrt n) ≤
        sSup ((fun X ↦ sSup ((fun θstar ↦
            ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar 1) ''
          EuclideanSpace.lpQuasiBall (ι := Fin n) 0 1)) '' designClass n n (Real.sqrt n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hsq_le : (Real.sqrt (1 + Real.log n) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤
      4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine ((sq_le_sq₀ (by positivity) (by positivity)).mpr
      (sqrt_one_add_log_div_rpow_le hn)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_two ((n : ℝ) ^ (-(1 / 8 : ℝ))), ← Real.rpow_mul hn_pos.le]
    norm_num
  have hminimax_le : sparseRegMinimaxRiskReal n n 0 1 1 (Real.sqrt n) ≤
      8 * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    (sparseRegMinimaxRiskReal_example_hard_sparse_le hn).trans (by linarith)
  refine ⟨hminimax_le, ?_⟩
  have hprod := mul_le_mul_of_nonneg_left hminimax_le
    (by positivity : 0 ≤ (9 / 160000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))
  have hcancel : (9 / 160000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
      (8 * (n : ℝ) ^ (-(1 / 4 : ℝ))) = 9 / 20000 := by
    rw [show (9 / 160000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
      (9 / 20000 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) by ring,
      ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  exact (hprod.trans_eq hcancel).trans (lasso_suboptimal_example_hard_sparse hn)

end ExamplePolynomialSeparation

/-! ### 2. Randomized Regularization Rules and Norm-Constrained Lasso Duality -/

section RandomizedAndConstrainedLasso

/-- For $1 \le n$, $X^{\mathsf{T}} X \succ 0$, any probability space $(\Omega, \mu)$, and any
jointly measurable nonnegative randomized penalty rule `lamHat`, the squared Euclidean error
`q ↦ ‖lassoEstimate (lamHat q) X q.1 - θstar‖ ^ 2` is integrable under
`(linearRegMeasure X θstar σ).prod μ`. -/
theorem integrable_lassoEstimate_randomizedDataDependent_sub_sq {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {lamHat : EuclideanSpace ℝ (Fin n) × Ω → ℝ} (hmeas : Measurable lamHat)
    (hnn : ∀ q, 0 ≤ lamHat q) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun q ↦ ‖lassoEstimate (lamHat q) X q.1 - θstar‖ ^ 2)
      ((linearRegMeasure X θstar σ).prod μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Ici (0 : ℝ) ×ˢ Set.univ
  let g : EuclideanSpace ℝ (Fin n) × Ω → S := fun q ↦ ⟨(lamHat q, q.1), ⟨hnn q, trivial⟩⟩
  have hmeas_est : Measurable (fun q ↦ lassoEstimate (lamHat q) X q.1) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_lassoEstimate hn hX)).measurable.comp
      (Measurable.subtype_mk (hmeas.prodMk measurable_fst) : Measurable g)
  let M : ℝ := 2 * (‖olsCLM X‖ + 1)
  have hdom_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      2 * M ^ 2 * ‖y‖ ^ 2 + 2 * ‖θstar‖ ^ 2) (linearRegMeasure X θstar σ) :=
    ((IsGaussian.memLp_two_id (μ := linearRegMeasure X θstar σ)).integrable_norm_pow'.const_mul
      (2 * M ^ 2)).add (integrable_const _)
  refine (hdom_y.comp_fst μ).mono'
    (((hmeas_est.sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; set ϑHat := lassoEstimate (lamHat q) X q.1
  have hopt := lassoObj_lassoEstimate_le hn hX (hnn q) q.1 0
  rw [lassoObj_def, lassoObj_def] at hopt
  simp only [map_zero, zero_sub, norm_neg, PiLp.zero_apply, abs_zero, Finset.sum_const_zero,
    mul_zero, add_zero] at hopt
  have hpen_nn : 0 ≤ 2 * lamHat q * ∑ i : Fin d, |ϑHat i| :=
    mul_nonneg (mul_nonneg zero_le_two (hnn q)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hres : ‖X.toEuclideanLin ϑHat - q.1‖ ≤ ‖q.1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (le_of_mul_le_mul_left (by linarith) (one_div_pos.mpr hn_pos))
  have htri : ‖X.toEuclideanLin ϑHat‖ ≤ 2 * ‖q.1‖ := by
    have h1 := norm_add_le (X.toEuclideanLin ϑHat - q.1) q.1; rw [sub_add_cancel] at h1; linarith
  have hϑ_le : ‖ϑHat‖ ≤ M * ‖q.1‖ := calc
    ‖ϑHat‖ = ‖olsCLM X (X.toEuclideanLin ϑHat)‖ := by
      rw [olsCLM_apply, olsEstimate_toEuclideanLin hX]
    _ ≤ (‖olsCLM X‖ + 1) * (2 * ‖q.1‖) :=
      ((olsCLM X).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left htri (by positivity)))
    _ = M * ‖q.1‖ := by dsimp [M]; ring
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le ϑHat θstar).trans (add_le_add_left hϑ_le _)) 2
  nlinarith [sq_nonneg (M * ‖q.1‖ - ‖θstar‖)]

/-- For $1 \le n$, $X^{\mathsf{T}} X \succ 0$, any probability space $(\Omega, \mu)$, and any
jointly measurable positive randomized penalty rule `lamHat`, expected `oracleLassoSqErr` bounds
the expected squared error of `lassoEstimate (lamHat ·) X` from below. -/
theorem integral_oracleLassoSqErr_le_randomizedDataDependent {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {lamHat : EuclideanSpace ℝ (Fin n) × Ω → ℝ} (hmeas : Measurable lamHat)
    (hpos : ∀ q, 0 < lamHat q) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) ≤
      ∫ q, ‖lassoEstimate (lamHat q) X q.1 - θstar‖ ^ 2
        ∂((linearRegMeasure X θstar σ).prod μ) := by
  have hint_ora : Integrable (fun q : EuclideanSpace ℝ (Fin n) × Ω ↦ oracleLassoSqErr X θstar q.1)
      ((linearRegMeasure X θstar σ).prod μ) :=
    (integrable_oracleLassoSqErr hn hX θstar σ).comp_fst μ
  have heq : (∫ q, oracleLassoSqErr X θstar q.1 ∂((linearRegMeasure X θstar σ).prod μ)) =
      ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ := by
    rw [integral_prod _ hint_ora]; simp only [integral_const, probReal_univ, one_smul]
  rw [← heq]
  exact integral_mono hint_ora (integrable_lassoEstimate_randomizedDataDependent_sub_sq hn hX μ
    hmeas (fun q ↦ (hpos q).le) θstar σ) fun q ↦ oracleLassoSqErr_le X θstar q.1 (hpos q)

private lemma norm_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  refine (EuclideanSpace.norm_le_lpQuasiNorm ⟨zero_lt_one, by norm_num⟩ v).trans_eq ?_
  rw [EuclideanSpace.lpQuasiNorm_of_ne_zero one_ne_zero, div_self one_ne_zero, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_one |v i|

private lemma convex_midpoint_norm_sq_eq {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 4 : ℝ) * ‖v - u‖ ^ 2 := by
  have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = u + (1 / 2 : ℝ) • (v - u) := by module
  rw [hcomb, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : ⟪u, (1 / 2 : ℝ) • (v - u)⟫ = (1 / 2 : ℝ) * (⟪v, u⟫ - ‖u‖ ^ 2) := by
    rw [inner_smul_right, inner_sub_right, real_inner_comm u v, real_inner_self_eq_norm_sq]
  rw [hinner, norm_sub_sq_real v u]; ring

/-- Existence and uniqueness of the $\ell_1$-norm-constrained Lasso minimizer
$\arg\min_{\|\vartheta\|_1 \le r} \|X \vartheta - y\|_2^2$ when $X^{\mathsf{T}} X \succ 0$ and
$0 \le r$. -/
theorem existsUnique_constrainedLasso_minimizer {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin n)) :
    ∃! ϑHat : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, |ϑHat i| ≤ r) ∧
        ∀ ϑ : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, |ϑ i| ≤ r) →
          ‖X.toEuclideanLin ϑHat - y‖ ^ 2 ≤ ‖X.toEuclideanLin ϑ - y‖ ^ 2 := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {ϑ | ∑ i : Fin d, |ϑ i| ≤ r}
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by simp [K, hr]
  have hclosed : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have hsub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := fun ϑ hϑ ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (norm_le_sum_abs ϑ).trans hϑ
  have hK : IsCompact K := (isCompact_closedBall 0 r).of_isClosed_subset hclosed hsub
  have hcont : Continuous (fun ϑ : EuclideanSpace ℝ (Fin d) ↦ ‖X.toEuclideanLin ϑ - y‖ ^ 2) :=
    ((X.toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const).norm).pow 2
  obtain ⟨ϑHat, hHat_mem, hmin⟩ := hK.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨ϑHat, ⟨hHat_mem, fun ϑ hϑ ↦ hmin hϑ⟩, fun ϑ' ⟨h'_mem, h'_min⟩ ↦ ?_⟩
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ϑHat + (1 / 2 : ℝ) • ϑ'
  have hm_mem : m ∈ K := by
    change ∑ i : Fin d, |m i| ≤ r
    have hle : ∑ i : Fin d, |m i| ≤
        (1 / 2 : ℝ) * (∑ i : Fin d, |ϑHat i|) + (1 / 2 : ℝ) * (∑ i : Fin d, |ϑ' i|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [m, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
    have h1 : ∑ i : Fin d, |ϑHat i| ≤ r := hHat_mem
    have h2 : ∑ i : Fin d, |ϑ' i| ≤ r := h'_mem
    linarith
  have hres : X.toEuclideanLin m - y =
      (1 / 2 : ℝ) • (X.toEuclideanLin ϑHat - y) + (1 / 2 : ℝ) • (X.toEuclideanLin ϑ' - y) := by
    simp only [m, map_add, map_smul]; module
  have hmid : ‖X.toEuclideanLin m - y‖ ^ 2 =
      (1 / 2 : ℝ) * ‖X.toEuclideanLin ϑHat - y‖ ^ 2 +
        (1 / 2 : ℝ) * ‖X.toEuclideanLin ϑ' - y‖ ^ 2 -
        (1 / 4 : ℝ) * ‖X.toEuclideanLin (ϑ' - ϑHat)‖ ^ 2 := by
    rw [hres, convex_midpoint_norm_sq_eq, sub_sub_sub_cancel_right, ← map_sub]
  have hm_ge : ‖X.toEuclideanLin ϑHat - y‖ ^ 2 ≤ ‖X.toEuclideanLin m - y‖ ^ 2 := hmin hm_mem
  have h'_le : ‖X.toEuclideanLin ϑ' - y‖ ^ 2 ≤ ‖X.toEuclideanLin ϑHat - y‖ ^ 2 :=
    h'_min ϑHat hHat_mem
  have hsq0 : ‖X.toEuclideanLin (ϑ' - ϑHat)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hnorm0 : ‖ϑ' - ϑHat‖ ≤ (‖olsCLM X‖ + 1) * ‖X.toEuclideanLin (ϑ' - ϑHat)‖ := calc
    ‖ϑ' - ϑHat‖ = ‖olsCLM X (X.toEuclideanLin (ϑ' - ϑHat))‖ := by
      rw [olsCLM_apply, olsEstimate_toEuclideanLin hX]
    _ ≤ (‖olsCLM X‖ + 1) * ‖X.toEuclideanLin (ϑ' - ϑHat)‖ :=
      ((olsCLM X).le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [sq_eq_zero_iff.mp hsq0, mul_zero] at hnorm0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))

/-- Norm-constrained Lasso estimator $\hat{\theta}^{\mathrm{con}}_r(X, y) =
\arg\min_{\|\vartheta\|_1 \le r} \|X \vartheta - y\|_2^2$, totalized to $0$ outside
$X^{\mathsf{T}} X \succ 0 \land 0 \le r$. -/
noncomputable def constrainedLassoEstimate {n d : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ ((Xᵀ * X).PosDef ∧ 0 ≤ r) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_constrainedLasso_minimizer h.1 h.2 y).choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».constrainedLassoEstimate`. -/
lemma constrainedLassoEstimate_def {n d : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    constrainedLassoEstimate r X y =
      @dite _ ((Xᵀ * X).PosDef ∧ 0 ≤ r) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_constrainedLasso_minimizer h.1 h.2 y).choose) (fun _ ↦ 0) := by
  rfl

attribute [irreducible] constrainedLassoEstimate

private lemma constrainedLassoEstimate_eq_iff {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    ϑ = constrainedLassoEstimate r X y ↔
      (∑ i : Fin d, |ϑ i| ≤ r) ∧
        ∀ ϑ' : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, |ϑ' i| ≤ r) →
          ‖X.toEuclideanLin ϑ - y‖ ^ 2 ≤ ‖X.toEuclideanLin ϑ' - y‖ ^ 2 := by
  have hcond : (Xᵀ * X).PosDef ∧ 0 ≤ r := ⟨hX, hr⟩
  rw [constrainedLassoEstimate_def]; simp only [hcond]
  exact ⟨fun h ↦ h ▸ (existsUnique_constrainedLasso_minimizer hX hr y).choose_spec.1,
    fun h ↦ (existsUnique_constrainedLasso_minimizer hX hr y).choose_spec.2 ϑ h⟩

private lemma lassoEstimate_eq_constrainedLassoEstimate {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    lassoEstimate lam X y =
      constrainedLassoEstimate (∑ i : Fin d, |(lassoEstimate lam X y) i|) X y := by
  set ϑHat := lassoEstimate lam X y; set r := ∑ i : Fin d, |ϑHat i|
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (constrainedLassoEstimate_eq_iff hX hr y ϑHat).mpr ⟨le_rfl, fun ϑ' hϑ' ↦ ?_⟩
  have hopt := lassoObj_lassoEstimate_le hn hX hlam y ϑ'
  rw [lassoObj_def, lassoObj_def] at hopt
  have hpen : 2 * lam * (∑ i : Fin d, |ϑ' i|) ≤ 2 * lam * r :=
    mul_le_mul_of_nonneg_left hϑ' (mul_nonneg zero_le_two hlam)
  exact le_of_mul_le_mul_left (by linarith) (one_div_pos.mpr (Nat.cast_pos.mpr hn))

private lemma lassoEstimate_eq_zero_of_large {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    let lamMax : ℝ := (1 / (n : ℝ)) * ‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ + 1
    0 < lamMax ∧ lassoEstimate lamMax X y = 0 := by
  intro lamMax; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < lamMax := by dsimp [lamMax]; positivity
  refine ⟨hpos, ((lassoEstimate_eq_iff hn hX hpos.le y 0).mpr fun ϑ' ↦ ?_).symm⟩
  rw [lassoObj_def, lassoObj_def]
  simp only [map_zero, zero_sub, norm_neg, PiLp.zero_apply, abs_zero, Finset.sum_const_zero,
    mul_zero, add_zero]
  set L : ℝ := ‖X.toEuclideanLin.toContinuousLinearMap‖
  have hXϑ : ‖X.toEuclideanLin ϑ'‖ ≤ L * ∑ i : Fin d, |ϑ' i| :=
    (X.toEuclideanLin.toContinuousLinearMap.le_opNorm ϑ').trans
      (mul_le_mul_of_nonneg_left (norm_le_sum_abs ϑ') (norm_nonneg _))
  have hinner : ⟪X.toEuclideanLin ϑ', y⟫ ≤ L * ‖y‖ * ∑ i : Fin d, |ϑ' i| :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hXϑ (norm_nonneg y)).trans_eq
      (by ring))
  have hsq : ‖y‖ ^ 2 - 2 * L * ‖y‖ * (∑ i : Fin d, |ϑ' i|) ≤ ‖X.toEuclideanLin ϑ' - y‖ ^ 2 := by
    rw [norm_sub_sq_real]; nlinarith [sq_nonneg ‖X.toEuclideanLin ϑ'‖]
  have hmul := mul_le_mul_of_nonneg_left hsq (one_div_nonneg.mpr hn_pos.le)
  have hsum_nn : 0 ≤ ∑ i : Fin d, |ϑ' i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hid : (1 / (n : ℝ)) * (‖y‖ ^ 2 - 2 * L * ‖y‖ * ∑ i : Fin d, |ϑ' i|) +
      2 * lamMax * ∑ i : Fin d, |ϑ' i| =
      (1 / (n : ℝ)) * ‖y‖ ^ 2 + 2 * ∑ i : Fin d, |ϑ' i| := by dsimp [lamMax, L]; ring
  linarith

/-- For $1 \le n$, $X^{\mathsf{T}} X \succ 0$, $\theta^\star \in \mathbb{R}^d$,
$y \in \mathbb{R}^n$, and any radius $0 \le r$, `oracleLassoSqErr X θstar y` is bounded above by
the squared error of `constrainedLassoEstimate r X y`. -/
theorem oracleLassoSqErr_le_constrainedLassoEstimate {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef) (θstar : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    oracleLassoSqErr X θstar y ≤ ‖constrainedLassoEstimate r X y - θstar‖ ^ 2 := by
  let l1Norm : EuclideanSpace ℝ (Fin d) → ℝ := fun ϑ ↦ ∑ i : Fin d, |ϑ i|
  let g : ℝ → ℝ := fun t ↦ l1Norm (lassoEstimate t X y)
  rcases le_or_gt (g 0) r with hle | hlt
  · have hols_eq : olsEstimate X y = constrainedLassoEstimate r X y := by
      refine (constrainedLassoEstimate_eq_iff hX hr y (olsEstimate X y)).mpr ⟨?_, fun ϑ' _ ↦ ?_⟩
      · simpa only [g, l1Norm, lassoEstimate_zero hn hX y] using hle
      · have h0 := lassoObj_lassoEstimate_le hn hX le_rfl y ϑ'
        rw [lassoEstimate_zero hn hX y, lassoObj_def, lassoObj_def] at h0
        simp only [mul_zero, zero_mul, add_zero] at h0
        exact le_of_mul_le_mul_left h0 (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    rw [← hols_eq]; exact oracleLassoSqErr_le_ols hn hX θstar y
  · obtain ⟨hMax_pos, hMax_zero⟩ := lassoEstimate_eq_zero_of_large hn hX y
    set lamMax : ℝ := (1 / (n : ℝ)) * ‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ + 1
    have hcont_l1 : Continuous l1Norm := by dsimp [l1Norm]; fun_prop
    have hcont_g : ContinuousOn g (Set.Icc 0 lamMax) :=
      hcont_l1.comp_continuousOn (((continuousOn_lassoEstimate hn hX).comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, trivial⟩).mono
          Set.Icc_subset_Ici_self)
    have hgMax : g lamMax = 0 := by simp [g, l1Norm, hMax_zero]
    obtain ⟨lam, hlam_mem, hg_lam⟩ :=
      intermediate_value_Icc' hMax_pos.le hcont_g ⟨hgMax.trans_le hr, hlt.le⟩
    have hlam_ne0 : lam ≠ 0 := fun h0 ↦ hlt.ne (hg_lam.symm.trans (congrArg g h0))
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 (Ne.symm hlam_ne0)
    have hest : lassoEstimate lam X y = constrainedLassoEstimate r X y := by
      simpa only [g, l1Norm, hg_lam] using
        lassoEstimate_eq_constrainedLassoEstimate hn hX hlam_mem.1 y
    rw [← hest]; exact oracleLassoSqErr_le X θstar y hlam_pos

/-- Instance-optimal oracle $\ell_1$-constrained Lasso squared error
$\inf_{r > 0} \|\hat{\theta}^{\mathrm{con}}_r(X, y) - \theta^\star\|_2^2$. -/
noncomputable def oracleConstrainedLassoSqErr {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ r : Set.Ioi (0 : ℝ), ‖constrainedLassoEstimate r.1 X y - θstar‖ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».oracleConstrainedLassoSqErr`. -/
lemma oracleConstrainedLassoSqErr_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    oracleConstrainedLassoSqErr X θstar y =
      ⨅ r : Set.Ioi (0 : ℝ), ‖constrainedLassoEstimate r.1 X y - θstar‖ ^ 2 := by rfl

attribute [irreducible] oracleConstrainedLassoSqErr

private lemma oracleConstrainedLassoSqErr_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    oracleConstrainedLassoSqErr X θstar y ≤ ‖constrainedLassoEstimate r X y - θstar‖ ^ 2 := by
  rw [oracleConstrainedLassoSqErr_def]
  exact ciInf_le (f := fun t : Set.Ioi (0 : ℝ) ↦ ‖constrainedLassoEstimate t.1 X y - θstar‖ ^ 2)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ ⟨r, hr⟩

/-- Exact pointwise oracle risk equivalence between the $\ell_1$-constrained Lasso and the
$\ell_1$-penalized Lasso when $1 \le n$ and $X^{\mathsf{T}} X \succ 0$:
$\inf_{r > 0} \|\hat{\theta}^{\mathrm{con}}_r(X, y) - \theta^\star\|_2^2 =
\inf_{\lambda > 0} \|\hat{\theta}_\lambda(X, y) - \theta^\star\|_2^2$. -/
theorem oracleConstrainedLassoSqErr_eq_oracleLassoSqErr {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    oracleConstrainedLassoSqErr X θstar y = oracleLassoSqErr X θstar y := by
  have _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine le_antisymm ?_ ?_
  · rw [oracleLassoSqErr_def]; refine le_ciInf fun lam ↦ ?_
    set ϑHat := lassoEstimate lam.1 X y; set r := ∑ i : Fin d, |ϑHat i|
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (ϑHat i))
      with hr0 | hr_pos
    · have hϑ0 : ϑHat = 0 :=
        norm_eq_zero.mp (le_antisymm ((norm_le_sum_abs ϑHat).trans hr0.symm.le) (norm_nonneg _))
      rw [hϑ0, zero_sub, norm_neg]; by_contra hlt; push Not at hlt
      let Δ : ℝ := oracleConstrainedLassoSqErr X θstar y - ‖θstar‖ ^ 2
      have hΔ : 0 < Δ := sub_pos.mpr hlt
      let δ : ℝ := min 1 (Δ / (2 * (2 * ‖θstar‖ + 1)))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hΔ (by positivity))
      let u := constrainedLassoEstimate δ X y
      have hu_l1 : ∑ i : Fin d, |u i| ≤ δ :=
        ((constrainedLassoEstimate_eq_iff hX hδ.le y u).mp rfl).1
      have hu_norm : ‖u‖ ≤ δ := (norm_le_sum_abs u).trans hu_l1
      have htri : ‖u - θstar‖ ^ 2 ≤ (δ + ‖θstar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le u θstar).trans (add_le_add_left hu_norm _)) 2
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ * (2 * ‖θstar‖ + 1) ≤ Δ / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right 1 _) (by positivity)).trans_eq
          (by field_simp [(by positivity : (0 : ℝ) < 2 * ‖θstar‖ + 1).ne'])
      have hinf_le : oracleConstrainedLassoSqErr X θstar y ≤ ‖u - θstar‖ ^ 2 :=
        oracleConstrainedLassoSqErr_le X θstar y hδ
      have hexp : (δ + ‖θstar‖) ^ 2 = ‖θstar‖ ^ 2 + δ ^ 2 + 2 * δ * ‖θstar‖ := by ring
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith [hδ, hδ1]
      have hδ_lin : 2 * δ * ‖θstar‖ + δ ≤ Δ / 2 := by linarith [hδ2]
      have hΔ_def : Δ = oracleConstrainedLassoSqErr X θstar y - ‖θstar‖ ^ 2 := rfl
      linarith [htri, hexp, hδ_sq, hδ_lin, hinf_le, hΔ, hΔ_def]
    · have heq : ϑHat = constrainedLassoEstimate r X y :=
        lassoEstimate_eq_constrainedLassoEstimate hn hX lam.2.le y
      rw [heq]; exact oracleConstrainedLassoSqErr_le X θstar y hr_pos
  · rw [oracleConstrainedLassoSqErr_def]
    exact le_ciInf fun r ↦ oracleLassoSqErr_le_constrainedLassoEstimate hn hX θstar y r.2.le

/-- Exact equality of design-class worst-case oracle risk between the $\ell_1$-constrained Lasso
and the $\ell_1$-penalized Lasso over $\mathcal{X}_{n, d}(B)$ and any parameter set $\Theta$. -/
theorem sSup_oracleConstrainedLassoSqErr_eq {n d : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    (σ : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    sSup ((fun X ↦ sSup ((fun θstar ↦
        ∫ y, oracleConstrainedLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) '' Θ)) ''
      designClass n d B) =
    sSup ((fun X ↦ sSup ((fun θstar ↦
        ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) '' Θ)) ''
      designClass n d B) := by
  have hfun : ∀ X ∈ designClass n d B, ∀ θstar : EuclideanSpace ℝ (Fin d),
      oracleConstrainedLassoSqErr X θstar = oracleLassoSqErr X θstar :=
    fun X hX θstar ↦ funext (oracleConstrainedLassoSqErr_eq_oracleLassoSqErr hn
      (posDef_gram_of_mem_designClass hn hB hX) θstar)
  refine congrArg sSup (Set.image_congr fun X hX ↦ ?_)
  exact congrArg sSup (Set.image_congr fun θstar _ ↦ by rw [hfun X hX θstar])

end RandomizedAndConstrainedLasso

end Papers.arxiv_2402_00382
