module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v1),
   https://arxiv.org/abs/2412.05906v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.QuadraticGibbs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_05906.BellmanStep
public import Papers.arxiv_2412_05906.Defs
public import Papers.arxiv_2412_05906.MeanVarianceALM
public import Papers.arxiv_2412_05906.OptimalLQ
public import Papers.arxiv_2412_05906.PolicyEvaluation
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Greedy Bellman Update and Multi-Step Policy Iteration

This module formalizes the greedy Bellman operator, `j`-step policy iteration, stochastic rollout
equivalence, and Theorem `\ref{thm:update}` (along with its sign/exponent counterexample) in
Section 4.1 and Appendix Section F of `LQMVL20250202.tex`
(`arXiv:2412.05906v1`).

## Main declarations

* `Papers.arxiv_2412_05906.mvGreedyGainX`, `Papers.arxiv_2412_05906.mvGreedyGainL`,
  `Papers.arxiv_2412_05906.mvGreedyVar`, `Papers.arxiv_2412_05906.mvGreedyPolicy`,
  `Papers.arxiv_2412_05906.mvGreedyMatrix`, `Papers.arxiv_2412_05906.mvGreedyConst`,
  `Papers.arxiv_2412_05906.mvBellmanEval_greedy_eq`,
  `Papers.arxiv_2412_05906.mvBellmanEval_greedy_le`,
  `Papers.arxiv_2412_05906.mvBellmanEval_eq_greedy_iff`: greedy Bellman minimizer and its
  variational characterization.
* `Papers.arxiv_2412_05906.policyIterMatrix`, `Papers.arxiv_2412_05906.policyIterConst`,
  `Papers.arxiv_2412_05906.policyIterPolicy`, `Papers.arxiv_2412_05906.policyIterValue`,
  `Papers.arxiv_2412_05906.policyIterRollout`,
  `Papers.arxiv_2412_05906.policyIterValue_eq_mvStochasticValue`,
  `Papers.arxiv_2412_05906.thm_update_repaired`,
  `Papers.arxiv_2412_05906.thm_update_paper_counterexample`: `j`-step policy iteration,
  stochastic rollout equivalence, closed-form `j`-step update, and counterexample.

## Source correspondence

* Section 4.1 and Appendix Section F of
  `LQMVL20250202.tex` (`arXiv:2412.05906v1`).

## Formalization Notes

* In `\label{thm:update}`, the printed off-diagonal feedback gain writes exponent `T - t - 1`
  instead of `j - 1` and includes a leading minus sign inside `G_t^{-1} H_t'` (double-counting the
  sign of `M_{t+j, 21}`), and the main-text value display writes `M_{t+j}` in place of the
  `j`-step Riccati matrix `M_t^{t+j}` used in Appendix Section F. See
  `thm_update_paper_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-! ### 1. Greedy Bellman Update and Variational Optimality -/

/-- State feedback gain on `x_t` for the greedy entropy-regularized Bellman minimizer. -/
def mvGreedyGainX (p : MVALMParameters) : ℝ :=
  -((p.B ^ 2 + p.D ^ 2)⁻¹ * (p.A * p.B))

theorem mvGreedyGainX_def (p : MVALMParameters) :
    mvGreedyGainX p = -((p.B ^ 2 + p.D ^ 2)⁻¹ * (p.A * p.B)) := rfl

/-- Liability feedback gain on `l_t` for the greedy Bellman minimizer given `M`. -/
def mvGreedyGainL (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(((p.aBar * p.B + p.rho * p.cBar * p.D) / (p.B ^ 2 + p.D ^ 2)) * (M 1 0 / M 0 0))

theorem mvGreedyGainL_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvGreedyGainL p M =
      -(((p.aBar * p.B + p.rho * p.cBar * p.D) / (p.B ^ 2 + p.D ^ 2)) * (M 1 0 / M 0 0)) := rfl

/-- Exploratory Gaussian variance for the greedy Bellman minimizer given `M`. -/
def mvGreedyVar (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  p.lam / (2 * (p.B ^ 2 + p.D ^ 2) * M 0 0)

theorem mvGreedyVar_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvGreedyVar p M = p.lam / (2 * (p.B ^ 2 + p.D ^ 2) * M 0 0) := rfl

/-- Unique greedy Gaussian policy minimizing `mvBellmanEval p M c · x l`. -/
def mvGreedyPolicy (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (x l : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (mvGreedyGainX p * x + mvGreedyGainL p M * l)
    (mvGreedyVar p M).toNNReal

theorem mvGreedyPolicy_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (x l : ℝ) :
    mvGreedyPolicy p M x l =
      ProbabilityTheory.gaussianReal (mvGreedyGainX p * x + mvGreedyGainL p M * l)
        (mvGreedyVar p M).toNNReal := rfl

/-- Riccati matrix update induced by `mvGreedyPolicy p M`. -/
def mvGreedyMatrix (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  mvEvalMatrix p (mvGreedyGainX p) (mvGreedyGainL p M) M

theorem mvGreedyMatrix_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvGreedyMatrix p M = mvEvalMatrix p (mvGreedyGainX p) (mvGreedyGainL p M) M := rfl

/-- Constant offset update induced by `mvGreedyPolicy p M`. -/
def mvGreedyConst (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : ℝ :=
  c + (p.lam / 2) * Real.log ((p.B ^ 2 + p.D ^ 2) * M 0 0 / (π * p.lam))

theorem mvGreedyConst_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    mvGreedyConst p M c =
      c + (p.lam / 2) * Real.log ((p.B ^ 2 + p.D ^ 2) * M 0 0 / (π * p.lam)) := rfl

theorem mvGreedyMatrix_isSymm (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (mvGreedyMatrix p M).IsSymm :=
  mvEvalMatrix_isSymm p _ _ M

theorem mvGreedyMatrix_00 (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvGreedyMatrix p M 0 0 = (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) * M 0 0 := by
  have hbd := p.bd_ne_zero
  rw [mvGreedyMatrix_def, mvEvalMatrix_00, mvGreedyGainX_def]
  field_simp; ring

theorem mvGreedyMatrix_00_pos (p : MVALMParameters) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM00 : 0 < M 0 0) : 0 < mvGreedyMatrix p M 0 0 := by
  rw [mvGreedyMatrix_00]
  exact mul_pos (div_pos p.ad_sq_pos p.bd_pos) hM00

theorem mvGreedyMatrix_10 (p : MVALMParameters) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (hM00 : M 0 0 ≠ 0) :
    mvGreedyMatrix p M 1 0 =
      (p.A * p.D * (p.aBar * p.D - p.rho * p.B * p.cBar) / (p.B ^ 2 + p.D ^ 2)) * M 1 0 := by
  have hbd := p.bd_ne_zero
  rw [mvGreedyMatrix_def, mvEvalMatrix_10, mvEvalMatrix_01, mvGreedyGainX_def, mvGreedyGainL_def,
    (hM.apply 1 0).symm]
  field_simp; ring

/-- Exact closed-form value of `mvBellmanEval` at the greedy Gaussian policy `mvGreedyPolicy`. -/
theorem mvBellmanEval_greedy_eq (p : MVALMParameters) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM00 : 0 < M 0 0) (c x l : ℝ) :
    mvBellmanEval p M c (mvGreedyPolicy p M) x l =
      ((⟪stateVec x l, (mvGreedyMatrix p M).toEuclideanLin (stateVec x l)⟫ +
        mvGreedyConst p M c : ℝ) : EReal) := by
  have hv_pos : 0 < mvGreedyVar p M :=
    div_pos p.hlam (mul_pos (mul_pos (by norm_num) p.bd_pos) hM00)
  change mvBellmanEval p M c (fun x' l' ↦ ProbabilityTheory.gaussianReal
      (mvGreedyGainX p * x' + mvGreedyGainL p M * l') (mvGreedyVar p M).toNNReal) x l = _
  rw [mvBellmanEval_affineGaussian p M c _ _ (Real.toNNReal_pos.mpr hv_pos).ne' x l,
    ← mvGreedyMatrix_def, Real.coe_toNNReal _ hv_pos.le]
  congr 2
  set q : ℝ := (p.B ^ 2 + p.D ^ 2) * M 0 0 / (π * p.lam)
  have hq : 0 < q := div_pos (mul_pos p.bd_pos hM00) (mul_pos pi_pos p.hlam)
  have hbd := p.bd_ne_zero
  have hm := hM00.ne'
  have hlam := p.hlam.ne'
  have hpi := pi_pos.ne'
  have harg : 2 * π * Real.exp 1 * mvGreedyVar p M = Real.exp 1 * q⁻¹ := by
    rw [mvGreedyVar_def]; dsimp only [q]; field_simp
  have hprod : (p.B ^ 2 + p.D ^ 2) * M 0 0 * mvGreedyVar p M = p.lam / 2 := by
    rw [mvGreedyVar_def]; field_simp
  rw [harg, Real.log_mul (Real.exp_pos 1).ne' (inv_pos.mpr hq).ne', Real.log_exp, Real.log_inv,
    hprod, mvGreedyConst_def]
  dsimp only [q]; ring

/-- Global optimality of `mvGreedyPolicy p M` over all square-integrable feedback laws. -/
theorem mvBellmanEval_greedy_le (p : MVALMParameters) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (hM00 : 0 < M 0 0) (c : ℝ) (policy : ℝ → ℝ → Measure ℝ) (x l : ℝ)
    [IsProbabilityMeasure (policy x l)] (h2 : MemLp id 2 (policy x l)) :
    mvBellmanEval p M c (mvGreedyPolicy p M) x l ≤ mvBellmanEval p M c policy x l := by
  set g : ℝ := mvQuadQuadCoeff p M
  set h : ℝ := mvQuadLinCoeff p M x l
  have hg : 0 < g := by dsimp only [g]; rw [mvQuadQuadCoeff_def]; exact mul_pos p.bd_pos hM00
  have hge := InformationTheory.quadraticGibbsReal_ge h2 hg h p.hlam
  have hmean : -h / g = mvGreedyGainX p * x + mvGreedyGainL p M * l := by
    have hbd := p.bd_ne_zero
    have hm := hM00.ne'
    dsimp only [h, g]
    rw [mvQuadLinCoeff_def, mvQuadQuadCoeff_def, mvGreedyGainX_def, mvGreedyGainL_def,
      (hM.apply 1 0).symm]
    field_simp; ring
  have hvar : p.lam / (2 * g) = mvGreedyVar p M := by
    dsimp only [g]; rw [mvQuadQuadCoeff_def, mvGreedyVar_def]; ring
  have h2g : MemLp id 2 (ProbabilityTheory.gaussianReal
      (mvGreedyGainX p * x + mvGreedyGainL p M * l) (mvGreedyVar p M).toNNReal) :=
    memLp_id_gaussianReal 2
  have heq : mvBellmanEval p M c (mvGreedyPolicy p M) x l =
      (((-h ^ 2 / g + (p.lam / 2) * Real.log (g / (π * p.lam))) : ℝ) : EReal) +
        ((mvQuadStateTerm p M x l + c : ℝ) : EReal) := by
    change mvBellmanEval p M c (fun x' l' ↦ ProbabilityTheory.gaussianReal
        (mvGreedyGainX p * x' + mvGreedyGainL p M * l') (mvGreedyVar p M).toNNReal) x l = _
    rw [mvBellmanEval_split p M c x l h2g]
    congr 1
    exact (InformationTheory.quadraticGibbsReal_eq_iff h2g hg h p.hlam).mpr
      (by rw [hmean, hvar])
  rw [heq, mvBellmanEval_split p M c x l h2]
  exact add_le_add hge le_rfl

/-- Unique Gaussian attainment of the greedy Bellman minimum: equality holds at `(x, l)` if and
only if `policy x l = mvGreedyPolicy p M x l`. -/
theorem mvBellmanEval_eq_greedy_iff (p : MVALMParameters) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (hM00 : 0 < M 0 0) (c : ℝ) (policy : ℝ → ℝ → Measure ℝ) (x l : ℝ)
    [IsProbabilityMeasure (policy x l)] (h2 : MemLp id 2 (policy x l)) :
    mvBellmanEval p M c policy x l = mvBellmanEval p M c (mvGreedyPolicy p M) x l ↔
      policy x l = mvGreedyPolicy p M x l := by
  set g : ℝ := mvQuadQuadCoeff p M
  set h : ℝ := mvQuadLinCoeff p M x l
  have hg : 0 < g := by dsimp only [g]; rw [mvQuadQuadCoeff_def]; exact mul_pos p.bd_pos hM00
  have hmean : -h / g = mvGreedyGainX p * x + mvGreedyGainL p M * l := by
    have hbd := p.bd_ne_zero
    have hm := hM00.ne'
    dsimp only [h, g]
    rw [mvQuadLinCoeff_def, mvQuadQuadCoeff_def, mvGreedyGainX_def, mvGreedyGainL_def,
      (hM.apply 1 0).symm]
    field_simp; ring
  have hvar : p.lam / (2 * g) = mvGreedyVar p M := by
    dsimp only [g]; rw [mvQuadQuadCoeff_def, mvGreedyVar_def]; ring
  have h2g : MemLp id 2 (ProbabilityTheory.gaussianReal
      (mvGreedyGainX p * x + mvGreedyGainL p M * l) (mvGreedyVar p M).toNNReal) :=
    memLp_id_gaussianReal 2
  have heq : mvBellmanEval p M c (mvGreedyPolicy p M) x l =
      (((-h ^ 2 / g + (p.lam / 2) * Real.log (g / (π * p.lam))) : ℝ) : EReal) +
        ((mvQuadStateTerm p M x l + c : ℝ) : EReal) := by
    change mvBellmanEval p M c (fun x' l' ↦ ProbabilityTheory.gaussianReal
        (mvGreedyGainX p * x' + mvGreedyGainL p M * l') (mvGreedyVar p M).toNNReal) x l = _
    rw [mvBellmanEval_split p M c x l h2g]
    congr 1
    exact (InformationTheory.quadraticGibbsReal_eq_iff h2g hg h p.hlam).mpr (by rw [hmean, hvar])
  have hcancel : ∀ (a : EReal) (s r : ℝ),
      a + (r : EReal) = (s : EReal) + (r : EReal) ↔ a = (s : EReal) := by
    intro a s r
    induction a using EReal.rec with
    | bot => simp [← EReal.coe_add]
    | top => simp [← EReal.coe_add]
    | coe y =>
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
        exact ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
  rw [mvBellmanEval_split p M c x l h2, heq, hcancel,
    InformationTheory.quadraticGibbsReal_eq_iff h2 hg h p.hlam, hmean, hvar, mvGreedyPolicy_def]

/-! ### 2. Multi-Step Policy Iteration, Stochastic Rollout Bridge, and Theorem `\ref{thm:update}` -/

/-- Quadratic value matrix `M_t^{t+j}` after `j` steps of policy iteration. -/
def policyIterMatrix (p : MVALMParameters) (K1 K2 L N : ℝ) :
    ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, t => repairedKLNMatrix p K1 K2 t
  | j + 1, t =>
    if p.T ≤ t then mat2 1 (-1) (-1) 1
    else mvGreedyMatrix p (policyIterMatrix p K1 K2 L N j (t + 1))

/-- Scalar constant offset after `j` steps of policy iteration. -/
def policyIterConst (p : MVALMParameters) (K1 K2 L N : ℝ) : ℕ → ℕ → ℝ
  | 0, t => repairedKLNConst p K1 L N t
  | j + 1, t =>
    if p.T ≤ t then 0
    else mvGreedyConst p (policyIterMatrix p K1 K2 L N j (t + 1))
      (policyIterConst p K1 K2 L N j (t + 1))

/-- Feedback policy `\pi_t^j(u; x, l)` produced by `j` greedy Bellman updates from `\bar\pi`. -/
def policyIterPolicy (p : MVALMParameters) (K1 K2 L N : ℝ) :
    ℕ → ℕ → ℝ → ℝ → Measure ℝ
  | 0, t, x, l => initialKLNPolicy p K1 K2 L N t x l
  | j + 1, t, x, l => mvGreedyPolicy p (policyIterMatrix p K1 K2 L N j (t + 1)) x l

/-- Iterated Bellman value function `J^{\pi^j}(t, x, l)` along policy iteration. -/
def policyIterValue (p : MVALMParameters) (K1 K2 L N : ℝ) : ℕ → ℕ → ℝ → ℝ → EReal
  | 0, t, x, l =>
    if p.T ≤ t then
      ((⟪stateVec x l, (mat2 1 (-1) (-1) 1).toEuclideanLin (stateVec x l)⟫ : ℝ) : EReal)
    else
      mvBellmanEval p (policyIterMatrix p K1 K2 L N 0 (t + 1))
        (policyIterConst p K1 K2 L N 0 (t + 1)) (initialKLNPolicy p K1 K2 L N t) x l
  | j + 1, t, x, l =>
    if p.T ≤ t then
      ((⟪stateVec x l, (mat2 1 (-1) (-1) 1).toEuclideanLin (stateVec x l)⟫ : ℝ) : EReal)
    else
      mvBellmanEval p (policyIterMatrix p K1 K2 L N j (t + 1))
        (policyIterConst p K1 K2 L N j (t + 1)) (policyIterPolicy p K1 K2 L N (j + 1) t) x l

@[simp] theorem policyIterMatrix_zero (p : MVALMParameters) (K1 K2 L N : ℝ) (t : ℕ) :
    policyIterMatrix p K1 K2 L N 0 t = repairedKLNMatrix p K1 K2 t := rfl

theorem policyIterMatrix_succ (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) :
    policyIterMatrix p K1 K2 L N (j + 1) t =
      if p.T ≤ t then mat2 1 (-1) (-1) 1
      else mvGreedyMatrix p (policyIterMatrix p K1 K2 L N j (t + 1)) := rfl

@[simp] theorem policyIterConst_zero (p : MVALMParameters) (K1 K2 L N : ℝ) (t : ℕ) :
    policyIterConst p K1 K2 L N 0 t = repairedKLNConst p K1 L N t := rfl

theorem policyIterConst_succ (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) :
    policyIterConst p K1 K2 L N (j + 1) t =
      if p.T ≤ t then 0
      else mvGreedyConst p (policyIterMatrix p K1 K2 L N j (t + 1))
        (policyIterConst p K1 K2 L N j (t + 1)) := rfl

@[simp] theorem policyIterPolicy_zero (p : MVALMParameters) (K1 K2 L N : ℝ) (t : ℕ) (x l : ℝ) :
    policyIterPolicy p K1 K2 L N 0 t x l = initialKLNPolicy p K1 K2 L N t x l := rfl

theorem policyIterPolicy_succ (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) (x l : ℝ) :
    policyIterPolicy p K1 K2 L N (j + 1) t x l =
      mvGreedyPolicy p (policyIterMatrix p K1 K2 L N j (t + 1)) x l := rfl

theorem policyIterValue_succ (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) (x l : ℝ) :
    policyIterValue p K1 K2 L N (j + 1) t x l =
      if p.T ≤ t then
        ((⟪stateVec x l, (mat2 1 (-1) (-1) 1).toEuclideanLin (stateVec x l)⟫ : ℝ) : EReal)
      else
        mvBellmanEval p (policyIterMatrix p K1 K2 L N j (t + 1))
          (policyIterConst p K1 K2 L N j (t + 1))
          (policyIterPolicy p K1 K2 L N (j + 1) t) x l := rfl

theorem policyIterMatrix_isSymm (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) :
    (policyIterMatrix p K1 K2 L N j t).IsSymm := by
  cases j with
  | zero => exact repairedKLNMatrix_isSymm p K1 K2 t
  | succ j =>
      dsimp only [policyIterMatrix]
      split_ifs
      · exact mat2_isSymm 1 (-1) 1
      · exact mvGreedyMatrix_isSymm p _

theorem policyIterMatrix_00_pos (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) :
    0 < policyIterMatrix p K1 K2 L N j t 0 0 := by
  induction j generalizing t with
  | zero => exact repairedKLNMatrix_00_pos p K1 K2 t
  | succ j ih =>
      dsimp only [policyIterMatrix]
      split_ifs
      · simp
      · exact mvGreedyMatrix_00_pos p (ih (t + 1))

/-- Quadratic closed form of `policyIterValue` at every iteration `j` and period `t`. -/
theorem policyIterValue_eq_quad (p : MVALMParameters) (K1 K2 L N : ℝ)
    (hL : 0 < L) (hN : 0 < N) (j t : ℕ) (x l : ℝ) :
    policyIterValue p K1 K2 L N j t x l =
      ((⟪stateVec x l, (policyIterMatrix p K1 K2 L N j t).toEuclideanLin (stateVec x l)⟫ +
        policyIterConst p K1 K2 L N j t : ℝ) : EReal) := by
  cases j with
  | zero =>
      dsimp only [policyIterValue, policyIterMatrix, policyIterConst]
      split_ifs with ht
      · rw [repairedKLNMatrix_of_le p K1 K2 ht, repairedKLNConst_of_le p K1 L N ht, add_zero]
      · have hlt : t < p.T := lt_of_not_ge ht
        set v : ℝ≥0 := (p.lam * L * N ^ (p.T - t - 1)).toNNReal
        have hv_pos : 0 < p.lam * L * N ^ (p.T - t - 1) :=
          mul_pos (mul_pos p.hlam hL) (pow_pos hN _)
        change mvBellmanEval p (repairedKLNMatrix p K1 K2 (t + 1))
            (repairedKLNConst p K1 L N (t + 1))
            (fun x' l' ↦ ProbabilityTheory.gaussianReal (K1 * x' + K2 * l') v) x l = _
        rw [mvBellmanEval_affineGaussian p (repairedKLNMatrix p K1 K2 (t + 1))
            (repairedKLNConst p K1 L N (t + 1)) K1 K2 (Real.toNNReal_pos.mpr hv_pos).ne' x l,
          ← repairedKLNMatrix_step p K1 K2 hlt, repairedKLNMatrix_00 p K1 K2 (t + 1),
          Real.coe_toNNReal _ hv_pos.le]
        have hsub : p.T - (t + 1) = p.T - t - 1 := by omega
        rw [hsub, ← repairedKLNConst_step p K1 L N hlt hL hN]
  | succ j =>
      dsimp only [policyIterValue, policyIterMatrix, policyIterConst, policyIterPolicy]
      split_ifs with ht
      · rw [add_zero]
      · exact mvBellmanEval_greedy_eq p
          (policyIterMatrix_00_pos p K1 K2 L N j (t + 1))
          (policyIterConst p K1 K2 L N j (t + 1)) x l

/-- Multi-period rollout schedule starting at period `t₀` that applies the `j` greedy updates
`policyIterPolicy` on `[t₀, t₀ + j)` followed by the initial schedule `initialKLNPolicy` on
`[t₀ + j, T)`. -/
def policyIterRollout (p : MVALMParameters) (K1 K2 L N : ℝ) :
    ℕ → ℕ → ℕ → ℝ → ℝ → Measure ℝ
  | 0, _, s, x, l => initialKLNPolicy p K1 K2 L N s x l
  | j + 1, t₀, s, x, l =>
    if s ≤ t₀ then policyIterPolicy p K1 K2 L N (j + 1) s x l
    else policyIterRollout p K1 K2 L N j (t₀ + 1) s x l

private lemma mvStochasticValue_congr_ge (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    {pol₁ pol₂ : ℕ → ℝ → ℝ → Measure ℝ} {t₀ : ℕ}
    (hpol : ∀ s ≥ t₀, pol₁ s = pol₂ s) :
    ∀ {t : ℕ}, t₀ ≤ t → ∀ x l : ℝ,
      mvStochasticValue p noise pol₁ t x l = mvStochasticValue p noise pol₂ t x l := by
  intro t ht x l
  induction hk : p.T - t generalizing t x l with
  | zero =>
      have hle : p.T ≤ t := Nat.sub_eq_zero_iff_le.mp hk
      rw [mvStochasticValue_of_le p noise pol₁ hle, mvStochasticValue_of_le p noise pol₂ hle]
  | succ k ih =>
      have hlt : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      rw [mvStochasticValue_of_lt p noise pol₁ hlt, mvStochasticValue_of_lt p noise pol₂ hlt,
        hpol t ht]
      have hstep : ∀ u ω, mvStochasticValue p noise pol₁ (t + 1) u ω =
          mvStochasticValue p noise pol₂ (t + 1) u ω :=
        fun u ω ↦ ih (by omega) u ω (by omega)
      simp_rw [hstep]

/-- **Stochastic rollout representation of `policyIterValue`**: at every iteration `j` and period
`t`, `policyIterValue p K1 K2 L N j t x l` is the genuine multi-period stochastic value
`mvStochasticValue` of the rollout schedule `policyIterRollout p K1 K2 L N j t`. -/
theorem policyIterValue_eq_mvStochasticValue (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N) (j t : ℕ) (x l : ℝ) :
    policyIterValue p K1 K2 L N j t x l =
      mvStochasticValue p noise (policyIterRollout p K1 K2 L N j t) t x l := by
  induction j generalizing t x l with
  | zero =>
      change policyIterValue p K1 K2 L N 0 t x l =
        mvStochasticValue p noise (initialKLNPolicy p K1 K2 L N) t x l
      rw [policyIterValue_eq_quad p K1 K2 L N hL hN 0 t x l,
        lem_KLN_repaired p noise K1 K2 L N hL hN t x l]
      rfl
  | succ j ih =>
      by_cases ht : p.T ≤ t
      · dsimp only [policyIterValue]
        simp only [ht, ↓reduceIte]
        exact (mvStochasticValue_of_le p noise _ ht x l).symm
      · have hlt : t < p.T := lt_of_not_ge ht
        have hcongr : ∀ x' l' : ℝ,
            mvStochasticValue p noise (policyIterRollout p K1 K2 L N (j + 1) t) (t + 1) x' l' =
              ((⟪stateVec x' l',
                  (policyIterMatrix p K1 K2 L N j (t + 1)).toEuclideanLin (stateVec x' l')⟫ +
                policyIterConst p K1 K2 L N j (t + 1) : ℝ) : EReal) := fun x' l' ↦ by
          have hc := mvStochasticValue_congr_ge p noise (t₀ := t + 1)
            (pol₁ := policyIterRollout p K1 K2 L N (j + 1) t)
            (pol₂ := policyIterRollout p K1 K2 L N j (t + 1))
            (fun s hs ↦ by
              have hns : ¬ s ≤ t := by omega
              funext a b; dsimp only [policyIterRollout]; simp only [hns, ↓reduceIte])
            le_rfl x' l'
          rw [hc, ← ih (t + 1) x' l', policyIterValue_eq_quad p K1 K2 L N hL hN j (t + 1) x' l']
        have hpol_t : policyIterRollout p K1 K2 L N (j + 1) t t =
            policyIterPolicy p K1 K2 L N (j + 1) t := by
          funext a b; dsimp only [policyIterRollout]; simp only [le_rfl, ↓reduceIte]
        have hprob : IsProbabilityMeasure
            (policyIterRollout p K1 K2 L N (j + 1) t t x l) := by
          rw [hpol_t]; dsimp only [policyIterPolicy]; rw [mvGreedyPolicy_def]; infer_instance
        have h2 : MemLp id 2 (policyIterRollout p K1 K2 L N (j + 1) t t x l) := by
          rw [hpol_t]; dsimp only [policyIterPolicy]; rw [mvGreedyPolicy_def]
          exact memLp_id_gaussianReal 2
        rw [mvStochasticValue_step_of_quad p noise (policyIterRollout p K1 K2 L N (j + 1) t) hlt
            (policyIterMatrix_isSymm p K1 K2 L N j (t + 1))
            (policyIterConst p K1 K2 L N j (t + 1)) hcongr x l h2,
          hpol_t]
        dsimp only [policyIterValue]
        simp only [ht, ↓reduceIte]

private lemma policyIterMatrix_00_closed (p : MVALMParameters) (K1 K2 L N : ℝ) :
    ∀ {j t : ℕ}, t + j ≤ p.T →
      policyIterMatrix p K1 K2 L N j t 0 0 =
        (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) ^ j * (mBar p K1) ^ (p.T - (t + j))
  | 0, t, _ => by simp [policyIterMatrix, repairedKLNMatrix_00]
  | j + 1, t, htj => by
      have ht : t < p.T := by omega
      have hne : ¬ p.T ≤ t := not_le_of_gt ht
      have htj1 : (t + 1) + j ≤ p.T := by omega
      dsimp only [policyIterMatrix]
      simp only [hne, ↓reduceIte]
      rw [mvGreedyMatrix_00,
        policyIterMatrix_00_closed p K1 K2 L N htj1, show t + 1 + j = t + (j + 1) by omega,
        pow_succ']
      ring

private lemma policyIterMatrix_10_closed (p : MVALMParameters) (K1 K2 L N : ℝ) :
    ∀ {j t : ℕ}, t + j ≤ p.T →
      policyIterMatrix p K1 K2 L N j t 1 0 =
        (p.A * p.D * (p.aBar * p.D - p.rho * p.B * p.cBar) / (p.B ^ 2 + p.D ^ 2)) ^ j *
          repairedKLNMatrix p K1 K2 (t + j) 1 0
  | 0, t, _ => by simp [policyIterMatrix]
  | j + 1, t, htj => by
      have ht : t < p.T := by omega
      have hne : ¬ p.T ≤ t := not_le_of_gt ht
      have htj1 : (t + 1) + j ≤ p.T := by omega
      dsimp only [policyIterMatrix]
      simp only [hne, ↓reduceIte]
      rw [mvGreedyMatrix_10 p (policyIterMatrix_isSymm p K1 K2 L N j (t + 1))
          (policyIterMatrix_00_pos p K1 K2 L N j (t + 1)).ne',
        policyIterMatrix_10_closed p K1 K2 L N htj1, show t + 1 + j = t + (j + 1) by omega,
        pow_succ']
      ring

private lemma policyIterConst_closed (p : MVALMParameters) (K1 K2 L N : ℝ)
    (hL : 0 < L) (hN : 0 < N) :
    ∀ {j t : ℕ}, t + j ≤ p.T →
      policyIterConst p K1 K2 L N j t =
        (p.lam / 2) * (j : ℝ) * Real.log ((p.B ^ 2 + p.D ^ 2) / (π * p.lam)) +
          (p.lam / 4) * (((j - 1) * j : ℕ) : ℝ) *
            Real.log (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) +
          (p.lam / 2) * (j : ℝ) * Real.log (mBar p K1) * ((p.T - t - j : ℕ) : ℝ) +
          repairedKLNConst p K1 L N (t + j)
  | 0, t, _ => by simp [policyIterConst]
  | j + 1, t, htj => by
      have ht : t < p.T := by omega
      have hne : ¬ p.T ≤ t := not_le_of_gt ht
      have htj1 : (t + 1) + j ≤ p.T := by omega
      dsimp only [policyIterConst]
      simp only [hne, ↓reduceIte]
      rw [mvGreedyConst_def,
        policyIterConst_closed p K1 K2 L N hL hN htj1,
        policyIterMatrix_00_closed p K1 K2 L N htj1]
      set a : ℝ := (p.B ^ 2 + p.D ^ 2) / (π * p.lam)
      set b : ℝ := p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)
      set m : ℝ := mBar p K1
      set r : ℕ := p.T - t - (j + 1)
      have hr1 : p.T - (t + 1 + j) = r := by omega
      have hr2 : p.T - (t + 1) - j = r := by omega
      have ha : 0 < a := div_pos p.bd_pos (mul_pos pi_pos p.hlam)
      have hb : 0 < b := div_pos p.ad_sq_pos p.bd_pos
      have hm : 0 < m := p.mBar_pos K1
      have harg : (p.B ^ 2 + p.D ^ 2) * (b ^ j * m ^ (p.T - (t + 1 + j))) / (π * p.lam) =
          a * (b ^ j * m ^ r) := by
        rw [hr1]; dsimp only [a]; ring
      have hlog : Real.log ((p.B ^ 2 + p.D ^ 2) * (b ^ j * m ^ (p.T - (t + 1 + j))) / (π * p.lam)) =
          Real.log a + (j : ℝ) * Real.log b + (r : ℝ) * Real.log m := by
        rw [harg, Real.log_mul ha.ne' (mul_pos (pow_pos hb j) (pow_pos hm r)).ne',
          Real.log_mul (pow_pos hb j).ne' (pow_pos hm r).ne', Real.log_pow, Real.log_pow]
        ring
      have hj_real : (((j - 1) * j : ℕ) : ℝ) + 2 * (j : ℝ) = ((j * (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by
          cases j with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring :
          (j - 1) * j + 2 * j = j * (j + 1))
      rw [hlog, hr2, Nat.add_sub_cancel, show t + 1 + j = t + (j + 1) by omega,
        Nat.cast_add, Nat.cast_one]
      linear_combination (p.lam / 4 * Real.log b) * hj_real

/-- Closed-form `j`-step policy update: for all `t < p.T` and `1 ≤ j` with `j ≤ p.T - t`,
`policyIterPolicy` has the exact closed-form Gaussian mean and variance, and `policyIterValue`
equals the quadratic form in `policyIterMatrix` plus the exact `j`-step entropy sum and
`repairedKLNConst p K1 L N (t + j)`. -/
theorem thm_update_repaired (p : MVALMParameters) (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N)
    {j t : ℕ} (ht : t < p.T) (hj1 : 1 ≤ j) (hjt : j ≤ p.T - t) (x l : ℝ) :
    policyIterPolicy p K1 K2 L N j t x l =
      ProbabilityTheory.gaussianReal
        (-((p.B ^ 2 + p.D ^ 2)⁻¹ * (p.A * p.B) * x +
          ((p.aBar * p.D - p.rho * p.B * p.cBar) / (p.A * p.D)) ^ (j - 1) *
            ((p.aBar * p.B + p.rho * p.cBar * p.D) / (p.B ^ 2 + p.D ^ 2)) *
            (repairedKLNMatrix p K1 K2 (t + j) 1 0 /
              (mBar p K1) ^ (p.T - (t + j))) * l))
        (p.lam / (2 * (p.B ^ 2 + p.D ^ 2) * (mBar p K1) ^ (p.T - (t + j))) *
          ((p.B ^ 2 + p.D ^ 2) / (p.A ^ 2 * p.D ^ 2)) ^ (j - 1)).toNNReal ∧
    policyIterValue p K1 K2 L N j t x l =
      ((⟪stateVec x l, (policyIterMatrix p K1 K2 L N j t).toEuclideanLin (stateVec x l)⟫ +
        ((p.lam / 2) * (j : ℝ) * Real.log ((p.B ^ 2 + p.D ^ 2) / (π * p.lam)) +
          (p.lam / 4) * (((j - 1) * j : ℕ) : ℝ) *
            Real.log (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) +
          (p.lam / 2) * (j : ℝ) * Real.log (mBar p K1) * ((p.T - t - j : ℕ) : ℝ) +
          repairedKLNConst p K1 L N (t + j)) : ℝ) : EReal) := by
  have htj : t + j ≤ p.T := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have htk : (t + 1) + k ≤ p.T := by omega
    dsimp only [policyIterPolicy]
    rw [mvGreedyPolicy_def, mvGreedyGainX_def, mvGreedyGainL_def, mvGreedyVar_def,
      policyIterMatrix_00_closed p K1 K2 L N htk, policyIterMatrix_10_closed p K1 K2 L N htk,
      Nat.add_sub_cancel, show t + 1 + k = t + (k + 1) by omega]
    have had := p.ad_ne_zero
    have hbd := p.bd_ne_zero
    have hpow1 : (p.A * p.D * (p.aBar * p.D - p.rho * p.B * p.cBar) / (p.B ^ 2 + p.D ^ 2)) ^ k /
        (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) ^ k =
        ((p.aBar * p.D - p.rho * p.B * p.cBar) / (p.A * p.D)) ^ k := by
      rw [← div_pow]; congr 1; field_simp
    have hpow2 :
        ((p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) ^ k)⁻¹ =
        ((p.B ^ 2 + p.D ^ 2) / (p.A ^ 2 * p.D ^ 2)) ^ k := by
      rw [← inv_pow, inv_div]
    congr 2
    · rw [mul_div_mul_comm, hpow1]; ring
    · set cA : ℝ := (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) ^ k
      set cM : ℝ := (mBar p K1) ^ (p.T - (t + (k + 1)))
      rw [show p.lam / (2 * (p.B ^ 2 + p.D ^ 2) * (cA * cM)) =
          p.lam / (2 * (p.B ^ 2 + p.D ^ 2) * cM) * cA⁻¹ by
            simp only [div_eq_mul_inv, mul_inv]; ring, hpow2]
  · rw [policyIterValue_eq_quad p K1 K2 L N hL hN j t x l,
      policyIterConst_closed p K1 K2 L N hL hN htj]

/-- Printed off-diagonal feedback gain on `l_t` with exponent `T - t - 1` instead of `j - 1` and
an extra leading minus sign inside `G_t^{-1} H_t'`. -/
def paperUpdateGainL (p : MVALMParameters) (K1 K2 : ℝ) (j t : ℕ) : ℝ :=
  -((p.aBar * p.D - p.rho * p.B * p.cBar) / (p.A * p.D)) ^ (p.T - t - 1) *
    ((p.aBar * p.B + p.rho * p.cBar * p.D) / (p.B ^ 2 + p.D ^ 2)) *
    (repairedKLNMatrix p K1 K2 (t + j) 1 0 / (mBar p K1) ^ (p.T - (t + j)))

/-- Printed `j`-step feedback policy `\pi_t^j` using `paperUpdateGainL`. -/
def paperUpdatePolicy (p : MVALMParameters) (K1 K2 : ℝ) (j t : ℕ) (x l : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal
    (-((p.B ^ 2 + p.D ^ 2)⁻¹ * (p.A * p.B) * x + paperUpdateGainL p K1 K2 j t * l))
    (p.lam / (2 * (p.B ^ 2 + p.D ^ 2) * (mBar p K1) ^ (p.T - (t + j))) *
      ((p.B ^ 2 + p.D ^ 2) / (p.A ^ 2 * p.D ^ 2)) ^ (j - 1)).toNNReal

/-- Printed main-text value display using `M_{t+j}` (`repairedKLNMatrix p K1 K2 (t + j)`) in place
of `M_t^{t+j}`. -/
def paperUpdateValue (p : MVALMParameters) (K1 K2 L N : ℝ) (j t : ℕ) (x l : ℝ) : EReal :=
  ((⟪stateVec x l, (repairedKLNMatrix p K1 K2 (t + j)).toEuclideanLin (stateVec x l)⟫ +
    ((p.lam / 2) * (j : ℝ) * Real.log ((p.B ^ 2 + p.D ^ 2) / (π * p.lam)) +
      (p.lam / 4) * (((j - 1) * j : ℕ) : ℝ) *
        Real.log (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) +
      (p.lam / 2) * (j : ℝ) * Real.log (mBar p K1) * ((p.T - t - j : ℕ) : ℝ) +
      repairedKLNConst p K1 L N (t + j)) : ℝ) : EReal)

/-- Counterexample refuting `paperUpdatePolicy` and `paperUpdateValue`: at `j = 1, T = 3, t = 0`
with `A = B = D = \lambda = L = 1`, `N = 2` (`N * \bar m = 2 ≠ 1`), `\bar A = 2`,
`\bar C = \rho = K_1 = K_2 = 0`:
(i) the greedy policy mean at `(x, l) = (0, 1)` is `4` whereas `paperUpdatePolicy` gives `-16`;
(ii) at `(x, l) = (1, 0)`, `paperUpdateValue` (using `M_{t+j}`) differs from `policyIterValue`
(using `M_t^{t+j}`) because `M_{1,00} = 1 ≠ 1/2 = M_0^{1}{}_{00}`. -/
theorem thm_update_paper_counterexample :
    ∃ (p : MVALMParameters) (K1 K2 L N : ℝ),
      p.T = 3 ∧ 0 < L ∧ 0 < N ∧ N * mBar p K1 ≠ 1 ∧
      (∫ u, u ∂policyIterPolicy p K1 K2 L N 1 0 0 1) = 4 ∧
      (∫ u, u ∂paperUpdatePolicy p K1 K2 1 0 0 1) = -16 ∧
      policyIterPolicy p K1 K2 L N 1 0 0 1 ≠ paperUpdatePolicy p K1 K2 1 0 0 1 ∧
      policyIterValue p K1 K2 L N 1 0 1 0 ≠ paperUpdateValue p K1 K2 L N 1 0 1 0 := by
  let p : MVALMParameters :=
    { T := 3, A := 1, B := 1, D := 1, aBar := 2, cBar := 0, rho := 0, lam := 1,
      hD := by norm_num, hA := by norm_num, hlam := by norm_num }
  have hNm : (2 : ℝ) * mBar p 0 ≠ 1 := by rw [mBar_def]; norm_num [p]
  have hR2 : repairedKLNMatrix p 0 0 2 = mat2 1 (-2) (-2) 4 := by
    rw [repairedKLNMatrix_step p 0 0 (by simp [p]), repairedKLNMatrix_of_le p 0 0 (by simp [p])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p]; norm_num
  have hR1 : repairedKLNMatrix p 0 0 1 = mat2 1 (-4) (-4) 16 := by
    rw [repairedKLNMatrix_step p 0 0 (by simp [p]), hR2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p] <;> norm_num
  have htrue : (∫ u, u ∂policyIterPolicy p 0 0 1 2 1 0 0 1) = 4 := by
    rw [(thm_update_repaired p 0 0 1 2 (by norm_num) (by norm_num) (by simp [p]) le_rfl
        (by simp [p]) 0 1).1, integral_id_gaussianReal]
    rw [mBar_def, hR1]
    simp [p]; norm_num
  have hraw : (∫ u, u ∂paperUpdatePolicy p 0 0 1 0 0 1) = -16 := by
    dsimp only [paperUpdatePolicy, paperUpdateGainL]
    rw [integral_id_gaussianReal, mBar_def, hR1]
    simp [p]; norm_num
  refine ⟨p, 0, 0, 1, 2, rfl, by norm_num, by norm_num, hNm, htrue, hraw, ?_, ?_⟩
  · intro heq
    have hint := congrArg (fun μ : Measure ℝ ↦ ∫ u, u ∂μ) heq
    linarith
  · rw [(thm_update_repaired p 0 0 1 2 (by norm_num) (by norm_num) (by simp [p]) le_rfl
        (by simp [p]) 1 0).2, paperUpdateValue, ne_eq, EReal.coe_eq_coe_iff,
      inner_matrix_stateVec, inner_matrix_stateVec,
      policyIterMatrix_00_closed p 0 0 1 2 (by simp [p]), hR1, mBar_def]
    simp [p]

end Papers.arxiv_2412_05906
