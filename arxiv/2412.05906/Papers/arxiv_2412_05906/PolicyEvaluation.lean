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

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Policy Evaluation for Exploratory Gaussian Schedules

This module formalizes Section 4.1 (first half) and Appendix Section E of
`LQMVL20250202.tex` (`arXiv:2412.05906v1`):

1. **One-step MV-ALM Bellman evaluation operator**: `mvBellmanEval`, quadratic splitting
   `mvBellmanEval_split`, and exact affine-Gaussian evaluation `mvBellmanEval_affineGaussian`.
2. **Repaired Lemma `\ref{lem:KLN}`**: exact backward stochastic evaluation `mvStochasticValue` of
   the initial Gaussian policy schedule `initialKLNPolicy p K1 K2 L N t x l` across all periods
   `t : ℕ` (including the resonant case `N * \bar m = 1`) via the symmetric matrix recursion
   `repairedKLNMatrix` and geometric-sum offset `repairedKLNConst`, together with the rational
   formula `repairedKLNConst_eq_div` when `N * \bar m ≠ 1`.
3. **Counterexample refuting raw Lemma `\ref{lem:KLN}`**: `lem_KLN_paper_counterexample`,
   demonstrating on non-resonant parameters (`N * \bar m = 2 ≠ 1`) that the asymmetric matrix
   update `2 H_t K` (instead of `H_t K + Kᵀ H_tᵀ`) in `paperKLNMatrix` produces `M_{0,22} = 1`
   instead of the true value `3` (`-2 ≠ 0`).

## Main declarations

* `Papers.arxiv_2412_05906.mvBellmanEval`, `Papers.arxiv_2412_05906.mvBellmanEval_split`,
  `Papers.arxiv_2412_05906.mvBellmanEval_affineGaussian`: one-step MV-ALM Bellman evaluation
  and affine-Gaussian closed form.
* `Papers.arxiv_2412_05906.initialKLNPolicy`, `Papers.arxiv_2412_05906.paperKLNMatrix`,
  `Papers.arxiv_2412_05906.paperKLNConst`, `Papers.arxiv_2412_05906.repairedKLNMatrix`,
  `Papers.arxiv_2412_05906.repairedKLNConst`, `Papers.arxiv_2412_05906.mvStochasticValue`:
  initial Gaussian policy schedule, paper and repaired value recursions, and stochastic value
  function.
* `Papers.arxiv_2412_05906.lem_KLN_repaired`,
  `Papers.arxiv_2412_05906.lem_KLN_repaired_of_ne_one`,
  `Papers.arxiv_2412_05906.repairedKLNConst_of_eq_one`,
  `Papers.arxiv_2412_05906.lem_KLN_paper_counterexample`: repaired Lemma `\ref{lem:KLN}`,
  non-resonant and resonant specializations, and raw-formula counterexample.

## Source correspondence

* Section 4.1 and Appendix Section E of
  `LQMVL20250202.tex` (`arXiv:2412.05906v1`).

## Formalization Notes

* In `\label{lem:KLN}` and Appendix Section E, the matrix recursion `M_t` updates `(1, 2)` and
  `(2, 1)` asymmetrically via `2 H_t K` instead of `H_t K + Kᵀ H_tᵀ`, causing `M_{t, 22}` to
  deviate from the true stochastic value for `T ≥ 2`. See `lem_KLN_paper_counterexample`.
  (The tacit geometric-series guard `N \bar m ≠ 1` in `f(t)` is generalized to all `N > 0` via
  `repairedKLNConst` and specialized in `lem_KLN_repaired_of_ne_one`.)
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-! ### 1. One-Step MV-ALM Bellman Evaluation and Affine-Gaussian Formula -/

/-- One-step entropy-regularized Bellman evaluation operator on a quadratic value function
`V(x, l) = ⟪stateVec x l, M (stateVec x l)⟫ + c` and feedback law `policy : ℝ → ℝ → Measure ℝ`. -/
def mvBellmanEval (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (policy : ℝ → ℝ → Measure ℝ) (x l : ℝ) : EReal :=
  ((∫ u, mvQuadExpectation p M x l u ∂policy x l : ℝ) : EReal) +
    (p.lam : EReal) * (-InformationTheory.diffEntropy (policy x l)) + (c : EReal)

theorem mvBellmanEval_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (policy : ℝ → ℝ → Measure ℝ) (x l : ℝ) :
    mvBellmanEval p M c policy x l =
      ((∫ u, mvQuadExpectation p M x l u ∂policy x l : ℝ) : EReal) +
        (p.lam : EReal) * (-InformationTheory.diffEntropy (policy x l)) + (c : EReal) := rfl

/-- Quadratic control coefficient `(B^2 + D^2) M_{0,0}` in `mvQuadExpectation`. -/
def mvQuadQuadCoeff (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (p.B ^ 2 + p.D ^ 2) * M 0 0

theorem mvQuadQuadCoeff_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mvQuadQuadCoeff p M = (p.B ^ 2 + p.D ^ 2) * M 0 0 := rfl

/-- Linear control coupling `M_{0,0} A B x + M_{0,1} (\bar A B + \rho \bar C D) l` in
`mvQuadExpectation`. -/
def mvQuadLinCoeff (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (x l : ℝ) : ℝ :=
  M 0 0 * (p.A * p.B) * x + M 0 1 * (p.aBar * p.B + p.rho * p.cBar * p.D) * l

theorem mvQuadLinCoeff_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (x l : ℝ) :
    mvQuadLinCoeff p M x l =
      M 0 0 * (p.A * p.B) * x + M 0 1 * (p.aBar * p.B + p.rho * p.cBar * p.D) * l := rfl

/-- Control-independent state quadratic form in `mvQuadExpectation`. -/
def mvQuadStateTerm (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (x l : ℝ) : ℝ :=
  M 0 0 * p.A ^ 2 * x ^ 2 + 2 * M 0 1 * (p.A * p.aBar) * x * l +
    M 1 1 * (p.aBar ^ 2 + p.cBar ^ 2) * l ^ 2

theorem mvQuadStateTerm_def (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (x l : ℝ) :
    mvQuadStateTerm p M x l =
      M 0 0 * p.A ^ 2 * x ^ 2 + 2 * M 0 1 * (p.A * p.aBar) * x * l +
        M 1 1 * (p.aBar ^ 2 + p.cBar ^ 2) * l ^ 2 := rfl

private lemma mvQuadExpectation_split (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x l u : ℝ) :
    mvQuadExpectation p M x l u =
      mvQuadStateTerm p M x l + (mvQuadQuadCoeff p M * u ^ 2 + 2 * mvQuadLinCoeff p M x l * u) := by
  rw [mvQuadExpectation_def, mvQuadStateTerm_def, mvQuadQuadCoeff_def, mvQuadLinCoeff_def]; ring

private lemma integrable_mvQuadExpectation (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x l : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) :
    Integrable (fun u : ℝ ↦ mvQuadExpectation p M x l u) μ := by
  have hpt : (fun u : ℝ ↦ mvQuadExpectation p M x l u) = fun u ↦
      mvQuadStateTerm p M x l + (mvQuadQuadCoeff p M * u ^ 2 + 2 * mvQuadLinCoeff p M x l * u) :=
    funext fun u ↦ mvQuadExpectation_split p M x l u
  rw [hpt]
  exact (integrable_const _).add
    ((h2.integrable_sq.const_mul _).add ((h2.integrable one_le_two).const_mul _))

/-- Decomposition of `mvBellmanEval` into the 1D quadratic Gibbs free energy and the
control-independent state quadratic term. -/
theorem mvBellmanEval_split (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    {policy : ℝ → ℝ → Measure ℝ} (x l : ℝ) [IsProbabilityMeasure (policy x l)]
    (h2 : MemLp id 2 (policy x l)) :
    mvBellmanEval p M c policy x l =
      (((∫ u, mvQuadQuadCoeff p M * u ^ 2 + 2 * mvQuadLinCoeff p M x l * u ∂policy x l : ℝ) :
          EReal) +
        (p.lam : EReal) * (-InformationTheory.diffEntropy (policy x l))) +
        ((mvQuadStateTerm p M x l + c : ℝ) : EReal) := by
  rw [mvBellmanEval_def]
  have hint : Integrable
      (fun u : ℝ ↦ mvQuadQuadCoeff p M * u ^ 2 + 2 * mvQuadLinCoeff p M x l * u) (policy x l) :=
    (h2.integrable_sq.const_mul _).add ((h2.integrable one_le_two).const_mul _)
  have hpt : (fun u : ℝ ↦ mvQuadExpectation p M x l u) = fun u ↦
      mvQuadStateTerm p M x l + (mvQuadQuadCoeff p M * u ^ 2 + 2 * mvQuadLinCoeff p M x l * u) :=
    funext fun u ↦ mvQuadExpectation_split p M x l u
  rw [hpt, integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    EReal.coe_add, EReal.coe_add]
  ac_rfl

/-- Exact closed-form evaluation of `mvBellmanEval` on an affine Gaussian feedback policy
`u ~ \mathcal{N}(k_1 x + k_2 l, v)` (`v ≠ 0`). -/
theorem mvBellmanEval_affineGaussian (p : MVALMParameters) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c k1 k2 : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x l : ℝ) :
    mvBellmanEval p M c (fun x' l' ↦ ProbabilityTheory.gaussianReal (k1 * x' + k2 * l') v) x l =
      ((⟪stateVec x l, (mvEvalMatrix p k1 k2 M).toEuclideanLin (stateVec x l)⟫ +
        (c + (p.B ^ 2 + p.D ^ 2) * M 0 0 * (v : ℝ) -
          (p.lam / 2) * Real.log (2 * π * Real.exp 1 * (v : ℝ))) : ℝ) : EReal) := by
  have h2 : MemLp id 2 (ProbabilityTheory.gaussianReal (k1 * x + k2 * l) v) :=
    memLp_id_gaussianReal 2
  rw [mvBellmanEval_split p M c x l h2,
    InformationTheory.quadraticGibbsReal_gaussianReal _ _ p.lam (k1 * x + k2 * l) hv,
    ← EReal.coe_add]
  congr 1
  rw [inner_matrix_stateVec, mvEvalMatrix_10, mvEvalMatrix_00, mvEvalMatrix_01, mvEvalMatrix_11,
    mvQuadStateTerm_def, mvQuadQuadCoeff_def, mvQuadLinCoeff_def]
  ring

/-! ### 2. Initial Gaussian Policy Schedule and Lemma `\ref{lem:KLN}` -/

/-- Initial Gaussian feedback control schedule `\bar\pi_t(u; x, l) =
\mathcal{N}(K_1 x + K_2 l, \lambda L N^{T - t - 1})`. -/
def initialKLNPolicy (p : MVALMParameters) (K1 K2 L N : ℝ) (t : ℕ) (x l : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (K1 * x + K2 * l) (p.lam * L * N ^ (p.T - t - 1)).toNNReal

theorem initialKLNPolicy_def (p : MVALMParameters) (K1 K2 L N : ℝ) (t : ℕ) (x l : ℝ) :
    initialKLNPolicy p K1 K2 L N t x l =
      ProbabilityTheory.gaussianReal (K1 * x + K2 * l) (p.lam * L * N ^ (p.T - t - 1)).toNNReal :=
  rfl

/-- Printed asymmetric matrix recursion `M_t` for initial Gaussian schedule evaluation. -/
def paperKLNMatrix (p : MVALMParameters) (K1 K2 : ℝ) (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if p.T ≤ t then mat2 1 (-1) (-1) 1
  else
    let M := paperKLNMatrix p K1 K2 (t + 1)
    let bd := p.B ^ 2 + p.D ^ 2
    let bBar := p.aBar * p.B + p.rho * p.cBar * p.D
    mat2 ((p.A ^ 2 + 2 * p.A * p.B * K1 + bd * K1 ^ 2) * M 0 0)
      (p.A * p.aBar * M 0 1 + (2 * p.A * p.B * K2 + bd * K1 * K2) * M 0 0)
      ((p.A * p.aBar + 2 * bBar * K1) * M 1 0 + bd * K2 * K1 * M 0 0)
      ((p.aBar ^ 2 + p.cBar ^ 2) * M 1 1 + 2 * bBar * K2 * M 1 0 + bd * K2 ^ 2 * M 0 0)
termination_by p.T - t

@[simp] theorem paperKLNMatrix_of_le (p : MVALMParameters) (K1 K2 : ℝ) {t : ℕ}
    (ht : p.T ≤ t) : paperKLNMatrix p K1 K2 t = mat2 1 (-1) (-1) 1 := by
  rw [paperKLNMatrix]; split_ifs; rfl

theorem paperKLNMatrix_step (p : MVALMParameters) (K1 K2 : ℝ) {t : ℕ} (ht : t < p.T) :
    paperKLNMatrix p K1 K2 t =
      let M := paperKLNMatrix p K1 K2 (t + 1)
      let bd := p.B ^ 2 + p.D ^ 2
      let bBar := p.aBar * p.B + p.rho * p.cBar * p.D
      mat2 ((p.A ^ 2 + 2 * p.A * p.B * K1 + bd * K1 ^ 2) * M 0 0)
        (p.A * p.aBar * M 0 1 + (2 * p.A * p.B * K2 + bd * K1 * K2) * M 0 0)
        ((p.A * p.aBar + 2 * bBar * K1) * M 1 0 + bd * K2 * K1 * M 0 0)
        ((p.aBar ^ 2 + p.cBar ^ 2) * M 1 1 + 2 * bBar * K2 * M 1 0 + bd * K2 ^ 2 * M 0 0) := by
  rw [paperKLNMatrix]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rfl

/-- Printed rational constant offset `f(t)` with `1 - N \bar m` in the denominator. -/
def paperKLNConst (p : MVALMParameters) (K1 L N : ℝ) (t : ℕ) : ℝ :=
  p.lam * L * (p.B ^ 2 + p.D ^ 2) * (1 - (N * mBar p K1) ^ (p.T - t)) /
      (1 - N * mBar p K1) -
    (p.lam / 2) * Real.log (2 * π * p.lam * L) * ((p.T - t : ℕ) : ℝ) -
    (p.lam / 2) * ((p.T - t : ℕ) : ℝ) -
    (p.lam / 2) * Real.log N * (((p.T - t - 1) * (p.T - t) : ℕ) : ℝ) / 2

theorem paperKLNConst_def (p : MVALMParameters) (K1 L N : ℝ) (t : ℕ) :
    paperKLNConst p K1 L N t =
      p.lam * L * (p.B ^ 2 + p.D ^ 2) * (1 - (N * mBar p K1) ^ (p.T - t)) /
          (1 - N * mBar p K1) -
        (p.lam / 2) * Real.log (2 * π * p.lam * L) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * Real.log N * (((p.T - t - 1) * (p.T - t) : ℕ) : ℝ) / 2 := rfl

/-- Repaired symmetric matrix recursion `M_t` using `H_t K + K' H_t'`. -/
def repairedKLNMatrix (p : MVALMParameters) (K1 K2 : ℝ) (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if p.T ≤ t then mat2 1 (-1) (-1) 1
  else mvEvalMatrix p K1 K2 (repairedKLNMatrix p K1 K2 (t + 1))
termination_by p.T - t

/-- Repaired geometric-sum constant offset `f(t)`, valid even when `N * \bar m = 1`. -/
def repairedKLNConst (p : MVALMParameters) (K1 L N : ℝ) (t : ℕ) : ℝ :=
  p.lam * L * (p.B ^ 2 + p.D ^ 2) * (∑ s ∈ Finset.range (p.T - t), (N * mBar p K1) ^ s) -
    (p.lam / 2) * Real.log (2 * π * p.lam * L) * ((p.T - t : ℕ) : ℝ) -
    (p.lam / 2) * ((p.T - t : ℕ) : ℝ) -
    (p.lam / 2) * Real.log N * (((p.T - t - 1) * (p.T - t) : ℕ) : ℝ) / 2

theorem repairedKLNConst_def (p : MVALMParameters) (K1 L N : ℝ) (t : ℕ) :
    repairedKLNConst p K1 L N t =
      p.lam * L * (p.B ^ 2 + p.D ^ 2) * (∑ s ∈ Finset.range (p.T - t), (N * mBar p K1) ^ s) -
        (p.lam / 2) * Real.log (2 * π * p.lam * L) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * Real.log N * (((p.T - t - 1) * (p.T - t) : ℕ) : ℝ) / 2 := rfl

@[simp] theorem repairedKLNMatrix_of_le (p : MVALMParameters) (K1 K2 : ℝ) {t : ℕ}
    (ht : p.T ≤ t) : repairedKLNMatrix p K1 K2 t = mat2 1 (-1) (-1) 1 := by
  rw [repairedKLNMatrix]; split_ifs; rfl

theorem repairedKLNMatrix_step (p : MVALMParameters) (K1 K2 : ℝ) {t : ℕ} (ht : t < p.T) :
    repairedKLNMatrix p K1 K2 t = mvEvalMatrix p K1 K2 (repairedKLNMatrix p K1 K2 (t + 1)) := by
  rw [repairedKLNMatrix]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rfl

theorem repairedKLNMatrix_isSymm (p : MVALMParameters) (K1 K2 : ℝ) (t : ℕ) :
    (repairedKLNMatrix p K1 K2 t).IsSymm := by
  by_cases ht : p.T ≤ t
  · rw [repairedKLNMatrix_of_le p K1 K2 ht]; exact mat2_isSymm 1 (-1) 1
  · rw [repairedKLNMatrix_step p K1 K2 (lt_of_not_ge ht)]
    exact mvEvalMatrix_isSymm p K1 K2 _

/-- Diagonal `(0, 0)` entry of `repairedKLNMatrix`: `M_{t,11} = \bar m^{T - t}`. -/
theorem repairedKLNMatrix_00 (p : MVALMParameters) (K1 K2 : ℝ) (t : ℕ) :
    repairedKLNMatrix p K1 K2 t 0 0 = (mBar p K1) ^ (p.T - t) := by
  induction hk : p.T - t generalizing t with
  | zero => simp [repairedKLNMatrix_of_le p K1 K2 (Nat.sub_eq_zero_iff_le.mp hk)]
  | succ k ih =>
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      have hk1 : p.T - (t + 1) = k := by omega
      rw [repairedKLNMatrix_step p K1 K2 ht, mvEvalMatrix_00, ih (t + 1) hk1, ← mBar_def, pow_succ']

theorem repairedKLNMatrix_00_pos (p : MVALMParameters) (K1 K2 : ℝ) (t : ℕ) :
    0 < repairedKLNMatrix p K1 K2 t 0 0 := by
  rw [repairedKLNMatrix_00]; exact pow_pos (p.mBar_pos K1) _

@[simp] theorem repairedKLNConst_of_le (p : MVALMParameters) (K1 L N : ℝ) {t : ℕ}
    (ht : p.T ≤ t) : repairedKLNConst p K1 L N t = 0 := by
  simp [repairedKLNConst_def, Nat.sub_eq_zero_iff_le.mpr ht]

/-- When `N * \bar m ≠ 1`, `repairedKLNConst` reduces to the paper's rational formula. -/
theorem repairedKLNConst_eq_div (p : MVALMParameters) (K1 L N : ℝ) (t : ℕ)
    (hNm : N * mBar p K1 ≠ 1) :
    repairedKLNConst p K1 L N t = paperKLNConst p K1 L N t := by
  rw [repairedKLNConst_def, paperKLNConst_def]
  set r : ℝ := N * mBar p K1
  have hgeom : (∑ s ∈ Finset.range (p.T - t), r ^ s) = (1 - r ^ (p.T - t)) / (1 - r) :=
    eq_div_of_mul_eq (sub_ne_zero.mpr hNm.symm) (by linear_combination -mul_geom_sum r (p.T - t))
  rw [hgeom, ← mul_div_assoc]

/-- One-step backward recurrence for `repairedKLNConst`. -/
theorem repairedKLNConst_step (p : MVALMParameters) (K1 L N : ℝ) {t : ℕ}
    (ht : t < p.T) (hL : 0 < L) (hN : 0 < N) :
    repairedKLNConst p K1 L N t =
      repairedKLNConst p K1 L N (t + 1) +
        (p.B ^ 2 + p.D ^ 2) * (mBar p K1) ^ (p.T - t - 1) *
          (p.lam * L * N ^ (p.T - t - 1)) -
        (p.lam / 2) * Real.log (2 * π * Real.exp 1 * (p.lam * L * N ^ (p.T - t - 1))) := by
  obtain ⟨k, hTt⟩ : ∃ k : ℕ, p.T - t = k + 1 := ⟨p.T - t - 1, by omega⟩
  have hTt1 : p.T - (t + 1) = k := by omega
  have hTt1_sub : p.T - (t + 1) - 1 = k - 1 := by omega
  rw [repairedKLNConst_def, repairedKLNConst_def]
  rw [hTt1_sub, hTt, hTt1, Nat.add_sub_cancel, Finset.sum_range_succ, mul_add, mul_pow]
  have hk_real : (((k - 1) * k : ℕ) : ℝ) + 2 * (k : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring :
      (k - 1) * k + 2 * k = k * (k + 1))
  have hpos1 : 0 < 2 * π * p.lam * L := mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) p.hlam) hL
  have hlog : Real.log (2 * π * Real.exp 1 * (p.lam * L * N ^ k)) =
      Real.log (2 * π * p.lam * L) + 1 + (k : ℝ) * Real.log N := by
    rw [show 2 * π * Real.exp 1 * (p.lam * L * N ^ k) =
        (2 * π * p.lam * L) * Real.exp 1 * N ^ k by ring,
      Real.log_mul (mul_pos hpos1 (Real.exp_pos 1)).ne' (pow_pos hN k).ne',
      Real.log_mul hpos1.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow]
  rw [hlog, Nat.cast_add, Nat.cast_one]
  linear_combination (p.lam / 2 * Real.log N / 2) * hk_real

/-- Backward stochastic dynamic programming value function `J^\pi(t, x, l)` of an arbitrary
Markov feedback policy schedule `policy : ℕ → ℝ → ℝ → Measure ℝ` over the correlated white-noise
MV-ALM dynamics on any probability space `Ω` carrying `CorrelatedWhiteNoise Ω p.rho`. -/
def mvStochasticValue (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (policy : ℕ → ℝ → ℝ → Measure ℝ) (t : ℕ) (x l : ℝ) : EReal :=
  if p.T ≤ t then
    ((⟪stateVec x l, (mat2 1 (-1) (-1) 1).toEuclideanLin (stateVec x l)⟫ : ℝ) : EReal)
  else
    ((∫ u, ∫ ω : Ω,
        (mvStochasticValue p noise policy (t + 1)
          (p.A * x + p.B * u + p.D * u * noise.wX ω)
          (p.aBar * l + p.cBar * l * noise.wY ω)).toReal ∂volume ∂policy t x l : ℝ) : EReal) +
      (p.lam : EReal) * (-InformationTheory.diffEntropy (policy t x l))
termination_by p.T - t

@[simp] theorem mvStochasticValue_of_le (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (policy : ℕ → ℝ → ℝ → Measure ℝ) {t : ℕ} (ht : p.T ≤ t) (x l : ℝ) :
    mvStochasticValue p noise policy t x l =
      ((⟪stateVec x l, (mat2 1 (-1) (-1) 1).toEuclideanLin (stateVec x l)⟫ : ℝ) : EReal) := by
  rw [mvStochasticValue]; split_ifs; rfl

theorem mvStochasticValue_of_lt (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (policy : ℕ → ℝ → ℝ → Measure ℝ) {t : ℕ} (ht : t < p.T) (x l : ℝ) :
    mvStochasticValue p noise policy t x l =
      ((∫ u, ∫ ω : Ω,
          (mvStochasticValue p noise policy (t + 1)
            (p.A * x + p.B * u + p.D * u * noise.wX ω)
            (p.aBar * l + p.cBar * l * noise.wY ω)).toReal ∂volume ∂policy t x l : ℝ) : EReal) +
        (p.lam : EReal) * (-InformationTheory.diffEntropy (policy t x l)) := by
  rw [mvStochasticValue]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rfl

theorem mvStochasticValue_step_of_quad (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (policy : ℕ → ℝ → ℝ → Measure ℝ) {t : ℕ} (ht : t < p.T)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) (c : ℝ)
    (hnext : ∀ x' l' : ℝ,
      mvStochasticValue p noise policy (t + 1) x' l' =
        ((⟪stateVec x' l', M.toEuclideanLin (stateVec x' l')⟫ + c : ℝ) : EReal))
    (x l : ℝ) [IsProbabilityMeasure (policy t x l)] (h2 : MemLp id 2 (policy t x l)) :
    mvStochasticValue p noise policy t x l = mvBellmanEval p M c (policy t) x l := by
  rw [mvStochasticValue]
  split_ifs with h
  · exact absurd ht (not_lt_of_ge h)
  · rw [mvBellmanEval_def]
    let noise' : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho :=
      { wX := noise.wX, wY := noise.wY, memLp_wX := noise.memLp_wX, memLp_wY := noise.memLp_wY,
        mean_wX := noise.mean_wX, mean_wY := noise.mean_wY,
        secondMoment_wX := noise.secondMoment_wX, secondMoment_wY := noise.secondMoment_wY,
        corr_wX_wY := noise.corr_wX_wY }
    have hinner : ∀ u : ℝ,
        (∫ ω : Ω,
          (mvStochasticValue p noise policy (t + 1)
            (p.A * x + p.B * u + p.D * u * noise.wX ω)
            (p.aBar * l + p.cBar * l * noise.wY ω)).toReal ∂volume) =
          mvQuadExpectation p M x l u + c := fun u ↦ by
      let nx := fun ω : Ω ↦
        nextX (toLQControlParameters p) x (WithLp.toLp 2 fun _ ↦ u) (noise'.wX ω)
      let ny := fun ω : Ω ↦ nextY (toLQControlParameters p) l (noise'.wY ω)
      have hpt : (fun ω : Ω ↦
          (mvStochasticValue p noise policy (t + 1)
            (p.A * x + p.B * u + p.D * u * noise.wX ω)
            (p.aBar * l + p.cBar * l * noise.wY ω)).toReal) =
          fun ω ↦ ⟪stateVec (nx ω) (ny ω), M.toEuclideanLin (stateVec (nx ω) (ny ω))⟫ + c :=
        funext fun ω ↦ by
          rw [hnext, EReal.toReal_coe]
          simp only [nx, ny, nextX_def, nextY_def, toLQControlParameters_A,
            inner_toLQControlParameters_B, toLQControlParameters_C, inner_toLQControlParameters_D,
            toLQControlParameters_aBar, toLQControlParameters_cBar, zero_mul, zero_add]
          rfl
      have hint_quad : Integrable (fun ω : Ω ↦
          ⟪stateVec (nx ω) (ny ω), M.toEuclideanLin (stateVec (nx ω) (ny ω))⟫) volume := by
        have hpt2 : (fun ω : Ω ↦
            ⟪stateVec (nx ω) (ny ω), M.toEuclideanLin (stateVec (nx ω) (ny ω))⟫) =
            fun ω ↦
              ((((M 0 0 * (p.A * x + p.B * u) ^ 2 +
                  (M 0 1 + M 1 0) * (p.A * x + p.B * u) * (p.aBar * l) +
                  M 1 1 * (p.aBar * l) ^ 2 : ℝ) +
                (2 * M 0 0 * (p.A * x + p.B * u) * (p.D * u) +
                  (M 0 1 + M 1 0) * (p.D * u) * (p.aBar * l)) * noise'.wX ω) +
                ((M 0 1 + M 1 0) * (p.A * x + p.B * u) * (p.cBar * l) +
                  2 * M 1 1 * (p.aBar * l) * (p.cBar * l)) * noise'.wY ω) +
                (M 0 0 * (p.D * u) ^ 2) * (noise'.wX ω) ^ 2 +
                ((M 0 1 + M 1 0) * (p.D * u) * (p.cBar * l)) * (noise'.wX ω * noise'.wY ω)) +
                (M 1 1 * (p.cBar * l) ^ 2) * (noise'.wY ω) ^ 2 := funext fun ω ↦ by
          rw [inner_matrix_stateVec]
          simp only [nx, ny, nextX_def, nextY_def, toLQControlParameters_A,
            inner_toLQControlParameters_B, toLQControlParameters_C, inner_toLQControlParameters_D,
            toLQControlParameters_aBar, toLQControlParameters_cBar, zero_mul, zero_add]
          ring
        rw [hpt2]
        exact (((((integrable_const _).add
          ((noise'.memLp_wX.integrable one_le_two).const_mul _)).add
          ((noise'.memLp_wY.integrable one_le_two).const_mul _)).add
          (noise'.memLp_wX.integrable_sq.const_mul _)).add
          ((noise'.memLp_wX.integrable_mul noise'.memLp_wY).const_mul _)).add
          (noise'.memLp_wY.integrable_sq.const_mul _)
      rw [hpt, integral_add hint_quad (integrable_const c), integral_const, probReal_univ, one_smul]
      change condQuadExpectation (toLQControlParameters p) noise' M x l
          (WithLp.toLp 2 fun _ : Fin 1 ↦ u) + c = mvQuadExpectation p M x l u + c
      rw [condQuadExpectation_eq, mvQuadExpectation_def]
      simp only [toLQControlParameters_A, inner_toLQControlParameters_B, toLQControlParameters_C,
        inner_toLQControlParameters_D, toLQControlParameters_aBar, toLQControlParameters_cBar,
        toLQControlParameters_rho]
      rw [(hM.apply 1 0).symm]
      ring
    simp_rw [hinner]
    rw [integral_add (integrable_mvQuadExpectation p M x l h2) (integrable_const c), integral_const,
      probReal_univ, one_smul, EReal.coe_add]
    ac_rfl

/-- Exact backward evaluation of the initial Gaussian schedule `initialKLNPolicy` in `EReal` for
all `t : ℕ`, `0 < L`, `0 < N`, and any `CorrelatedWhiteNoise Ω p.rho`. -/
theorem lem_KLN_repaired (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N) (t : ℕ) (x l : ℝ) :
    mvStochasticValue p noise (initialKLNPolicy p K1 K2 L N) t x l =
      ((⟪stateVec x l, (repairedKLNMatrix p K1 K2 t).toEuclideanLin (stateVec x l)⟫ +
        repairedKLNConst p K1 L N t : ℝ) : EReal) := by
  induction hk : p.T - t generalizing t x l with
  | zero =>
      have ht : p.T ≤ t := Nat.sub_eq_zero_iff_le.mp hk
      rw [mvStochasticValue_of_le p noise _ ht, repairedKLNMatrix_of_le p K1 K2 ht,
        repairedKLNConst_of_le p K1 L N ht, add_zero]
  | succ k ih =>
      have ht : t < p.T := Nat.lt_of_sub_pos (hk ▸ Nat.succ_pos k)
      have hk1 : p.T - (t + 1) = k := by omega
      have hnext : ∀ x' l' : ℝ,
          mvStochasticValue p noise (initialKLNPolicy p K1 K2 L N) (t + 1) x' l' =
            ((⟪stateVec x' l',
                (repairedKLNMatrix p K1 K2 (t + 1)).toEuclideanLin (stateVec x' l')⟫ +
              repairedKLNConst p K1 L N (t + 1) : ℝ) : EReal) :=
        fun x' l' ↦ ih (t + 1) x' l' hk1
      have hprob : IsProbabilityMeasure (initialKLNPolicy p K1 K2 L N t x l) := by
        rw [initialKLNPolicy_def]; infer_instance
      rw [mvStochasticValue_step_of_quad p noise (initialKLNPolicy p K1 K2 L N) ht
          (repairedKLNMatrix_isSymm p K1 K2 (t + 1)) (repairedKLNConst p K1 L N (t + 1))
          hnext x l (h2 := memLp_id_gaussianReal 2)]
      set v : ℝ≥0 := (p.lam * L * N ^ (p.T - t - 1)).toNNReal
      have hv_pos : 0 < p.lam * L * N ^ (p.T - t - 1) :=
        mul_pos (mul_pos p.hlam hL) (pow_pos hN _)
      change mvBellmanEval p (repairedKLNMatrix p K1 K2 (t + 1))
          (repairedKLNConst p K1 L N (t + 1))
          (fun x' l' ↦ ProbabilityTheory.gaussianReal (K1 * x' + K2 * l') v) x l = _
      rw [mvBellmanEval_affineGaussian p (repairedKLNMatrix p K1 K2 (t + 1))
          (repairedKLNConst p K1 L N (t + 1)) K1 K2 (Real.toNNReal_pos.mpr hv_pos).ne' x l,
        ← repairedKLNMatrix_step p K1 K2 ht, repairedKLNMatrix_00 p K1 K2 (t + 1), hk1,
        Real.coe_toNNReal _ hv_pos.le]
      congr 2
      have hk_eq : k = p.T - t - 1 := by omega
      rw [hk_eq, ← repairedKLNConst_step p K1 L N ht hL hN]

/-- Specialization of `lem_KLN_repaired` when `N * \bar m ≠ 1`, matching `paperKLNConst`. -/
theorem lem_KLN_repaired_of_ne_one (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N) (hNm : N * mBar p K1 ≠ 1) (t : ℕ) (x l : ℝ) :
    mvStochasticValue p noise (initialKLNPolicy p K1 K2 L N) t x l =
      ((⟪stateVec x l, (repairedKLNMatrix p K1 K2 t).toEuclideanLin (stateVec x l)⟫ +
        paperKLNConst p K1 L N t : ℝ) : EReal) := by
  rw [lem_KLN_repaired p noise K1 K2 L N hL hN t x l, repairedKLNConst_eq_div p K1 L N t hNm]

/-- Resonant closed form of `repairedKLNConst` when `N * \bar m = 1`: the geometric sum reduces to
`p.T - t`. -/
theorem repairedKLNConst_of_eq_one (p : MVALMParameters) (K1 L N : ℝ) (t : ℕ)
    (hNm : N * mBar p K1 = 1) :
    repairedKLNConst p K1 L N t =
      p.lam * L * (p.B ^ 2 + p.D ^ 2) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * Real.log (2 * π * p.lam * L) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * ((p.T - t : ℕ) : ℝ) -
        (p.lam / 2) * Real.log N * (((p.T - t - 1) * (p.T - t) : ℕ) : ℝ) / 2 := by
  rw [repairedKLNConst_def, hNm]
  simp

/-- Counterexample refuting unsymmetrized Gaussian policy evaluation (`paperKLNMatrix`):
at `T = 2, t = 0` with `A = \bar A = B = D = 1`, `\bar C = \rho = 0`, `K_1 = 0, K_2 = 1`,
`L = 1, N = 2` (so `N * \bar m = 2 ≠ 1`, avoiding any denominator singularity), asymmetric
propagation in `paperKLNMatrix` gives `(2, 2)` entry `1` vs true `3` (`-2 ≠ 0`), and at `(0, 1)`
the printed formula differs from `mvStochasticValue` by `-2 ≠ 0`. -/
theorem lem_KLN_paper_counterexample :
    ∃ (p : MVALMParameters) (hρ : p.rho ^ 2 ≤ 1) (K1 K2 L N : ℝ),
      p.T = 2 ∧ 0 < L ∧ 0 < N ∧ N * mBar p K1 ≠ 1 ∧
      paperKLNMatrix p K1 K2 0 1 1 = 1 ∧
      repairedKLNMatrix p K1 K2 0 1 1 = 3 ∧
      paperKLNMatrix p K1 K2 0 1 1 - repairedKLNMatrix p K1 K2 0 1 1 = -2 ∧
      ((⟪stateVec 0 1, (paperKLNMatrix p K1 K2 0).toEuclideanLin (stateVec 0 1)⟫ +
        paperKLNConst p K1 L N 0 : ℝ) : EReal) ≠
        mvStochasticValue p (correlatedWhiteNoiseStd p.rho hρ)
          (initialKLNPolicy p K1 K2 L N) 0 0 1 := by
  let p : MVALMParameters :=
    { T := 2, A := 1, B := 1, D := 1, aBar := 1, cBar := 0, rho := 0, lam := 1,
      hD := by norm_num, hA := by norm_num, hlam := by norm_num }
  have hρ : p.rho ^ 2 ≤ 1 := by norm_num [p]
  have hm2 : (2 : ℝ) * mBar p 0 ≠ 1 := by rw [mBar_def]; norm_num [p]
  have hM2 : paperKLNMatrix p 0 1 2 = mat2 1 (-1) (-1) 1 :=
    paperKLNMatrix_of_le p 0 1 (by simp [p])
  have hM1 : paperKLNMatrix p 0 1 1 = mat2 1 1 (-1) 1 := by
    rw [paperKLNMatrix_step p 0 1 (by simp [p]), hM2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p] <;> norm_num
  have hM0 : paperKLNMatrix p 0 1 0 = mat2 1 3 (-1) 1 := by
    rw [paperKLNMatrix_step p 0 1 (by simp [p]), hM1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p] <;> norm_num
  have hR1 : repairedKLNMatrix p 0 1 1 = mat2 1 0 0 1 := by
    rw [repairedKLNMatrix_step p 0 1 (by simp [p]), repairedKLNMatrix_of_le p 0 1 (by simp [p])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p]; norm_num
  have hR0 : repairedKLNMatrix p 0 1 0 = mat2 1 1 1 3 := by
    rw [repairedKLNMatrix_step p 0 1 (by simp [p]), hR1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p]; norm_num
  refine ⟨p, hρ, 0, 1, 1, 2, rfl, by norm_num, by norm_num, hm2, by simp [hM0], by simp [hR0],
    by simp [hM0, hR0]; norm_num, ?_⟩
  rw [lem_KLN_repaired p (correlatedWhiteNoiseStd p.rho hρ) 0 1 1 2
      (by norm_num) (by norm_num) 0 0 1,
    ne_eq, EReal.coe_eq_coe_iff, inner_matrix_stateVec, inner_matrix_stateVec, hM0, hR0,
    repairedKLNConst_eq_div p 0 1 2 0 hm2]
  simp

end Papers.arxiv_2412_05906
