module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.MatrixModel
public import Papers.arxiv_2405_07294.VectorModel

/-!
# Matrix Rate Sequences, Assumptions `(M1)`--`(M5)`, Dimension Limits, and Model Sequence

This module formalizes the auxiliary rate sequences `matrixRateC1` and `matrixRateC2`
(`main.tex` lines 629--630), the sharp diagonal cross-and-noise rate sequences
`matrixSharpRateC1` and `matrixSharpRateC2`, literal assumptions `(M1)`, `(M3)`, `(M4)`, `(M5)`,
the deduction $d_1, d_2, T_n \to \infty$ and unconditional convergence of `matrixSharpRateC{1,2}`
under `(M1) + (M5)`, and the `MatrixFactorModelSeq` bundle with mode-swap transpose duality
(`.swap`) from Weilin Chen and Clifford Lam, *Factor Strength Estimation in Vector and Matrix Time
Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».matrixRateC1`, `Papers.«arxiv-2405.07294».matrixRateC2`,
  `Papers.«arxiv-2405.07294».matrixSharpRateC1`, `Papers.«arxiv-2405.07294».matrixSharpRateC2`:
  paper-stated and sharp diagonal cross-and-noise auxiliary rate sequences, dominance bounds, and
  comparison with `vectorRateC`.
* `Papers.«arxiv-2405.07294».MatrixAssumptionM1`, `Papers.«arxiv-2405.07294».MatrixAssumptionM3`,
  `Papers.«arxiv-2405.07294».MatrixAssumptionM4`, `Papers.«arxiv-2405.07294».MatrixAssumptionM5`,
  `Papers.«arxiv-2405.07294».tendsto_dims_of_M1_M5`,
  `Papers.«arxiv-2405.07294».matrixSharpRateC1_tendsto_zero_of_M1_M5`: matrix assumptions and
  unconditional dimension and sharp rate limits.
* `Papers.«arxiv-2405.07294».MatrixFactorModelSeq`,
  `Papers.«arxiv-2405.07294».MatrixFactorModelSeq.swap`,
  `Papers.«arxiv-2405.07294».HasMatrixIC`, `Papers.«arxiv-2405.07294».HasMatrixM4`,
  `Papers.«arxiv-2405.07294».HasMatrixM5`,
  `Papers.«arxiv-2405.07294».HasMatrixFactorSqRate`: model sequence bundle, mode-swap duality,
  identifiability, and hypothesis predicates.

## Source correspondence

* Section 3.2 (`main.tex` lines 584--647): `(M3)`--`(M5)`, eq. (3.10) rates $c_{1,j}, c_{2,j}$,
  and comparison with `vectorRateC` when $\alpha_{2,1} = 1$.
* Section 5 Appendix (`main.tex` lines 1215--1358): trace/diagonal rate estimates under `(M5)`.

## Formalization notes

* In `(M3)` (`main.tex` line 586), the literal formula contains an extra factor $1/T$ inside the
  sum $\frac{1}{d_2 T} \sum_{t=1}^T \frac{\mathbf{E}_t \mathbf{E}_t^\top}{T}$, inconsistent with
  lines 1276 and 1322 ($\|\frac{1}{T}\sum \mathbf{E}_t \mathbf{E}_t^\top\| = O_{\mathbb{P}}(d_2 +
  d_1/T)$). `MatrixAssumptionM3` uses the intended scaling $\frac{1}{d_{3-k} T}$.
* In `main.tex` lines 629--630, the claim $c_{k,j} = o(1)$ fails when $\alpha_{k,1} < 1$ (see
  `MatrixSharpness.lean` and `Papers/arxiv-2405.07294/README.md#formalization-notes`). However,
  `matrixSharpRateC1` and `matrixSharpRateC2` converge unconditionally to $0$ under `(M1) + (M5)`
  alone (`matrixSharpRateC1_tendsto_zero_of_M1_M5`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Rate Sequences `matrixRateC{1,2}` and Sharp Rates `matrixSharpRateC{1,2}` -/

/-- Auxiliary mode-1 rate sequence from Theorem 3 (`main.tex` line 629):
$c_{1,j}(n) = d_1^{\alpha_{1,1}/2 - \alpha_{1,j}} d_2^{(1-\alpha_{2,1})/2}
\sqrt{1 + d_1 / (d_2 T)} + d_1^{-\alpha_{1,j}} d_2^{1-\alpha_{2,1}} (1 + d_1 / (d_2 T))$. -/
noncomputable def matrixRateC1 {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (i2_max : Fin r2)
    (j : Fin r1) (n : ℕ) : ℝ :=
  (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * (d2 n : ℝ) ^ ((1 - α2 i2_max) / 2) *
      Real.sqrt (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) +
    (d1 n : ℝ) ^ (- α1 j) * (d2 n : ℝ) ^ (1 - α2 i2_max) *
      (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ)))

theorem matrixRateC1_def {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (i2_max : Fin r2)
    (j : Fin r1) (n : ℕ) :
    matrixRateC1 d1 d2 T α1 α2 i1_max i2_max j n =
      (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * (d2 n : ℝ) ^ ((1 - α2 i2_max) / 2) *
          Real.sqrt (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) +
        (d1 n : ℝ) ^ (- α1 j) * (d2 n : ℝ) ^ (1 - α2 i2_max) *
          (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) := by rfl

/-- Auxiliary mode-2 rate sequence $c_{2,j}(n)$ (`main.tex` line 630) by mode swap. -/
noncomputable def matrixRateC2 {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (i2_max : Fin r2)
    (j : Fin r2) (n : ℕ) : ℝ :=
  matrixRateC1 d2 d1 T α2 α1 i2_max i1_max j n

theorem matrixRateC2_def {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (i2_max : Fin r2)
    (j : Fin r2) (n : ℕ) :
    matrixRateC2 d1 d2 T α1 α2 i1_max i2_max j n =
      matrixRateC1 d2 d1 T α2 α1 i2_max i1_max j n := by rfl

/-- Sharp mode-1 diagonal cross-and-noise rate sequence:
$\tilde{c}_{1,j}(n) = d_1^{-\alpha_{1,j}/2} d_2^{(1-\alpha_{2,1})/2} \sqrt{1 + d_1 / (d_2 T)} +
d_1^{-\alpha_{1,j}} d_2^{1-\alpha_{2,1}} (1 + d_1 / (d_2 T))$. -/
noncomputable def matrixSharpRateC1 {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i2_max : Fin r2) (j : Fin r1) (n : ℕ) : ℝ :=
  (d1 n : ℝ) ^ (- α1 j / 2) * (d2 n : ℝ) ^ ((1 - α2 i2_max) / 2) *
      Real.sqrt (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) +
    (d1 n : ℝ) ^ (- α1 j) * (d2 n : ℝ) ^ (1 - α2 i2_max) *
      (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ)))

theorem matrixSharpRateC1_def {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i2_max : Fin r2) (j : Fin r1) (n : ℕ) :
    matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n =
      (d1 n : ℝ) ^ (- α1 j / 2) * (d2 n : ℝ) ^ ((1 - α2 i2_max) / 2) *
          Real.sqrt (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) +
        (d1 n : ℝ) ^ (- α1 j) * (d2 n : ℝ) ^ (1 - α2 i2_max) *
          (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) := by rfl

/-- Sharp mode-2 diagonal cross-and-noise rate sequence $\tilde{c}_{2,j}(n)$ by mode swap. -/
noncomputable def matrixSharpRateC2 {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (j : Fin r2) (n : ℕ) : ℝ :=
  matrixSharpRateC1 d2 d1 T α2 α1 i1_max j n

theorem matrixSharpRateC2_def {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (j : Fin r2) (n : ℕ) :
    matrixSharpRateC2 d1 d2 T α1 α2 i1_max j n =
      matrixSharpRateC1 d2 d1 T α2 α1 i1_max j n := by rfl

theorem matrixRateC1_nonneg {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (i2_max : Fin r2)
    (j : Fin r1) (n : ℕ) :
    0 ≤ matrixRateC1 d1 d2 T α1 α2 i1_max i2_max j n := by
  rw [matrixRateC1_def]; positivity

theorem matrixRateC2_nonneg {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (i2_max : Fin r2)
    (j : Fin r2) (n : ℕ) :
    0 ≤ matrixRateC2 d1 d2 T α1 α2 i1_max i2_max j n :=
  matrixRateC1_nonneg d2 d1 T α2 α1 i2_max i1_max j n

theorem matrixSharpRateC1_nonneg {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i2_max : Fin r2) (j : Fin r1) (n : ℕ) :
    0 ≤ matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n := by
  rw [matrixSharpRateC1_def]; positivity

theorem matrixSharpRateC2_nonneg {r1 r2 : ℕ} (d1 d2 T : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) (i1_max : Fin r1) (j : Fin r2) (n : ℕ) :
    0 ≤ matrixSharpRateC2 d1 d2 T α1 α2 i1_max j n :=
  matrixSharpRateC1_nonneg d2 d1 T α2 α1 i1_max j n

/-- Dominance $\tilde{c}_{1,j}(n) \le c_{1,j}(n)$ whenever $d_1(n) \ge 1$ and
$\alpha_{1,j} \le \alpha_{1,1}$. -/
theorem matrixSharpRateC1_le_matrixRateC1 {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_max : Fin r1} {i2_max : Fin r2}
    {j : Fin r1} {n : ℕ} (hd1 : 1 ≤ d1 n) (hα : α1 j ≤ α1 i1_max) :
    matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n ≤
      matrixRateC1 d1 d2 T α1 α2 i1_max i2_max j n := by
  rw [matrixSharpRateC1_def, matrixRateC1_def]
  have hd1' : (1 : ℝ) ≤ (d1 n : ℝ) := by exact_mod_cast hd1
  have h_pow : (d1 n : ℝ) ^ (- α1 j / 2) ≤ (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) :=
    Real.rpow_le_rpow_of_exponent_le hd1' (by linarith)
  gcongr

/-- Mode-2 dominance $\tilde{c}_{2,j}(n) \le c_{2,j}(n)$. -/
theorem matrixSharpRateC2_le_matrixRateC2 {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_max : Fin r1} {i2_max : Fin r2}
    {j : Fin r2} {n : ℕ} (hd2 : 1 ≤ d2 n) (hα : α2 j ≤ α2 i2_max) :
    matrixSharpRateC2 d1 d2 T α1 α2 i1_max j n ≤
      matrixRateC2 d1 d2 T α1 α2 i1_max i2_max j n :=
  matrixSharpRateC1_le_matrixRateC1 hd2 hα

/-- Monotonicity in factor strength: $\tilde{c}_{1, i_{\max}}(n) \le \tilde{c}_{1,j}(n)$
whenever $d_1(n) \ge 1$ and $\alpha_{1,j} \le \alpha_{1, i_{\max}}$. -/
theorem matrixSharpRateC1_strongest_le {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_max : Fin r1} {i2_max : Fin r2}
    {j : Fin r1} {n : ℕ} (hd1 : 1 ≤ d1 n) (hα : α1 j ≤ α1 i1_max) :
    matrixSharpRateC1 d1 d2 T α1 α2 i2_max i1_max n ≤
      matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n := by
  rw [matrixSharpRateC1_def, matrixSharpRateC1_def]
  have hd1' : (1 : ℝ) ≤ (d1 n : ℝ) := by exact_mod_cast hd1
  have h1 : (d1 n : ℝ) ^ (- α1 i1_max / 2) ≤ (d1 n : ℝ) ^ (- α1 j / 2) :=
    Real.rpow_le_rpow_of_exponent_le hd1' (by linarith)
  have h2 : (d1 n : ℝ) ^ (- α1 i1_max) ≤ (d1 n : ℝ) ^ (- α1 j) :=
    Real.rpow_le_rpow_of_exponent_le hd1' (by linarith)
  gcongr

/-- Mode-2 monotonicity $\tilde{c}_{2, i_{\max}}(n) \le \tilde{c}_{2,j}(n)$. -/
theorem matrixSharpRateC2_strongest_le {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_max : Fin r1} {i2_max : Fin r2}
    {j : Fin r2} {n : ℕ} (hd2 : 1 ≤ d2 n) (hα : α2 j ≤ α2 i2_max) :
    matrixSharpRateC2 d1 d2 T α1 α2 i1_max i2_max n ≤
      matrixSharpRateC2 d1 d2 T α1 α2 i1_max j n :=
  matrixSharpRateC1_strongest_le hd2 hα

/-- When $\alpha_{2,1} = 1$, the matrix rate $c_{1,j}(n)$ matches the vector rate $c_j(n)$ with
effective sample size $d_2(n) T_n$, satisfying $c_{1,j}(n) \le c_j^{\mathrm{vec}}(d_1, d_2 T)$
and $c_j^{\mathrm{vec}}(d_1, d_2 T) \le \sqrt{2}\,c_{1,j}(n)$ (`main.tex` lines 642--646). -/
theorem matrixRateC1_equiv_vectorRateC_of_alpha2_eq_one {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_max : Fin r1} {i2_max : Fin r2}
    (j : Fin r1) (n : ℕ) (hα2 : α2 i2_max = 1) (hd2 : 0 < d2 n) (hT : 0 < T n) :
    matrixRateC1 d1 d2 T α1 α2 i1_max i2_max j n ≤
        vectorRateC d1 (fun m ↦ d2 m * T m) α1 i1_max j n ∧
      vectorRateC d1 (fun m ↦ d2 m * T m) α1 i1_max j n ≤
        Real.sqrt 2 * matrixRateC1 d1 d2 T α1 α2 i1_max i2_max j n := by
  have hd1_nn : (0 : ℝ) ≤ (d1 n : ℝ) := Nat.cast_nonneg _
  have hdt_pos : (0 : ℝ) < (d2 n : ℝ) * (T n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hd2) (Nat.cast_pos.mpr hT)
  let x : ℝ := (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))
  have hx_nn : 0 ≤ x := div_nonneg hd1_nn hdt_pos.le
  have h_rpow1 : (d1 n : ℝ) * ((d2 n * T n : ℕ) : ℝ) ^ (- (1 : ℝ)) = x := by
    rw [Nat.cast_mul, Real.rpow_neg_one, ← div_eq_mul_inv]
  have h_rpowsqrt : (d1 n : ℝ) ^ (1 / 2 : ℝ) * ((d2 n * T n : ℕ) : ℝ) ^ (- (1 / 2 : ℝ)) =
      Real.sqrt x := by
    rw [Nat.cast_mul, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, Real.sqrt_div hd1_nn]
  have hsqrt_le : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg x, Real.mul_self_sqrt hx_nn]
  have hle_sqrt2 : 1 + Real.sqrt x ≤ Real.sqrt 2 * Real.sqrt (1 + x) := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : (1 + Real.sqrt x) ^ 2 = 1 + x + 2 * Real.sqrt x := by
      rw [add_sq, Real.sq_sqrt hx_nn]; ring
    nlinarith [sq_nonneg (1 - Real.sqrt x), Real.sq_sqrt hx_nn]
  simp only [matrixRateC1_def, vectorRateC_def, hα2, sub_self, zero_div, Real.rpow_zero, mul_one,
    h_rpow1, h_rpowsqrt]
  change (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * Real.sqrt (1 + x) +
      (d1 n : ℝ) ^ (- α1 j) * (1 + x) ≤
      (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * (1 + Real.sqrt x) +
      (d1 n : ℝ) ^ (- α1 j) * (1 + x) ∧
    (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * (1 + Real.sqrt x) +
      (d1 n : ℝ) ^ (- α1 j) * (1 + x) ≤
      Real.sqrt 2 * ((d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * Real.sqrt (1 + x) +
      (d1 n : ℝ) ^ (- α1 j) * (1 + x))
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  constructor
  · gcongr
  · calc (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * (1 + Real.sqrt x) +
          (d1 n : ℝ) ^ (- α1 j) * (1 + x)
        ≤ (d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * (Real.sqrt 2 * Real.sqrt (1 + x)) +
            (d1 n : ℝ) ^ (- α1 j) * (Real.sqrt 2 * (1 + x)) := by
          gcongr
          exact le_mul_of_one_le_left (by linarith) hsqrt2_ge
      _ = Real.sqrt 2 * ((d1 n : ℝ) ^ (α1 i1_max / 2 - α1 j) * Real.sqrt (1 + x) +
            (d1 n : ℝ) ^ (- α1 j) * (1 + x)) := by ring

/-- When $\alpha_{2,1} = 1$ and $d_2(n) \ge 1$, the matrix rate improves on the vector rate
$c_j^{\mathrm{vec}}(d_1, T)$ (`main.tex` line 646). -/
theorem matrixRateC1_le_vectorRateC_of_alpha2_eq_one {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_max : Fin r1} {i2_max : Fin r2}
    (j : Fin r1) (n : ℕ) (hα2 : α2 i2_max = 1) (hd2 : 1 ≤ d2 n) (hT : 0 < T n) :
    matrixRateC1 d1 d2 T α1 α2 i1_max i2_max j n ≤
      vectorRateC d1 T α1 i1_max j n := by
  have hd2_ge : (1 : ℝ) ≤ (d2 n : ℝ) := by exact_mod_cast hd2
  have hd2_pos : (0 : ℝ) < (d2 n : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT
  have hd1_nn : (0 : ℝ) ≤ (d1 n : ℝ) := Nat.cast_nonneg _
  have hvec_mono : vectorRateC d1 (fun m ↦ d2 m * T m) α1 i1_max j n ≤
      vectorRateC d1 T α1 i1_max j n := by
    rw [vectorRateC_def, vectorRateC_def]
    have hdt_le : (T n : ℝ) ≤ ((d2 n * T n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact le_mul_of_one_le_left hT_pos.le hd2_ge
    have h1 : ((d2 n * T n : ℕ) : ℝ) ^ (- (1 : ℝ)) ≤ (T n : ℝ) ^ (- (1 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ hT_pos hdt_le
    have h2 : ((d2 n * T n : ℕ) : ℝ) ^ (- (1 / 2 : ℝ)) ≤ (T n : ℝ) ^ (- (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hT_pos hdt_le (by norm_num)
    gcongr
  exact (matrixRateC1_equiv_vectorRateC_of_alpha2_eq_one j n hα2 hd2 hT).1.trans hvec_mono

/-! ### Section 2: Matrix Assumptions `(M1)`, `(M3)`, `(M4)`, `(M5)` and Dimension Limits -/

/-- Matrix factor loading assumption `(M1)`: $d_{1,n}, d_{2,n} > 1$, ordered strengths
$0 < \alpha_{k,r_k} \le \dots \le \alpha_{k,1} \le 1$, orthonormal $\mathbf{Q}_{k,n}$, and
$\mathbf{A}_{k,n} = \mathbf{Q}_{k,n} \mathbf{D}_{k,n}^{1/2}$ with
$(\mathbf{D}_{k,n})_{jj} = C_{k,j} d_{k,n}^{\alpha_{k,j}}$. -/
structure MatrixAssumptionM1 {r1 r2 : ℕ} (d1 d2 : ℕ → ℕ)
    (α1 C1 : Fin r1 → ℝ) (α2 C2 : Fin r2 → ℝ)
    (A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ)
    (A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ) : Prop where
  /-- Mode-1 vector loading assumptions. -/
  mode1 : VectorAssumptionV1 d1 α1 C1 A1 Q1
  /-- Mode-2 vector loading assumptions. -/
  mode2 : VectorAssumptionV1 d2 α2 C2 A2 Q2

/-- Matrix noise covariance operator-norm assumption `(M3)` (`main.tex` line 586, with the
intended $1 / (d_{3-k} T)$ normalization). -/
def MatrixAssumptionM3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d1 d2 T : ℕ → ℕ)
    (E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ) : Prop :=
  IsBigOInProb μ
    (fun n ω ↦ ‖(1 / ((d2 n : ℝ) * (T n : ℝ))) •
      ∑ t : Fin (T n), E n ω t * (E n ω t)ᵀ‖)
    (fun n ↦ 1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) ∧
  IsBigOInProb μ
    (fun n ω ↦ ‖(1 / ((d1 n : ℝ) * (T n : ℝ))) •
      ∑ t : Fin (T n), (E n ω t)ᵀ * E n ω t‖)
    (fun n ↦ 1 + (d2 n : ℝ) / ((d1 n : ℝ) * (T n : ℝ)))

theorem matrixAssumptionM3_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d1 d2 T : ℕ → ℕ)
    (E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ) :
    MatrixAssumptionM3 μ d1 d2 T E =
      (IsBigOInProb μ
        (fun n ω ↦ ‖(1 / ((d2 n : ℝ) * (T n : ℝ))) •
          ∑ t : Fin (T n), E n ω t * (E n ω t)ᵀ‖)
        (fun n ↦ 1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) ∧
      IsBigOInProb μ
        (fun n ω ↦ ‖(1 / ((d1 n : ℝ) * (T n : ℝ))) •
          ∑ t : Fin (T n), (E n ω t)ᵀ * E n ω t‖)
        (fun n ↦ 1 + (d2 n : ℝ) / ((d1 n : ℝ) * (T n : ℝ)))) := by rfl

@[simp, grind =]
theorem matrixAssumptionM3_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d1 d2 T : ℕ → ℕ)
    (E : (n : ℕ) → Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ) :
    MatrixAssumptionM3 μ d1 d2 T E ↔
      IsBigOInProb μ
        (fun n ω ↦ ‖(1 / ((d2 n : ℝ) * (T n : ℝ))) •
          ∑ t : Fin (T n), E n ω t * (E n ω t)ᵀ‖)
        (fun n ↦ 1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) ∧
      IsBigOInProb μ
        (fun n ω ↦ ‖(1 / ((d1 n : ℝ) * (T n : ℝ))) •
          ∑ t : Fin (T n), (E n ω t)ᵀ * E n ω t‖)
        (fun n ↦ 1 + (d2 n : ℝ) / ((d1 n : ℝ) * (T n : ℝ))) := by rfl

/-- Mode-1/2 loading direction estimation accuracy assumption `(M4)` (`main.tex` lines 587--590):
$\|\hat{\mathbf{Q}}_{k,n} - \mathbf{Q}_{k,n}\| =
o_{\mathbb{P}}(d_{k,n}^{\alpha_{k,r_k} - \alpha_{k,1}})$ for $k = 1, 2$. -/
structure MatrixAssumptionM4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2) (d1 d2 : ℕ → ℕ)
    (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ)
    (Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ)
    (Q1_hat : (n : ℕ) → Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ)
    (Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ)
    (Q2_hat : (n : ℕ) → Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ) : Prop where
  /-- Mode-1 subspace estimation accuracy `(V4')`. -/
  mode1 : VectorAssumptionV4Prime μ hr1 d1 α1 Q1 Q1_hat
  /-- Mode-2 subspace estimation accuracy `(V4')`. -/
  mode2 : VectorAssumptionV4Prime μ hr2 d2 α2 Q2 Q2_hat

/-- Matrix parameter growth assumption `(M5)` (`main.tex` lines 591--597). -/
structure MatrixAssumptionM5 {r1 r2 : ℕ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (d1 d2 T : ℕ → ℕ) (α1 : Fin r1 → ℝ) (α2 : Fin r2 → ℝ) : Prop where
  /-- Sample size is strictly positive. -/
  hT_pos : ∀ n, 0 < T n
  /-- $\alpha_{1,r_1} \ge \alpha_{1,1} / 2$. -/
  hα1_half : α1 (vecStrongIdx hr1) / 2 ≤ α1 (vecWeakIdx hr1)
  /-- $\alpha_{2,r_2} \ge \alpha_{2,1} / 2$. -/
  hα2_half : α2 (vecStrongIdx hr2) / 2 ≤ α2 (vecWeakIdx hr2)
  /-- Strongest mode-1 factor has $\alpha_{1,1} \ge 1/2$. -/
  hα1_ge_half : (1 / 2 : ℝ) ≤ α1 (vecStrongIdx hr1)
  /-- Strongest mode-2 factor has $\alpha_{2,1} \ge 1/2$. -/
  hα2_ge_half : (1 / 2 : ℝ) ≤ α2 (vecStrongIdx hr2)
  /-- $d_1 / (d_2^{\alpha_{2,1}} T) \to 0$. -/
  hrate1 : Filter.Tendsto
    (fun n ↦ (d1 n : ℝ) / ((d2 n : ℝ) ^ (α2 (vecStrongIdx hr2)) * (T n : ℝ)))
    Filter.atTop (nhds 0)
  /-- $d_2 / (d_1^{\alpha_{1,1}} T) \to 0$. -/
  hrate2 : Filter.Tendsto
    (fun n ↦ (d2 n : ℝ) / ((d1 n : ℝ) ^ (α1 (vecStrongIdx hr1)) * (T n : ℝ)))
    Filter.atTop (nhds 0)
  /-- $d_1^{1 - \alpha_{1,1}} / d_2^{\alpha_{2,r_2}} \to 0$. -/
  hcross1 : Filter.Tendsto
    (fun n ↦ (d1 n : ℝ) ^ (1 - α1 (vecStrongIdx hr1)) / (d2 n : ℝ) ^ (α2 (vecWeakIdx hr2)))
    Filter.atTop (nhds 0)
  /-- $d_2^{1 - \alpha_{2,1}} / d_1^{\alpha_{1,r_1}} \to 0$. -/
  hcross2 : Filter.Tendsto
    (fun n ↦ (d2 n : ℝ) ^ (1 - α2 (vecStrongIdx hr2)) / (d1 n : ℝ) ^ (α1 (vecWeakIdx hr1)))
    Filter.atTop (nhds 0)

/-- Core parameter-growth deduction from `(M1)` and `(M5)`: $d_{1,n} \to \infty$,
$d_{2,n} \to \infty$, and $T_n \to \infty$. -/
theorem tendsto_dims_of_M1_M5_raw {d1 d2 T : ℕ → ℕ}
    {α1_max α1_min α2_max α2_min : ℝ}
    (hd1 : ∀ n, 1 ≤ d1 n) (hd2 : ∀ n, 1 ≤ d2 n) (hT : ∀ n, 0 < T n)
    (hα1_min : 0 < α1_min) (hα1_max : α1_max ≤ 1)
    (hα2_min : 0 < α2_min) (hα2_max : α2_max ≤ 1)
    (hrate1 : Filter.Tendsto (fun n ↦ (d1 n : ℝ) / ((d2 n : ℝ) ^ α2_max * (T n : ℝ)))
      Filter.atTop (nhds 0))
    (hrate2 : Filter.Tendsto (fun n ↦ (d2 n : ℝ) / ((d1 n : ℝ) ^ α1_max * (T n : ℝ)))
      Filter.atTop (nhds 0))
    (hcross1 : Filter.Tendsto (fun n ↦ (d1 n : ℝ) ^ (1 - α1_max) / (d2 n : ℝ) ^ α2_min)
      Filter.atTop (nhds 0))
    (hcross2 : Filter.Tendsto (fun n ↦ (d2 n : ℝ) ^ (1 - α2_max) / (d1 n : ℝ) ^ α1_min)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (d1 n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (d2 n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop := by
  have hd1_ge (n : ℕ) : (1 : ℝ) ≤ (d1 n : ℝ) := by exact_mod_cast hd1 n
  have hd2_ge (n : ℕ) : (1 : ℝ) ≤ (d2 n : ℝ) := by exact_mod_cast hd2 n
  have hinv_d2 : Filter.Tendsto (fun n ↦ (d2 n : ℝ) ^ (- α2_min)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) hcross1
    rw [Real.rpow_neg (by positivity), inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact Real.one_le_rpow (hd1_ge n) (by linarith)
  have hinv_d1 : Filter.Tendsto (fun n ↦ (d1 n : ℝ) ^ (- α1_min)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) hcross2
    rw [Real.rpow_neg (by positivity), inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact Real.one_le_rpow (hd2_ge n) (by linarith)
  have hd1_top : Filter.Tendsto (fun n ↦ (d1 n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hev := hinv_d1.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hM_pos (- α1_min)))
    refine hev.mono fun n hn ↦ (le_max_left B 1).trans ?_
    by_contra hlt
    push Not at hlt
    have : M ^ (- α1_min) ≤ (d1 n : ℝ) ^ (- α1_min) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hd1 n) hlt.le (by linarith)
    linarith
  have hd2_top : Filter.Tendsto (fun n ↦ (d2 n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hev := hinv_d2.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hM_pos (- α2_min)))
    refine hev.mono fun n hn ↦ (le_max_left B 1).trans ?_
    by_contra hlt
    push Not at hlt
    have : M ^ (- α2_min) ≤ (d2 n : ℝ) ^ (- α2_min) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hd2 n) hlt.le (by linarith)
    linarith
  have hinv_T2 : Filter.Tendsto (fun n ↦ (1 : ℝ) / (T n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have hprod := hrate1.mul hrate2
    rw [mul_zero] at hprod
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hprod
    have h1 : (1 : ℝ) ≤ (d1 n : ℝ) ^ (1 - α1_max) := Real.one_le_rpow (hd1_ge n) (by linarith)
    have h2 : (1 : ℝ) ≤ (d2 n : ℝ) ^ (1 - α2_max) := Real.one_le_rpow (hd2_ge n) (by linarith)
    have hT_pos' : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT n
    have h_eq : ((d1 n : ℝ) / ((d2 n : ℝ) ^ α2_max * (T n : ℝ))) *
          ((d2 n : ℝ) / ((d1 n : ℝ) ^ α1_max * (T n : ℝ))) =
        ((d1 n : ℝ) ^ (1 - α1_max) * (d2 n : ℝ) ^ (1 - α2_max)) / (T n : ℝ) ^ 2 := by
      have hd1_pos : (0 : ℝ) < (d1 n : ℝ) := by linarith [hd1_ge n]
      have hd2_pos : (0 : ℝ) < (d2 n : ℝ) := by linarith [hd2_ge n]
      rw [Real.rpow_sub hd1_pos, Real.rpow_sub hd2_pos, Real.rpow_one, Real.rpow_one]
      field_simp [hd1_pos.ne', hd2_pos.ne', hT_pos'.ne']
    rw [h_eq]
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le h1 h2) (sq_nonneg _)
  have hT_top : Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hev := hinv_T2.eventually (gt_mem_nhds (one_div_pos.mpr (sq_pos_of_pos hM_pos)))
    refine hev.mono fun n hn ↦ (le_max_left B 1).trans ?_
    by_contra hlt
    push Not at hlt
    have hT_pos' : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT n
    have hsq_le : (T n : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hT_pos'.le hlt.le 2
    have hinv_ge : 1 / M ^ 2 ≤ 1 / (T n : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hT_pos') hsq_le
    linarith
  exact ⟨hd1_top, hd2_top, hT_top⟩

/-- Dimension and sample size divergence under literal `MatrixAssumptionM1` and
`MatrixAssumptionM5`. -/
theorem tendsto_dims_of_M1_M5 {r1 r2 : ℕ} {hr1 : 0 < r1} {hr2 : 0 < r2}
    {d1 d2 T : ℕ → ℕ} {α1 C1 : Fin r1 → ℝ} {α2 C2 : Fin r2 → ℝ}
    {A1 Q1 : (n : ℕ) → Matrix (Fin (d1 n)) (Fin r1) ℝ}
    {A2 Q2 : (n : ℕ) → Matrix (Fin (d2 n)) (Fin r2) ℝ}
    (hM1 : MatrixAssumptionM1 d1 d2 α1 C1 α2 C2 A1 Q1 A2 Q2)
    (hM5 : MatrixAssumptionM5 hr1 hr2 d1 d2 T α1 α2) :
    Filter.Tendsto (fun n ↦ (d1 n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (d2 n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (T n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_dims_of_M1_M5_raw
    (fun n ↦ (hM1.mode1.hd_gt_one n).le) (fun n ↦ (hM1.mode2.hd_gt_one n).le) hM5.hT_pos
    (hM1.mode1.hα_pos _) (hM1.mode1.hα_le_one _)
    (hM1.mode2.hα_pos _) (hM1.mode2.hα_le_one _)
    hM5.hrate1 hM5.hrate2 hM5.hcross1 hM5.hcross2

/-- Under `(M1)` and `(M5)`, the sharp rate $\tilde{c}_{1,j}(n) \to 0$ unconditionally for every
$j \in [r_1]$ (even when the paper's `matrixRateC1` does not vanish). -/
theorem matrixSharpRateC1_tendsto_zero_raw {r1 r2 : ℕ} {d1 d2 T : ℕ → ℕ}
    {α1 : Fin r1 → ℝ} {α2 : Fin r2 → ℝ} {i1_min : Fin r1} {i2_max : Fin r2}
    (hd1 : ∀ n, 1 ≤ d1 n) (hd2 : ∀ n, 1 ≤ d2 n) (hT : ∀ n, 0 < T n)
    (j : Fin r1) (hα1_pos : 0 < α1 j) (hα1_min : α1 i1_min ≤ α1 j)
    (hrate1 : Filter.Tendsto (fun n ↦ (d1 n : ℝ) / ((d2 n : ℝ) ^ (α2 i2_max) * (T n : ℝ)))
      Filter.atTop (nhds 0))
    (hcross2 : Filter.Tendsto (fun n ↦ (d2 n : ℝ) ^ (1 - α2 i2_max) / (d1 n : ℝ) ^ (α1 i1_min))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n)
      Filter.atTop (nhds 0) := by
  let U (n : ℕ) : ℝ := (d1 n : ℝ) ^ (- α1 j) * (d2 n : ℝ) ^ (1 - α2 i2_max) *
    (1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ)))
  have hU_eq (n : ℕ) : U n =
      (d2 n : ℝ) ^ (1 - α2 i2_max) / (d1 n : ℝ) ^ (α1 j) +
        (d1 n : ℝ) ^ (1 - α1 j) / ((d2 n : ℝ) ^ (α2 i2_max) * (T n : ℝ)) := by
    have hd1_pos : (0 : ℝ) < (d1 n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (hd1 n)
    have hd2_pos : (0 : ℝ) < (d2 n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (hd2 n)
    have hT_pos' : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT n
    have h1 : (d1 n : ℝ) ^ (- α1 j) = ((d1 n : ℝ) ^ (α1 j))⁻¹ := Real.rpow_neg hd1_pos.le _
    have h2 : (d1 n : ℝ) ^ (- α1 j) * (d1 n : ℝ) = (d1 n : ℝ) ^ (1 - α1 j) := by
      rw [Real.rpow_sub hd1_pos, Real.rpow_one, Real.rpow_neg hd1_pos.le]; ring
    have h3 : (d2 n : ℝ) ^ (1 - α2 i2_max) / (d2 n : ℝ) = ((d2 n : ℝ) ^ (α2 i2_max))⁻¹ := by
      rw [Real.rpow_sub hd2_pos, Real.rpow_one]; field_simp [hd2_pos.ne']
    dsimp [U]; rw [mul_add, mul_one]
    congr 1
    · rw [h1]; ring
    · rw [show (d1 n : ℝ) ^ (- α1 j) * (d2 n : ℝ) ^ (1 - α2 i2_max) *
          ((d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ))) =
          ((d1 n : ℝ) ^ (- α1 j) * (d1 n : ℝ)) *
            ((d2 n : ℝ) ^ (1 - α2 i2_max) / (d2 n : ℝ)) / (T n : ℝ) by ring, h2, h3]
      ring
  have hU_le (n : ℕ) : U n ≤
      (d2 n : ℝ) ^ (1 - α2 i2_max) / (d1 n : ℝ) ^ (α1 i1_min) +
        (d1 n : ℝ) / ((d2 n : ℝ) ^ (α2 i2_max) * (T n : ℝ)) := by
    rw [hU_eq]
    have hd1_ge : (1 : ℝ) ≤ (d1 n : ℝ) := by exact_mod_cast hd1 n
    have hd1_pos : (0 : ℝ) < (d1 n : ℝ) := by linarith
    have h_a : (d2 n : ℝ) ^ (1 - α2 i2_max) / (d1 n : ℝ) ^ (α1 j) ≤
        (d2 n : ℝ) ^ (1 - α2 i2_max) / (d1 n : ℝ) ^ (α1 i1_min) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_pos_of_pos hd1_pos _) (Real.rpow_le_rpow_of_exponent_le hd1_ge hα1_min)
    have h_b : (d1 n : ℝ) ^ (1 - α1 j) / ((d2 n : ℝ) ^ (α2 i2_max) * (T n : ℝ)) ≤
        (d1 n : ℝ) / ((d2 n : ℝ) ^ (α2 i2_max) * (T n : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc (d1 n : ℝ) ^ (1 - α1 j) ≤ (d1 n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd1_ge (by linarith)
        _ = (d1 n : ℝ) := Real.rpow_one _
    exact add_le_add h_a h_b
  have hU_to_zero : Filter.Tendsto U Filter.atTop (nhds 0) :=
    squeeze_zero (fun n ↦ by dsimp [U]; positivity) hU_le (by simpa using hcross2.add hrate1)
  have hsqrt_to_zero : Filter.Tendsto (fun n ↦ Real.sqrt (U n)) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hU_to_zero
    rwa [Real.sqrt_zero] at h
  have hC_eq (n : ℕ) : matrixSharpRateC1 d1 d2 T α1 α2 i2_max j n = Real.sqrt (U n) + U n := by
    rw [matrixSharpRateC1_def]; dsimp [U]
    congr 1
    have hd1_nn : (0 : ℝ) ≤ (d1 n : ℝ) := Nat.cast_nonneg _
    have hd2_nn : (0 : ℝ) ≤ (d2 n : ℝ) := Nat.cast_nonneg _
    have h1 : Real.sqrt ((d1 n : ℝ) ^ (- α1 j)) = (d1 n : ℝ) ^ (- α1 j / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd1_nn]; congr 1; ring
    have h2 : Real.sqrt ((d2 n : ℝ) ^ (1 - α2 i2_max)) = (d2 n : ℝ) ^ ((1 - α2 i2_max) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd2_nn]; congr 1; ring
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h1, h2]
  simp_rw [hC_eq]
  simpa using hsqrt_to_zero.add hU_to_zero

/-- Mode-1/2 noise domination rate used in Lemma 1:
$(d_2 + d_1 / T) / (d_1^{\alpha_{1,1}} d_2^{\alpha_{2,1}}) \to 0$ under `(M1)` and `(M5)`. -/
theorem matrix_noise_ratio_tendsto_zero_raw {d1 d2 T : ℕ → ℕ}
    {α1_max α1_min α2_max : ℝ}
    (hd1 : ∀ n, 1 ≤ d1 n) (hd2 : ∀ n, 1 ≤ d2 n) (hT : ∀ n, 0 < T n)
    (hα1_min : α1_min ≤ α1_max) (hα1_nn : 0 ≤ α1_max)
    (hrate1 : Filter.Tendsto (fun n ↦ (d1 n : ℝ) / ((d2 n : ℝ) ^ α2_max * (T n : ℝ)))
      Filter.atTop (nhds 0))
    (hcross2 : Filter.Tendsto (fun n ↦ (d2 n : ℝ) ^ (1 - α2_max) / (d1 n : ℝ) ^ α1_min)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ ((d2 n : ℝ) + (d1 n : ℝ) / (T n : ℝ)) /
        ((d1 n : ℝ) ^ α1_max * (d2 n : ℝ) ^ α2_max))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (by simpa using hcross2.add hrate1)
  have hd1_ge : (1 : ℝ) ≤ (d1 n : ℝ) := by exact_mod_cast hd1 n
  have hd1_pos : (0 : ℝ) < (d1 n : ℝ) := by linarith
  have hd2_pos : (0 : ℝ) < (d2 n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (hd2 n)
  have hT_pos' : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT n
  have ha : (d2 n : ℝ) / ((d1 n : ℝ) ^ α1_max * (d2 n : ℝ) ^ α2_max) ≤
      (d2 n : ℝ) ^ (1 - α2_max) / (d1 n : ℝ) ^ α1_min := by
    have h_eq : (d2 n : ℝ) / ((d1 n : ℝ) ^ α1_max * (d2 n : ℝ) ^ α2_max) =
        (d2 n : ℝ) ^ (1 - α2_max) / (d1 n : ℝ) ^ α1_max := by
      rw [Real.rpow_sub hd2_pos, Real.rpow_one]; field_simp [hd2_pos.ne']
    rw [h_eq]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hd2_pos.le _)
      (Real.rpow_pos_of_pos hd1_pos _) (Real.rpow_le_rpow_of_exponent_le hd1_ge hα1_min)
  have hb : ((d1 n : ℝ) / (T n : ℝ)) / ((d1 n : ℝ) ^ α1_max * (d2 n : ℝ) ^ α2_max) ≤
      (d1 n : ℝ) / ((d2 n : ℝ) ^ α2_max * (T n : ℝ)) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hd1_pos.le (by positivity) ?_
    calc (d2 n : ℝ) ^ α2_max * (T n : ℝ)
        = 1 * ((d2 n : ℝ) ^ α2_max * (T n : ℝ)) := (one_mul _).symm
      _ ≤ (d1 n : ℝ) ^ α1_max * ((d2 n : ℝ) ^ α2_max * (T n : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.one_le_rpow hd1_ge hα1_nn) (by positivity)
      _ = (T n : ℝ) * ((d1 n : ℝ) ^ α1_max * (d2 n : ℝ) ^ α2_max) := by ring
  rw [add_div]
  exact add_le_add ha hb

/-! ### Section 3: Matrix Factor Model Sequence Bundle and Mode-Swap Duality -/

/-- Sequence of matrix time series factor models encoding standing Assumptions `(M1)`, `(M2)`,
and `(M3)`. -/
structure MatrixFactorModelSeq (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (r1 r2 : ℕ) where
  /-- Mode-1 dimension sequence $d_{1,n}$. -/
  d1 : ℕ → ℕ
  /-- Mode-2 dimension sequence $d_{2,n}$. -/
  d2 : ℕ → ℕ
  /-- Sample size sequence $T_n$. -/
  T : ℕ → ℕ
  /-- Factor rank positivity $r_1 > 0$. -/
  hr1_pos : 0 < r1
  /-- Factor rank positivity $r_2 > 0$. -/
  hr2_pos : 0 < r2
  /-- Standing assumption $d_{1,n} > 1$. -/
  hd1_gt_one : ∀ n, 1 < d1 n
  /-- Standing assumption $d_{2,n} > 1$. -/
  hd2_gt_one : ∀ n, 1 < d2 n
  /-- Standing assumption $T_n > 0$. -/
  hT_pos : ∀ n, 0 < T n
  /-- Mode-1 factor strengths $\alpha_{1,j} \in (0, 1]$. -/
  α1 : Fin r1 → ℝ
  /-- Mode-2 factor strengths $\alpha_{2,i} \in (0, 1]$. -/
  α2 : Fin r2 → ℝ
  /-- Index of the strongest mode-1 factor. -/
  i1_max : Fin r1
  /-- Index of the weakest mode-1 factor. -/
  i1_min : Fin r1
  /-- Index of the strongest mode-2 factor. -/
  i2_max : Fin r2
  /-- Index of the weakest mode-2 factor. -/
  i2_min : Fin r2
  /-- Positivity $\alpha_{1,j} > 0$. -/
  hα1_pos : ∀ j, 0 < α1 j
  /-- Upper bound $\alpha_{1,j} \le 1$. -/
  hα1_le_one : ∀ j, α1 j ≤ 1
  /-- Weakest mode-1 extremality $\alpha_{1,i_{\min}} \le \alpha_{1,j}$. -/
  hα1_min : ∀ j, α1 i1_min ≤ α1 j
  /-- Strongest mode-1 extremality $\alpha_{1,j} \le \alpha_{1,i_{\max}}$. -/
  hα1_max : ∀ j, α1 j ≤ α1 i1_max
  /-- Positivity $\alpha_{2,i} > 0$. -/
  hα2_pos : ∀ i, 0 < α2 i
  /-- Upper bound $\alpha_{2,i} \le 1$. -/
  hα2_le_one : ∀ i, α2 i ≤ 1
  /-- Weakest mode-2 extremality $\alpha_{2,i_{\min}} \le \alpha_{2,i}$. -/
  hα2_min : ∀ i, α2 i2_min ≤ α2 i
  /-- Strongest mode-2 extremality $\alpha_{2,i} \le \alpha_{2,i_{\max}}$. -/
  hα2_max : ∀ i, α2 i ≤ α2 i2_max
  /-- Mode-1 scaling constants $C_{1,j} > 0$. -/
  C1_const : Fin r1 → ℝ
  /-- Mode-2 scaling constants $C_{2,i} > 0$. -/
  C2_const : Fin r2 → ℝ
  /-- Strict positivity $C_{1,j} > 0$. -/
  hC1_pos : ∀ j, 0 < C1_const j
  /-- Strict positivity $C_{2,i} > 0$. -/
  hC2_pos : ∀ i, 0 < C2_const i
  /-- True mode-1 orthonormal loading matrices $\mathbf{Q}_{1,n}$. -/
  Q1 : ∀ n, Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ
  /-- Estimated mode-1 orthonormal loading matrices $\hat{\mathbf{Q}}_{1,n}$. -/
  Q1_hat : ∀ n, Ω → Matrix (Fin (d1 n)) (Fin r1) ℝ
  /-- True mode-2 orthonormal loading matrices $\mathbf{Q}_{2,n}$. -/
  Q2 : ∀ n, Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ
  /-- Estimated mode-2 orthonormal loading matrices $\hat{\mathbf{Q}}_{2,n}$. -/
  Q2_hat : ∀ n, Ω → Matrix (Fin (d2 n)) (Fin r2) ℝ
  /-- Factor matrix time series $\mathbf{F}_{n,t} \in \mathbb{R}^{r_1 \times r_2}$. -/
  F : ∀ n, Ω → Fin (T n) → Matrix (Fin r1) (Fin r2) ℝ
  /-- Noise matrix time series $\mathbf{E}_{n,t} \in \mathbb{R}^{d_{1,n} \times d_{2,n}}$. -/
  E : ∀ n, Ω → Fin (T n) → Matrix (Fin (d1 n)) (Fin (d2 n)) ℝ
  /-- Orthonormal columns $\mathbf{Q}_{1,n}^\top \mathbf{Q}_{1,n} = \mathbf{I}_{r_1}$. -/
  hQ1_orth : ∀ n ω, (Q1 n ω)ᵀ * (Q1 n ω) = 1
  /-- Orthonormal columns
  $\hat{\mathbf{Q}}_{1,n}^\top \hat{\mathbf{Q}}_{1,n} = \mathbf{I}_{r_1}$. -/
  hQ1_hat_orth : ∀ n ω, (Q1_hat n ω)ᵀ * (Q1_hat n ω) = 1
  /-- Orthonormal columns $\mathbf{Q}_{2,n}^\top \mathbf{Q}_{2,n} = \mathbf{I}_{r_2}$. -/
  hQ2_orth : ∀ n ω, (Q2 n ω)ᵀ * (Q2 n ω) = 1
  /-- Orthonormal columns
  $\hat{\mathbf{Q}}_{2,n}^\top \hat{\mathbf{Q}}_{2,n} = \mathbf{I}_{r_2}$. -/
  hQ2_hat_orth : ∀ n ω, (Q2_hat n ω)ᵀ * (Q2_hat n ω) = 1
  /-- Weighted mode-1 factor Gram operator-norm bound:
  $\|T_n^{-1} \sum_{t=1}^{T_n} \mathbf{F}_{n,t} \mathbf{D}_{2,n} \mathbf{F}_{n,t}^\top\| =
  O_{\mathbb{P}}(d_{2,n}^{\alpha_{2,1}})$. -/
  hFD2F_opNorm : IsBigOInProb μ
    (fun n ω ↦ ‖(1 / (T n : ℝ)) • ∑ t : Fin (T n),
      F n ω t * Matrix.diagonal (fun i ↦ C2_const i * (d2 n : ℝ) ^ (α2 i)) * (F n ω t)ᵀ‖)
    (fun n ↦ (d2 n : ℝ) ^ (α2 i2_max))
  /-- Weighted mode-2 factor Gram operator-norm bound:
  $\|T_n^{-1} \sum_{t=1}^{T_n} \mathbf{F}_{n,t}^\top \mathbf{D}_{1,n} \mathbf{F}_{n,t}\| =
  O_{\mathbb{P}}(d_{1,n}^{\alpha_{1,1}})$. -/
  hFD1F_opNorm : IsBigOInProb μ
    (fun n ω ↦ ‖(1 / (T n : ℝ)) • ∑ t : Fin (T n),
      (F n ω t)ᵀ * Matrix.diagonal (fun j ↦ C1_const j * (d1 n : ℝ) ^ (α1 j)) * F n ω t‖)
    (fun n ↦ (d1 n : ℝ) ^ (α1 i1_max))
  /-- Unconditional coordinatewise sample second-moment consistency from `(M2)`:
  $T_n^{-1} \sum_{t=1}^{T_n} f_{t,j,i}^2 - 1 = o_{\mathbb{P}}(1)$. -/
  hF_sq_little : ∀ (j : Fin r1) (i : Fin r2), IsLittleOInProb μ
    (fun n ω ↦ ((1 / (T n : ℝ)) * ∑ t : Fin (T n), (F n ω t j i) ^ 2) - 1) (fun _ ↦ 1)
  /-- Mode-1 noise covariance operator-norm bound `(M3)`. -/
  hE1_opNorm : IsBigOInProb μ
    (fun n ω ↦ ‖(1 / ((d2 n : ℝ) * (T n : ℝ))) •
      ∑ t : Fin (T n), E n ω t * (E n ω t)ᵀ‖)
    (fun n ↦ 1 + (d1 n : ℝ) / ((d2 n : ℝ) * (T n : ℝ)))
  /-- Mode-2 noise covariance operator-norm bound `(M3)`. -/
  hE2_opNorm : IsBigOInProb μ
    (fun n ω ↦ ‖(1 / ((d1 n : ℝ) * (T n : ℝ))) •
      ∑ t : Fin (T n), (E n ω t)ᵀ * E n ω t‖)
    (fun n ↦ 1 + (d2 n : ℝ) / ((d1 n : ℝ) * (T n : ℝ)))

variable {Ω : Type*} [MeasurableSpace Ω]

namespace MatrixFactorModelSeq

variable {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2)

/-- Mode-1 diagonal entry $C_{1,j} d_{1,n}^{\alpha_{1,j}}$ of $\mathbf{D}_{1,n}$. -/
@[expose] noncomputable def dDiag1 (n : ℕ) (j : Fin r1) : ℝ :=
  M.C1_const j * (M.d1 n : ℝ) ^ (M.α1 j)

/-- Mode-2 diagonal entry $C_{2,i} d_{2,n}^{\alpha_{2,i}}$ of $\mathbf{D}_{2,n}$. -/
@[expose] noncomputable def dDiag2 (n : ℕ) (i : Fin r2) : ℝ :=
  M.C2_const i * (M.d2 n : ℝ) ^ (M.α2 i)

/-- Mode-1 total signal trace $g_1(n) = \mathrm{tr}(\mathbf{D}_{1,n})$. -/
noncomputable def g1 (n : ℕ) : ℝ := ∑ j : Fin r1, M.dDiag1 n j

/-- Mode-2 total signal trace $g_2(n) = \mathrm{tr}(\mathbf{D}_{2,n})$. -/
noncomputable def g2 (n : ℕ) : ℝ := ∑ i : Fin r2, M.dDiag2 n i

theorem dDiag1_def (n : ℕ) (j : Fin r1) :
    M.dDiag1 n j = M.C1_const j * (M.d1 n : ℝ) ^ (M.α1 j) := by rfl

theorem dDiag2_def (n : ℕ) (i : Fin r2) :
    M.dDiag2 n i = M.C2_const i * (M.d2 n : ℝ) ^ (M.α2 i) := by rfl

theorem g1_def (n : ℕ) : M.g1 n = ∑ j : Fin r1, M.dDiag1 n j := by rfl
theorem g2_def (n : ℕ) : M.g2 n = ∑ i : Fin r2, M.dDiag2 n i := by rfl

theorem dDiag1_pos (n : ℕ) (j : Fin r1) : 0 < M.dDiag1 n j := by
  rw [dDiag1_def]
  have hd : (0 : ℝ) < (M.d1 n : ℝ) := by exact_mod_cast zero_lt_one.trans (M.hd1_gt_one n)
  exact mul_pos (M.hC1_pos j) (Real.rpow_pos_of_pos hd _)

theorem dDiag2_pos (n : ℕ) (i : Fin r2) : 0 < M.dDiag2 n i := by
  rw [dDiag2_def]
  have hd : (0 : ℝ) < (M.d2 n : ℝ) := by exact_mod_cast zero_lt_one.trans (M.hd2_gt_one n)
  exact mul_pos (M.hC2_pos i) (Real.rpow_pos_of_pos hd _)

theorem dDiag1_nonneg (n : ℕ) (j : Fin r1) : 0 ≤ M.dDiag1 n j := (M.dDiag1_pos n j).le
theorem dDiag2_nonneg (n : ℕ) (i : Fin r2) : 0 ≤ M.dDiag2 n i := (M.dDiag2_pos n i).le

theorem trace_diagonal_dDiag1 (n : ℕ) : (Matrix.diagonal (M.dDiag1 n)).trace = M.g1 n := by
  rw [Matrix.trace_diagonal, g1_def]

theorem trace_diagonal_dDiag2 (n : ℕ) : (Matrix.diagonal (M.dDiag2 n)).trace = M.g2 n := by
  rw [Matrix.trace_diagonal, g2_def]

theorem g1_pos (n : ℕ) : 0 < M.g1 n := by
  rw [g1_def]
  exact Finset.sum_pos (fun j _ ↦ M.dDiag1_pos n j)
    ⟨M.i1_max, Finset.mem_univ _⟩

theorem g2_pos (n : ℕ) : 0 < M.g2 n := by
  rw [g2_def]
  exact Finset.sum_pos (fun i _ ↦ M.dDiag2_pos n i)
    ⟨M.i2_max, Finset.mem_univ _⟩

theorem C2_max_pow_le_g2 (n : ℕ) :
    M.C2_const M.i2_max * (M.d2 n : ℝ) ^ (M.α2 M.i2_max) ≤ M.g2 n := by
  rw [g2_def, ← dDiag2_def]
  exact Finset.single_le_sum (fun i _ ↦ M.dDiag2_nonneg n i) (Finset.mem_univ M.i2_max)

theorem g1_le_sum_C1_mul_pow (n : ℕ) :
    M.g1 n ≤ (∑ j : Fin r1, M.C1_const j) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) := by
  rw [g1_def]
  have hd1 : (1 : ℝ) ≤ (M.d1 n : ℝ) := by exact_mod_cast (M.hd1_gt_one n).le
  calc ∑ j : Fin r1, M.dDiag1 n j
      ≤ ∑ j : Fin r1, M.C1_const j * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [dDiag1_def]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hd1 (M.hα1_max j)) (M.hC1_pos j).le
    _ = (∑ j : Fin r1, M.C1_const j) * (M.d1 n : ℝ) ^ (M.α1 M.i1_max) :=
        (Finset.sum_mul _ _ _).symm

theorem g2_le_sum_C2_mul_pow (n : ℕ) :
    M.g2 n ≤ (∑ i : Fin r2, M.C2_const i) * (M.d2 n : ℝ) ^ (M.α2 M.i2_max) := by
  rw [g2_def]
  have hd2 : (1 : ℝ) ≤ (M.d2 n : ℝ) := by exact_mod_cast (M.hd2_gt_one n).le
  calc ∑ i : Fin r2, M.dDiag2 n i
      ≤ ∑ i : Fin r2, M.C2_const i * (M.d2 n : ℝ) ^ (M.α2 M.i2_max) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [dDiag2_def]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hd2 (M.hα2_max i)) (M.hC2_pos i).le
    _ = (∑ i : Fin r2, M.C2_const i) * (M.d2 n : ℝ) ^ (M.α2 M.i2_max) :=
        (Finset.sum_mul _ _ _).symm

/-- Mode-1 loading matrix $\mathbf{A}_{1,n} = \mathbf{Q}_{1,n} \mathbf{D}_{1,n}^{1/2}$. -/
noncomputable def loadingA1 (n : ℕ) (ω : Ω) : Matrix (Fin (M.d1 n)) (Fin r1) ℝ :=
  M.Q1 n ω * diagSqrt (M.dDiag1 n)

/-- Mode-2 loading matrix $\mathbf{A}_{2,n} = \mathbf{Q}_{2,n} \mathbf{D}_{2,n}^{1/2}$. -/
noncomputable def loadingA2 (n : ℕ) (ω : Ω) : Matrix (Fin (M.d2 n)) (Fin r2) ℝ :=
  M.Q2 n ω * diagSqrt (M.dDiag2 n)

/-- Observation matrix $\mathbf{X}_{n,t} = \mathbf{A}_{1,n} \mathbf{F}_{n,t} \mathbf{A}_{2,n}^\top
+ \mathbf{E}_{n,t}$ at time $t$. -/
noncomputable def obsX (n : ℕ) (ω : Ω) (t : Fin (M.T n)) :
    Matrix (Fin (M.d1 n)) (Fin (M.d2 n)) ℝ :=
  matrixObsAt (M.loadingA1 n ω) (M.loadingA2 n ω) (M.F n ω t) (M.E n ω t)

/-- Mode-1 projected sample covariance matrix $\hat{\mathbf{S}}_{1,n}$. -/
noncomputable def projS1 (n : ℕ) (ω : Ω) : Matrix (Fin r1) (Fin r1) ℝ :=
  matrixProjectedCov1 (M.Q1_hat n ω) (M.obsX n ω)

/-- Mode-2 projected sample covariance matrix $\hat{\mathbf{S}}_{2,n}$. -/
noncomputable def projS2 (n : ℕ) (ω : Ω) : Matrix (Fin r2) (Fin r2) ℝ :=
  matrixProjectedCov2 (M.Q2_hat n ω) (M.obsX n ω)

/-- Estimated mode-1 total signal trace $\hat{g}_{1,n}$. -/
noncomputable def g1Hat (n : ℕ) (ω : Ω) : ℝ :=
  matrixTraceEst1 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω)

/-- Estimated mode-2 total signal trace $\hat{g}_{2,n}$. -/
noncomputable def g2Hat (n : ℕ) (ω : Ω) : ℝ :=
  matrixTraceEst2 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω)

/-- Estimated mode-1 factor strength $\hat{\alpha}_{1,j}(n)$. -/
noncomputable def estAlpha1 (n : ℕ) (ω : Ω) (j : Fin r1) : ℝ :=
  matrixEstStrength1 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω) j

/-- Estimated mode-2 factor strength $\hat{\alpha}_{2,i}(n)$. -/
noncomputable def estAlpha2 (n : ℕ) (ω : Ω) (i : Fin r2) : ℝ :=
  matrixEstStrength2 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω) i

theorem loadingA1_def (n : ℕ) (ω : Ω) :
    M.loadingA1 n ω = M.Q1 n ω * diagSqrt (M.dDiag1 n) := by rfl

theorem loadingA2_def (n : ℕ) (ω : Ω) :
    M.loadingA2 n ω = M.Q2 n ω * diagSqrt (M.dDiag2 n) := by rfl

theorem obsX_def (n : ℕ) (ω : Ω) (t : Fin (M.T n)) :
    M.obsX n ω t = matrixObsAt (M.loadingA1 n ω) (M.loadingA2 n ω) (M.F n ω t) (M.E n ω t) := by
  rfl

theorem projS1_def (n : ℕ) (ω : Ω) :
    M.projS1 n ω = matrixProjectedCov1 (M.Q1_hat n ω) (M.obsX n ω) := by rfl

theorem projS2_def (n : ℕ) (ω : Ω) :
    M.projS2 n ω = matrixProjectedCov2 (M.Q2_hat n ω) (M.obsX n ω) := by rfl

theorem g1Hat_def (n : ℕ) (ω : Ω) :
    M.g1Hat n ω = matrixTraceEst1 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω) := by rfl

theorem g2Hat_def (n : ℕ) (ω : Ω) :
    M.g2Hat n ω = matrixTraceEst2 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω) := by rfl

theorem estAlpha1_def (n : ℕ) (ω : Ω) (j : Fin r1) :
    M.estAlpha1 n ω j =
      matrixEstStrength1 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω) j := by rfl

theorem estAlpha2_def (n : ℕ) (ω : Ω) (i : Fin r2) :
    M.estAlpha2 n ω i =
      matrixEstStrength2 r1 (M.d1 n) r2 (M.d2 n) (M.projS1 n ω) (M.projS2 n ω) i := by rfl

/-- Mode-swap dual `MatrixFactorModelSeq` exchanging modes $1 \leftrightarrow 2$ by transposing
$\mathbf{F}_{n,t}$ and $\mathbf{E}_{n,t}$. -/
@[expose] def swap : MatrixFactorModelSeq Ω μ r2 r1 where
  d1 := M.d2
  d2 := M.d1
  T := M.T
  hr1_pos := M.hr2_pos
  hr2_pos := M.hr1_pos
  hd1_gt_one := M.hd2_gt_one
  hd2_gt_one := M.hd1_gt_one
  hT_pos := M.hT_pos
  α1 := M.α2
  α2 := M.α1
  i1_max := M.i2_max
  i1_min := M.i2_min
  i2_max := M.i1_max
  i2_min := M.i1_min
  hα1_pos := M.hα2_pos
  hα1_le_one := M.hα2_le_one
  hα1_min := M.hα2_min
  hα1_max := M.hα2_max
  hα2_pos := M.hα1_pos
  hα2_le_one := M.hα1_le_one
  hα2_min := M.hα1_min
  hα2_max := M.hα1_max
  C1_const := M.C2_const
  C2_const := M.C1_const
  hC1_pos := M.hC2_pos
  hC2_pos := M.hC1_pos
  Q1 := M.Q2
  Q1_hat := M.Q2_hat
  Q2 := M.Q1
  Q2_hat := M.Q1_hat
  F := fun n ω t ↦ (M.F n ω t)ᵀ
  E := fun n ω t ↦ (M.E n ω t)ᵀ
  hQ1_orth := M.hQ2_orth
  hQ1_hat_orth := M.hQ2_hat_orth
  hQ2_orth := M.hQ1_orth
  hQ2_hat_orth := M.hQ1_hat_orth
  hFD2F_opNorm := by simpa only [Matrix.transpose_transpose] using M.hFD1F_opNorm
  hFD1F_opNorm := by simpa only [Matrix.transpose_transpose] using M.hFD2F_opNorm
  hF_sq_little := fun i j ↦ by
    simpa only [Matrix.transpose_apply] using M.hF_sq_little j i
  hE1_opNorm := by simpa only [Matrix.transpose_transpose] using M.hE2_opNorm
  hE2_opNorm := by simpa only [Matrix.transpose_transpose] using M.hE1_opNorm

@[simp] theorem swap_dDiag1 (n : ℕ) (i : Fin r2) : M.swap.dDiag1 n i = M.dDiag2 n i := by
  rw [dDiag1_def, dDiag2_def]; rfl

@[simp] theorem swap_dDiag2 (n : ℕ) (j : Fin r1) : M.swap.dDiag2 n j = M.dDiag1 n j := by
  rw [dDiag2_def, dDiag1_def]; rfl

@[simp] theorem swap_g1 (n : ℕ) : M.swap.g1 n = M.g2 n := by
  simp only [g1_def, g2_def, swap_dDiag1]

@[simp] theorem swap_g2 (n : ℕ) : M.swap.g2 n = M.g1 n := by
  simp only [g2_def, g1_def, swap_dDiag2]

@[simp] theorem swap_loadingA1 (n : ℕ) (ω : Ω) :
    M.swap.loadingA1 n ω = M.loadingA2 n ω := by
  rw [loadingA1_def, loadingA2_def]
  change M.Q2 n ω * diagSqrt (M.swap.dDiag1 n) = M.Q2 n ω * diagSqrt (M.dDiag2 n)
  congr 2

@[simp] theorem swap_loadingA2 (n : ℕ) (ω : Ω) :
    M.swap.loadingA2 n ω = M.loadingA1 n ω := by
  rw [loadingA2_def, loadingA1_def]
  change M.Q1 n ω * diagSqrt (M.swap.dDiag2 n) = M.Q1 n ω * diagSqrt (M.dDiag1 n)
  congr 2

@[simp]
theorem swap_obsX (n : ℕ) (ω : Ω) (t : Fin (M.T n)) :
    M.swap.obsX n ω t = (M.obsX n ω t)ᵀ := by
  change matrixObsAt (M.swap.loadingA1 n ω) (M.swap.loadingA2 n ω)
    (M.swap.F n ω t) (M.swap.E n ω t) =
    (matrixObsAt (M.loadingA1 n ω) (M.loadingA2 n ω) (M.F n ω t) (M.E n ω t))ᵀ
  rw [swap_loadingA1, swap_loadingA2, matrixObsAt_transpose]; rfl

@[simp]
theorem swap_projS1 (n : ℕ) (ω : Ω) : M.swap.projS1 n ω = M.projS2 n ω := by
  rw [projS1_def, projS2_def, matrixProjectedCov2_eq_mode1_transpose]
  congr 1; ext t : 1
  exact M.swap_obsX n ω (Fin.cast rfl t)

@[simp]
theorem swap_projS2 (n : ℕ) (ω : Ω) : M.swap.projS2 n ω = M.projS1 n ω := by
  rw [projS2_def, projS1_def, matrixProjectedCov2_eq_mode1_transpose]
  congr 1; ext t : 1
  let t' : Fin (M.T n) := ⟨t.1, t.2⟩
  have h := M.swap_obsX n ω t'
  change (M.swap.obsX n ω t')ᵀ = M.obsX n ω t'
  rw [h]; ext i j; rfl

@[simp]
theorem swap_g1Hat (n : ℕ) (ω : Ω) : M.swap.g1Hat n ω = M.g2Hat n ω := by
  rw [g1Hat_def, g2Hat_def, swap_projS1, swap_projS2, matrixTraceEst2_eq_mode1_swap]; rfl

@[simp]
theorem swap_g2Hat (n : ℕ) (ω : Ω) : M.swap.g2Hat n ω = M.g1Hat n ω := by
  rw [g2Hat_def, g1Hat_def, swap_projS1, swap_projS2, matrixTraceEst2_eq_mode1_swap]; rfl

@[simp]
theorem swap_estAlpha1 (n : ℕ) (ω : Ω) (i : Fin r2) :
    M.swap.estAlpha1 n ω i = M.estAlpha2 n ω i := by
  rw [estAlpha1_def, estAlpha2_def, matrixEstStrength1_def, matrixEstStrength2_def,
    matrixEstDiagEntry1_def, matrixEstDiagEntry2_def, swap_projS1, swap_projS2,
    matrixTraceEst2_eq_mode1_swap]; rfl

end MatrixFactorModelSeq

/-- Identifiability condition `(IC)` (`main.tex` eq. (3.6)) on a `MatrixFactorModelSeq`. -/
@[expose] def HasMatrixIC {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) : Prop :=
  ∀ n, HoldsIdentifiabilityCondition r1 (M.d1 n) r2 (M.d2 n)
    (Matrix.diagonal (M.dDiag1 n)) (Matrix.diagonal (M.dDiag2 n))

/-- Loading direction accuracy condition `(M4)` on a `MatrixFactorModelSeq`. -/
@[expose] def HasMatrixM4 {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) : Prop :=
  IsLittleOInProb μ (fun n ω ↦ ‖M.Q1_hat n ω - M.Q1 n ω‖)
      (fun n ↦ (M.d1 n : ℝ) ^ (M.α1 M.i1_min - M.α1 M.i1_max)) ∧
    IsLittleOInProb μ (fun n ω ↦ ‖M.Q2_hat n ω - M.Q2 n ω‖)
      (fun n ↦ (M.d2 n : ℝ) ^ (M.α2 M.i2_min - M.α2 M.i2_max))

/-- Parameter growth condition `(M5)` on a `MatrixFactorModelSeq`. -/
@[expose] def HasMatrixM5 {μ : Measure Ω} {r1 r2 : ℕ} (M : MatrixFactorModelSeq Ω μ r1 r2) : Prop :=
  M.α1 M.i1_max / 2 ≤ M.α1 M.i1_min ∧
    M.α2 M.i2_max / 2 ≤ M.α2 M.i2_min ∧
    (1 / 2 : ℝ) ≤ M.α1 M.i1_max ∧
    (1 / 2 : ℝ) ≤ M.α2 M.i2_max ∧
    Filter.Tendsto
      (fun n ↦ (M.d1 n : ℝ) / ((M.d2 n : ℝ) ^ (M.α2 M.i2_max) * (M.T n : ℝ)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n ↦ (M.d2 n : ℝ) / ((M.d1 n : ℝ) ^ (M.α1 M.i1_max) * (M.T n : ℝ)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n ↦ (M.d1 n : ℝ) ^ (1 - M.α1 M.i1_max) / (M.d2 n : ℝ) ^ (M.α2 M.i2_min))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n ↦ (M.d2 n : ℝ) ^ (1 - M.α2 M.i2_max) / (M.d1 n : ℝ) ^ (M.α1 M.i1_min))
      Filter.atTop (nhds 0)

/-- Short-memory factor sample second-moment $O_{\mathbb{P}}(T_n^{-1/2})$ rate condition on a
`MatrixFactorModelSeq` (holds whenever autocovariances are uniformly square-summable). -/
@[expose] def HasMatrixFactorSqRate {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) : Prop :=
  ∀ (j : Fin r1) (i : Fin r2), IsBigOInProb μ
    (fun n ω ↦ ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) - 1)
    (fun n ↦ (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))

theorem HasMatrixIC.swap {μ : Measure Ω} {r1 r2 : ℕ} {M : MatrixFactorModelSeq Ω μ r1 r2}
    (h : HasMatrixIC M) : HasMatrixIC M.swap := fun n ↦ (h n).symm

theorem HasMatrixM4.swap {μ : Measure Ω} {r1 r2 : ℕ} {M : MatrixFactorModelSeq Ω μ r1 r2}
    (h : HasMatrixM4 M) : HasMatrixM4 M.swap := ⟨h.2, h.1⟩

theorem HasMatrixM5.swap {μ : Measure Ω} {r1 r2 : ℕ} {M : MatrixFactorModelSeq Ω μ r1 r2}
    (h : HasMatrixM5 M) : HasMatrixM5 M.swap :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

theorem HasMatrixFactorSqRate.swap {μ : Measure Ω} {r1 r2 : ℕ}
    {M : MatrixFactorModelSeq Ω μ r1 r2} (h : HasMatrixFactorSqRate M) :
    HasMatrixFactorSqRate M.swap := by
  intro i j
  change IsBigOInProb μ
    (fun n ω ↦ ((1 / (M.T n : ℝ)) * ∑ t : Fin (M.T n), (M.F n ω t j i) ^ 2) - 1)
    (fun n ↦ (M.T n : ℝ) ^ (- (1 / 2 : ℝ)))
  exact h j i

/-- Unconditional dimension and sample size divergence on a `MatrixFactorModelSeq` under
`HasMatrixM5`. -/
theorem MatrixFactorModelSeq.tendsto_dims_of_M5 {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hM5 : HasMatrixM5 M) :
    Filter.Tendsto (fun n ↦ (M.d1 n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (M.d2 n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ (M.T n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_dims_of_M1_M5_raw
    (fun n ↦ (M.hd1_gt_one n).le) (fun n ↦ (M.hd2_gt_one n).le) M.hT_pos
    (M.hα1_pos M.i1_min) (M.hα1_le_one M.i1_max)
    (M.hα2_pos M.i2_min) (M.hα2_le_one M.i2_max)
    hM5.2.2.2.2.1 hM5.2.2.2.2.2.1 hM5.2.2.2.2.2.2.1 hM5.2.2.2.2.2.2.2

/-- Unconditional convergence $\tilde{c}_{1,j}(n) \to 0$ on a `MatrixFactorModelSeq` under
`HasMatrixM5`. -/
theorem MatrixFactorModelSeq.sharpRateC1_tendsto_zero {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hM5 : HasMatrixM5 M) (j : Fin r1) :
    Filter.Tendsto
      (fun n ↦ matrixSharpRateC1 M.d1 M.d2 M.T M.α1 M.α2 M.i2_max j n)
      Filter.atTop (nhds 0) :=
  matrixSharpRateC1_tendsto_zero_raw
    (fun n ↦ (M.hd1_gt_one n).le) (fun n ↦ (M.hd2_gt_one n).le) M.hT_pos j
    (M.hα1_pos j) (M.hα1_min j) hM5.2.2.2.2.1 hM5.2.2.2.2.2.2.2

/-- Unconditional convergence $\tilde{c}_{2,i}(n) \to 0$ on a `MatrixFactorModelSeq` under
`HasMatrixM5`. -/
theorem MatrixFactorModelSeq.sharpRateC2_tendsto_zero {μ : Measure Ω} {r1 r2 : ℕ}
    (M : MatrixFactorModelSeq Ω μ r1 r2) (hM5 : HasMatrixM5 M) (i : Fin r2) :
    Filter.Tendsto
      (fun n ↦ matrixSharpRateC2 M.d1 M.d2 M.T M.α1 M.α2 M.i1_max i n)
      Filter.atTop (nhds 0) :=
  M.swap.sharpRateC1_tendsto_zero hM5.swap i

end Papers.arxiv_2405_07294

end
