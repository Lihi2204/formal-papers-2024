module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.TruncationErrorL2
public import Papers.arxiv_2407_03327.TruncationPerturbation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Section 2: $L_2(Q)$ Accuracy and Information Complexity of the Hyperbolic-Cross Method

Combines the $L_2(Q)$ truncation and perturbation error estimates from `TruncationErrorL2` and
`TruncationPerturbation` to prove the main Section 2 error and cardinality bounds in Lean with
standard axioms, together with reusable logarithmic balancing and parameter-selection helpers for
Sections 3 and 4.

## Main declarations

* **Parameter and rate helpers**:
  `Papers.arxiv_2407_03327.invExp`,
  `Papers.arxiv_2407_03327.hcOptParam`,
  `Papers.arxiv_2407_03327.hcInfoParam`,
  `Papers.arxiv_2407_03327.hcErrorRateL2`,
  `Papers.arxiv_2407_03327.boxOptParamL2`,
  `Papers.arxiv_2407_03327.hc_balance_bound`,
  `Papers.arxiv_2407_03327.exists_hc_param_in_window`,
  `Papers.arxiv_2407_03327.exists_hc_param_card_le`.
* **Section 2 theorems**:
  `Papers.arxiv_2407_03327.hc_full_error_L2` (eq. `(2.2)`),
  `Papers.arxiv_2407_03327.hc_accuracy_L2` (Theorem 2.1 / `\label{Th1}`),
  `Papers.arxiv_2407_03327.hc_card_asymp_of_param`,
  `Papers.arxiv_2407_03327.hc_algo_accuracy_and_card_L2` (Corollary 2.2 / `\label{Cor1}`),
  `Papers.arxiv_2407_03327.box_accuracy_and_card_L2` (Remark 2.5 / `\label{Rem1}`),
  `Papers.arxiv_2407_03327.hc_vs_box_exponents_L2`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 2:
  - Eq. `(2.2)`: `hc_full_error_L2`.
  - Theorem 2.1: `hc_accuracy_L2`.
  - Corollary 2.2: `hc_card_asymp_of_param`, `hc_algo_accuracy_and_card_L2`.
  - Remark 2.5: `box_accuracy_and_card_L2`, `hc_vs_box_exponents_L2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2407_03327

/-! ### 1. Exponent Shorthand $1/p$ and Optimal Balancing Parameters -/

/-- The reciprocal exponent $1/p \in [0, 1]$ for $p \in [1, \infty]$, equal to `0` at $p = \infty$
and `1 / p.toReal` for $p < \infty$. -/
@[expose] def invExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else 1 / p.toReal

/-- Definitional unfolding of `invExp`. -/
theorem invExp_def (p : ℝ≥0∞) : invExp p = if p = ⊤ then 0 else 1 / p.toReal := rfl

/-- At $p = \infty$, `invExp ⊤ = 0`. -/
@[simp, grind =]
theorem invExp_top : invExp ⊤ = 0 := ite_eq_left rfl

/-- At $p = 1$, `invExp 1 = 1`. -/
@[simp, grind =]
theorem invExp_one : invExp 1 = 1 := by
  simp [invExp]

/-- For $p \ne \infty$, `invExp p = 1 / p.toReal`. -/
theorem invExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) : invExp p = 1 / p.toReal :=
  ite_eq_right hp

/-- Nonnegativity $0 \le \mathrm{invExp}\; p$. -/
theorem invExp_nonneg (p : ℝ≥0∞) : 0 ≤ invExp p := by
  rw [invExp_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg zero_le_one ENNReal.toReal_nonneg

/-- Upper bound $\mathrm{invExp}\; p \le 1$ whenever $1 \le p$. -/
theorem invExp_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : invExp p ≤ 1 := by
  rw [invExp_def]
  split_ifs with htop
  · exact zero_le_one
  · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    exact div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)

/-- Nonnegativity $0 \le 1 - \mathrm{invExp}\; p$ whenever $1 \le p$. -/
theorem one_sub_invExp_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - invExp p :=
  sub_nonneg.mpr (invExp_le_one hp)

/-- Optimal hyperbolic-cross discretization parameter
$n_*(\delta) = \bigl(\delta^{-1} \ln^{1/p - 1/s}(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
@[expose] def hcOptParam (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ :=
  (δ⁻¹ * Real.log (1 / δ) ^ (invExp p - 1 / s)) ^ (1 / (μ - invExp p + 1 / s))

/-- Definitional unfolding of `hcOptParam`. -/
theorem hcOptParam_def (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    hcOptParam s μ p δ =
      (δ⁻¹ * Real.log (1 / δ) ^ (invExp p - 1 / s)) ^ (1 / (μ - invExp p + 1 / s)) := rfl

/-- Target Galerkin information cardinality
$N_*(\delta) = \bigl(\delta^{-1} \ln^\mu(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
@[expose] def hcInfoParam (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ :=
  (δ⁻¹ * Real.log (1 / δ) ^ μ) ^ (1 / (μ - invExp p + 1 / s))

/-- Definitional unfolding of `hcInfoParam`. -/
theorem hcInfoParam_def (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    hcInfoParam s μ p δ =
      (δ⁻¹ * Real.log (1 / δ) ^ μ) ^ (1 / (μ - invExp p + 1 / s)) := rfl

/-- Optimal $L_2(Q)$ accuracy rate
$\bigl(\delta \ln^{1/s - 1/p}(1/\delta)\bigr)^{(\mu - 2r + 1/s - 1/2)/(\mu - 1/p + 1/s)}
\ln^{3/2 - 1/s}(1/\delta)$. -/
@[expose] def hcErrorRateL2 (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ :=
  (δ * Real.log (1 / δ) ^ (1 / s - invExp p)) ^
      ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s)) *
    Real.log (1 / δ) ^ (3 / 2 - 1 / s)

/-- Definitional unfolding of `hcErrorRateL2`. -/
theorem hcErrorRateL2_def (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    hcErrorRateL2 r s μ p δ =
      (δ * Real.log (1 / δ) ^ (1 / s - invExp p)) ^
          ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s)) *
        Real.log (1 / δ) ^ (3 / 2 - 1 / s) := rfl

/-- Optimal square-box discretization parameter in the $L_2(Q)$ metric:
$\delta^{-1 / (\mu + 2r - 2/p + 1/s + 1/2)}$. -/
@[expose] def boxOptParamL2 (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) : ℝ :=
  δ ^ (-(1 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2)))

/-- Definitional unfolding of `boxOptParamL2`. -/
theorem boxOptParamL2_def (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    boxOptParamL2 r s μ p δ =
      δ ^ (-(1 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2))) := rfl

/-- Strict positivity of `hcOptParam s μ p δ` for $0 < \delta < 1$. -/
theorem hcOptParam_pos {s μ : ℝ} (p : ℝ≥0∞) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hcOptParam s μ p δ := by
  rw [hcOptParam_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  exact Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr hδ0) (Real.rpow_pos_of_pos hlog _)) _

/-- Strict positivity of `hcInfoParam s μ p δ` for $0 < \delta < 1$. -/
theorem hcInfoParam_pos {s μ : ℝ} (p : ℝ≥0∞) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hcInfoParam s μ p δ := by
  rw [hcInfoParam_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  exact Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr hδ0) (Real.rpow_pos_of_pos hlog _)) _

/-- Strict positivity of `hcErrorRateL2 r s μ p δ` for $0 < \delta < 1$. -/
theorem hcErrorRateL2_pos (r : ℕ) {s μ : ℝ} (p : ℝ≥0∞) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hcErrorRateL2 r s μ p δ := by
  rw [hcErrorRateL2_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  exact mul_pos
    (Real.rpow_pos_of_pos (mul_pos hδ0 (Real.rpow_pos_of_pos hlog _)) _)
    (Real.rpow_pos_of_pos hlog _)

/-- Strict positivity of `boxOptParamL2 r s μ p δ` for $0 < \delta$. -/
theorem boxOptParamL2_pos (r : ℕ) (s μ : ℝ) (p : ℝ≥0∞) {δ : ℝ} (hδ0 : 0 < δ) :
    0 < boxOptParamL2 r s μ p δ := by
  rw [boxOptParamL2_def]
  exact Real.rpow_pos_of_pos hδ0 _

/-- Exact algebraic identity $n_*(\delta) \ln(1/\delta) = N_*(\delta)$ whenever
$\mu - 1/p + 1/s \ne 0$ and $0 < \delta < 1$. -/
theorem hcOptParam_mul_log_eq_hcInfoParam {s μ : ℝ} {p : ℝ≥0∞} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΔ : μ - invExp p + 1 / s ≠ 0) :
    hcOptParam s μ p δ * Real.log (1 / δ) = hcInfoParam s μ p δ := by
  rw [hcOptParam_def, hcInfoParam_def]
  set L : ℝ := Real.log (1 / δ)
  set Δ : ℝ := μ - invExp p + 1 / s
  have hL : 0 < L := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hL_eq : L = (L ^ Δ) ^ (1 / Δ) := by
    rw [← Real.rpow_mul hL.le, mul_one_div_cancel hΔ, Real.rpow_one]
  conv_lhs => rhs; rw [hL_eq]
  rw [← Real.mul_rpow (mul_pos (inv_pos.mpr hδ0) (Real.rpow_pos_of_pos hL _)).le
    (Real.rpow_pos_of_pos hL _).le]
  congr 1
  rw [mul_assoc, ← Real.rpow_add hL]
  congr 2; dsimp [Δ]; ring

/-! ### 2. Logarithmic Bounds and Unified Asymptotic Balancing Engine -/

/-- Exponential-to-logarithm conversion: if $0 < \delta \le e^{-L_0}$, then
$L_0 \le \ln(1 / \delta)$. -/
theorem le_log_one_div_of_le_exp_neg {L₀ δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ Real.exp (-L₀)) :
    L₀ ≤ Real.log (1 / δ) := by
  have hinv : Real.exp L₀ ≤ 1 / δ :=
    (le_div_iff₀ hδ0).mpr (by
      have := mul_le_mul_of_nonneg_left hδle (Real.exp_pos L₀).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this)
  have hlog := Real.log_le_log (Real.exp_pos L₀) hinv
  rwa [Real.log_exp] at hlog

/-- For $0 < \delta \le e^{-2}$, we have $2 \le \ln(1/\delta)$ and
$0 < \ln \ln(1/\delta) \le \frac{1}{2} \ln(1/\delta)$. -/
theorem log_one_div_ge_two_and_log_log_le {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-2)) :
    2 ≤ Real.log (1 / δ) ∧ 0 < Real.log (Real.log (1 / δ)) ∧
      Real.log (Real.log (1 / δ)) ≤ Real.log (1 / δ) / 2 := by
  have hL2 : 2 ≤ Real.log (1 / δ) := le_log_one_div_of_le_exp_neg hδ0 hδe
  have hLpos : 0 < Real.log (1 / δ) := by linarith
  have hlogLpos : 0 < Real.log (Real.log (1 / δ)) := Real.log_pos (by linarith)
  have hsub := Real.log_le_sub_one_of_pos (div_pos hLpos two_pos)
  rw [Real.log_div hLpos.ne' two_ne_zero] at hsub
  have hlog2 := Real.log_two_lt_d9
  exact ⟨hL2, hlogLpos, by linarith⟩

/-- Uniform growth lower bound $( \ln(1/\delta) / 4 )^{1/\Delta} \le n_*(\delta)$ for
$0 < \delta \le e^{-2}$, $1 \le s$, and $0 < \Delta = \mu - 1/p + 1/s$. -/
theorem hcOptParam_ge_log_div_four_rpow {s μ : ℝ} (hs : 1 ≤ s) (p : ℝ≥0∞)
    (hΔ : 0 < μ - invExp p + 1 / s) {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-2)) :
    (Real.log (1 / δ) / 4) ^ (1 / (μ - invExp p + 1 / s)) ≤ hcOptParam s μ p δ := by
  obtain ⟨hL2, _, _⟩ := log_one_div_ge_two_and_log_log_le hδ0 hδe
  set L : ℝ := Real.log (1 / δ)
  have hLpos : 0 < L := by linarith
  have hexpL : Real.exp L = δ⁻¹ := by
    rw [show L = Real.log δ⁻¹ by simp [L, one_div], Real.exp_log (inv_pos.mpr hδ0)]
  have hexp_half : L / 2 ≤ Real.exp (L / 2) := by
    linarith [Real.add_one_le_exp (L / 2)]
  have hδinv_ge : L ^ 2 / 4 ≤ δ⁻¹ := by
    rw [← hexpL, show L = L / 2 + L / 2 by ring, Real.exp_add]
    have hsq := mul_le_mul hexp_half hexp_half (by positivity) (Real.exp_pos _).le
    linarith
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hexp_ge : (-1 : ℝ) ≤ invExp p - 1 / s := by
    linarith [invExp_nonneg p]
  have hlog_pow_ge : L⁻¹ ≤ L ^ (invExp p - 1 / s) := by
    rw [← Real.rpow_neg_one L]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
  have hprod_ge : L / 4 ≤ δ⁻¹ * L ^ (invExp p - 1 / s) := by
    have hmul := mul_le_mul hδinv_ge hlog_pow_ge (inv_pos.mpr hLpos).le (by positivity)
    refine hmul.trans_eq' ?_
    field_simp [hLpos.ne']
  rw [hcOptParam_def]
  exact Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)

/-- Upper bound $\ln(n_*(\delta)) \le \frac{3}{2\Delta} \ln(1/\delta)$ for
$0 < \delta \le e^{-2}$, $1 \le s$, $1 \le p$, and $0 < \Delta = \mu - 1/p + 1/s$. -/
theorem log_hcOptParam_le {s μ : ℝ} (hs : 1 ≤ s) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hΔ : 0 < μ - invExp p + 1 / s) {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-2)) :
    Real.log (hcOptParam s μ p δ) ≤ (3 / (2 * (μ - invExp p + 1 / s))) * Real.log (1 / δ) := by
  obtain ⟨hL2, hlogLpos, hlogL_le⟩ := log_one_div_ge_two_and_log_log_le hδ0 hδe
  set L : ℝ := Real.log (1 / δ)
  set Δ : ℝ := μ - invExp p + 1 / s
  have hLpos : 0 < L := by linarith
  have hlog_δ : Real.log δ⁻¹ = L := by simp [L, one_div]
  have hlog_eq : Real.log (hcOptParam s μ p δ) =
      (1 / Δ) * (L + (invExp p - 1 / s) * Real.log L) := by
    rw [hcOptParam_def, Real.log_rpow (mul_pos (inv_pos.mpr hδ0) (Real.rpow_pos_of_pos hLpos _)),
      Real.log_mul (inv_pos.mpr hδ0).ne' (Real.rpow_pos_of_pos hLpos _).ne', hlog_δ,
      Real.log_rpow hLpos]
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hcoef_le : invExp p - 1 / s ≤ 1 := by
    linarith [invExp_le_one hp, show 0 < 1 / s from div_pos zero_lt_one hs0]
  have hterm_le : (invExp p - 1 / s) * Real.log L ≤ L / 2 :=
    (mul_le_mul_of_nonneg_right hcoef_le hlogLpos.le).trans (by linarith)
  rw [hlog_eq]
  have hsum_le : L + (invExp p - 1 / s) * Real.log L ≤ (3 / 2) * L := by linarith
  calc (1 / Δ) * (L + (invExp p - 1 / s) * Real.log L)
      ≤ (1 / Δ) * ((3 / 2) * L) := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hΔ.le)
    _ = (3 / (2 * Δ)) * L := by field_simp [hΔ.ne']

/-- Lower bound $\frac{1}{2\Delta} \ln(1/\delta) \le \ln(n_*(\delta))$ for
$0 < \delta \le e^{-2}$, $1 \le s$, and $0 < \Delta = \mu - 1/p + 1/s$. -/
theorem log_hcOptParam_ge {s μ : ℝ} (hs : 1 ≤ s) (p : ℝ≥0∞)
    (hΔ : 0 < μ - invExp p + 1 / s) {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-2)) :
    (1 / (2 * (μ - invExp p + 1 / s))) * Real.log (1 / δ) ≤ Real.log (hcOptParam s μ p δ) := by
  obtain ⟨hL2, hlogLpos, hlogL_le⟩ := log_one_div_ge_two_and_log_log_le hδ0 hδe
  set L : ℝ := Real.log (1 / δ)
  set Δ : ℝ := μ - invExp p + 1 / s
  have hLpos : 0 < L := by linarith
  have hlog_δ : Real.log δ⁻¹ = L := by simp [L, one_div]
  have hlog_eq : Real.log (hcOptParam s μ p δ) =
      (1 / Δ) * (L + (invExp p - 1 / s) * Real.log L) := by
    rw [hcOptParam_def, Real.log_rpow (mul_pos (inv_pos.mpr hδ0) (Real.rpow_pos_of_pos hLpos _)),
      Real.log_mul (inv_pos.mpr hδ0).ne' (Real.rpow_pos_of_pos hLpos _).ne', hlog_δ,
      Real.log_rpow hLpos]
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hcoef_ge : (-1 : ℝ) ≤ invExp p - 1 / s := by
    linarith [invExp_nonneg p]
  have hterm_ge : -(L / 2) ≤ (invExp p - 1 / s) * Real.log L := by
    have h1 : -Real.log L ≤ (invExp p - 1 / s) * Real.log L :=
      (mul_le_mul_of_nonneg_right hcoef_ge hlogLpos.le).trans_eq' (by ring)
    linarith
  rw [hlog_eq]
  have hsum_ge : L / 2 ≤ L + (invExp p - 1 / s) * Real.log L := by linarith
  calc (1 / (2 * Δ)) * L
      = (1 / Δ) * (L / 2) := by field_simp [hΔ.ne']
    _ ≤ (1 / Δ) * (L + (invExp p - 1 / s) * Real.log L) :=
        mul_le_mul_of_nonneg_left hsum_ge (one_div_nonneg.mpr hΔ.le)

/-- General asymptotic balancing engine shared by both $L_2(Q)$ (`Th1`) and $C(Q)$ (`Th2`):
for any `E₁, E₂ > 0` with `E₁ + E₂ = μ - invExp p + 1/s` and `L₁, L₂ ≥ 0` with
`L₂ + (invExp p - 1/s) = L₁`, if $c_1 n_*(\delta) \le n \le c_2 n_*(\delta)$ with $n \ge 2$ and
$0 < \delta \le e^{-2}$, then both $n^{-E_1} \ln^{L_1} n$ and $\delta\, n^{E_2} \ln^{L_2} n$ are
bounded by a constant multiple of
$\bigl(\delta \ln^{1/s - 1/p}(1/\delta)\bigr)^{E_1/\Delta} \ln^{L_1}(1/\delta)$. -/
theorem hc_balance_bound {s μ E₁ E₂ L₁ L₂ c₁ c₂ C₁ C₂ : ℝ} {p : ℝ≥0∞}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hsumE : E₁ + E₂ = μ - invExp p + 1 / s) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hsumL : L₂ + (invExp p - 1 / s) = L₁) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp (-2) →
      ∀ {n : ℕ}, 2 ≤ n → c₁ * hcOptParam s μ p δ ≤ n →
        (n : ℝ) ≤ c₂ * hcOptParam s μ p δ →
        C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ +
          C₂ * δ * (n : ℝ) ^ E₂ * Real.log (n : ℝ) ^ L₂ ≤
        C * (δ * Real.log (1 / δ) ^ (1 / s - invExp p)) ^
            (E₁ / (μ - invExp p + 1 / s)) * Real.log (1 / δ) ^ L₁ := by
  set Δ : ℝ := μ - invExp p + 1 / s
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set K : ℝ := 3 / (2 * Δ) + max 0 (Real.log c₂) / 2
  have hK_pos : 0 < K :=
    add_pos_of_pos_of_nonneg (div_pos (by norm_num) (mul_pos two_pos hΔ))
      (div_nonneg (le_max_left _ _) zero_le_two)
  set C : ℝ := C₁ * c₁ ^ (-E₁) * K ^ L₁ + C₂ * c₂ ^ E₂ * K ^ L₂ + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg hc₁.le _))
          (Real.rpow_nonneg hK_pos.le _))
        (mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg hc₂_pos.le _))
          (Real.rpow_nonneg hK_pos.le _)))
      zero_lt_one
  refine ⟨C, hC_pos, fun {δ} hδ0 hδe {n} hn2 hnc₁ hnc₂ ↦ ?_⟩
  have hδ1 : δ < 1 := hδe.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨hlog2, _, _⟩ := log_one_div_ge_two_and_log_log_le hδ0 hδe
  set L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := by linarith
  have hopt_pos : 0 < hcOptParam s μ p δ := hcOptParam_pos p hδ0 hδ1
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_n_le : Real.log (n : ℝ) ≤ K * L := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_log hn_pos hnc₂
    rw [Real.log_mul hc₂_pos.ne' hopt_pos.ne'] at h1
    have h2 := log_hcOptParam_le hs p hp hΔ hδ0 hδe
    have h3 : Real.log c₂ ≤ (max 0 (Real.log c₂) / 2) * L := by
      have hmax : Real.log c₂ ≤ max 0 (Real.log c₂) := le_max_right 0 _
      have hL_half : 1 ≤ L / 2 := by linarith
      nlinarith [le_max_left (0 : ℝ) (Real.log c₂)]
    have hstep : Real.log c₂ + Real.log (hcOptParam s μ p δ) ≤ K * L := by
      dsimp [K]; linarith
    exact h1.trans hstep
  have hinv_eq : δ⁻¹ * L ^ (invExp p - 1 / s) = (δ * L ^ (1 / s - invExp p))⁻¹ := by
    rw [mul_inv, ← Real.rpow_neg hL_pos.le, neg_sub]
  have htrunc_opt : hcOptParam s μ p δ ^ (-E₁) =
      (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) := by
    rw [hcOptParam_def, ← Real.rpow_mul (by positivity), hinv_eq,
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hpert_opt : δ * hcOptParam s μ p δ ^ E₂ =
      (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ (invExp p - 1 / s) := by
    have h1 : δ * hcOptParam s μ p δ ^ E₂ =
        δ * (δ⁻¹ * L ^ (invExp p - 1 / s)) ^ (E₂ / Δ) := by
      rw [hcOptParam_def, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have hδL_pos : 0 < δ * L ^ (1 / s - invExp p) :=
      mul_pos hδ0 (Real.rpow_pos_of_pos hL_pos _)
    rw [h1, hinv_eq, Real.inv_rpow hδL_pos.le, ← Real.rpow_neg hδL_pos.le]
    have hE_split : -(E₂ / Δ) = E₁ / Δ - 1 := by
      have hΔ0 : Δ ≠ 0 := hΔ.ne'
      rw [← hsumE]; field_simp [hΔ0]; ring
    rw [hE_split, Real.rpow_sub hδL_pos, Real.rpow_one]
    have hbase_ne : L ^ (1 / s - invExp p) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hcancel : δ * ((δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) /
        (δ * L ^ (1 / s - invExp p))) =
        (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * (L ^ (1 / s - invExp p))⁻¹ := by
      field_simp [hδ0.ne', hbase_ne]
    rw [hcancel, ← Real.rpow_neg hL_pos.le, neg_sub]
  have hterm1 : C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ ≤
      (C₁ * c₁ ^ (-E₁) * K ^ L₁) *
        (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by
    have hn_rpow : (n : ℝ) ^ (-E₁) ≤ (c₁ * hcOptParam s μ p δ) ^ (-E₁) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hopt_pos) hnc₁ (by linarith)
    rw [Real.mul_rpow hc₁.le hopt_pos.le, htrunc_opt] at hn_rpow
    have hlog_pow : Real.log (n : ℝ) ^ L₁ ≤ K ^ L₁ * L ^ L₁ := by
      rw [← Real.mul_rpow hK_pos.le hL_pos.le]
      exact Real.rpow_le_rpow hlog_n_nn hlog_n_le hL₁
    calc C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁
        ≤ C₁ * (c₁ ^ (-E₁) * (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ)) * (K ^ L₁ * L ^ L₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow hC₁) hlog_pow (by positivity)
            (by positivity)
      _ = (C₁ * c₁ ^ (-E₁) * K ^ L₁) * (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by
          ring
  have hterm2 : C₂ * δ * (n : ℝ) ^ E₂ * Real.log (n : ℝ) ^ L₂ ≤
      (C₂ * c₂ ^ E₂ * K ^ L₂) *
        (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by
    have hn_rpow : (n : ℝ) ^ E₂ ≤ (c₂ * hcOptParam s μ p δ) ^ E₂ :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hnc₂ hE₂.le
    rw [Real.mul_rpow hc₂_pos.le hopt_pos.le] at hn_rpow
    have hlog_pow : Real.log (n : ℝ) ^ L₂ ≤ K ^ L₂ * L ^ L₂ := by
      rw [← Real.mul_rpow hK_pos.le hL_pos.le]
      exact Real.rpow_le_rpow hlog_n_nn hlog_n_le hL₂
    have hLL : L ^ (invExp p - 1 / s) * L ^ L₂ = L ^ L₁ := by
      rw [← Real.rpow_add hL_pos, add_comm, hsumL]
    calc C₂ * δ * (n : ℝ) ^ E₂ * Real.log (n : ℝ) ^ L₂
        ≤ C₂ * δ * (c₂ ^ E₂ * hcOptParam s μ p δ ^ E₂) * (K ^ L₂ * L ^ L₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow (by positivity)) hlog_pow (by positivity)
            (by positivity)
      _ = (C₂ * c₂ ^ E₂ * K ^ L₂) * (δ * hcOptParam s μ p δ ^ E₂) * L ^ L₂ := by ring
      _ = (C₂ * c₂ ^ E₂ * K ^ L₂) * (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) *
            (L ^ (invExp p - 1 / s) * L ^ L₂) := by rw [hpert_opt]; ring
      _ = (C₂ * c₂ ^ E₂ * K ^ L₂) * (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by
          rw [hLL]
  have hrate_nn : 0 ≤ (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by positivity
  calc C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ +
        C₂ * δ * (n : ℝ) ^ E₂ * Real.log (n : ℝ) ^ L₂
      ≤ (C₁ * c₁ ^ (-E₁) * K ^ L₁ + C₂ * c₂ ^ E₂ * K ^ L₂) *
          (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by linarith [hterm1, hterm2]
    _ ≤ C * (δ * L ^ (1 / s - invExp p)) ^ (E₁ / Δ) * L ^ L₁ := by
        have hC_ge : C₁ * c₁ ^ (-E₁) * K ^ L₁ + C₂ * c₂ ^ E₂ * K ^ L₂ ≤ C := by
          dsimp [C]; linarith
        nlinarith [hrate_nn, hC_ge]

/-- Existence of an integer discretization parameter `n ≥ M` inside any prescribed asymptotic
window $c_1 n_*(\delta) \le n \le c_2 n_*(\delta)$ ($0 < c_1 < c_2$) for sufficiently small
$\delta > 0$. -/
theorem exists_hc_param_in_window (M : ℕ) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s) (p : ℝ≥0∞)
    (hΔ : 0 < μ - invExp p + 1 / s) (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ n : ℕ, M ≤ n ∧ c₁ * hcOptParam s μ p δ ≤ (n : ℝ) ∧
        (n : ℝ) ≤ c₂ * hcOptParam s μ p δ := by
  set Δ : ℝ := μ - invExp p + 1 / s
  set T : ℝ := max 1 (max ((M : ℝ) / c₁) (1 / (c₂ - c₁)))
  set L₀ : ℝ := max 2 (4 * T ^ Δ)
  have hL₀2 : 2 ≤ L₀ := le_max_left 2 _
  have hδ₀_mem : Real.exp (-L₀) ∈ Set.Ioc 0 (Real.exp (-2)) :=
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩
  refine ⟨Real.exp (-L₀), hδ₀_mem, fun {δ} hδ0 hδle ↦ ?_⟩
  have hδe : δ ≤ Real.exp (-2) := hδle.trans hδ₀_mem.2
  have hL_ge : L₀ ≤ Real.log (1 / δ) := le_log_one_div_of_le_exp_neg hδ0 hδle
  have hT_pos : 0 < T := by positivity
  have hopt_ge_T : T ≤ hcOptParam s μ p δ := by
    have hL4 : T ^ Δ ≤ Real.log (1 / δ) / 4 := by
      have := le_trans (le_max_right 2 (4 * T ^ Δ)) hL_ge
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hL4 (one_div_nonneg.mpr hΔ.le)
    rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hΔ.ne', Real.rpow_one] at hrpow
    exact hrpow.trans (hcOptParam_ge_log_div_four_rpow hs p hΔ hδ0 hδe)
  have hM_le : (M : ℝ) ≤ c₁ * hcOptParam s μ p δ := by
    have hMT : (M : ℝ) / c₁ ≤ T := (le_max_left _ _).trans (le_max_right 1 _)
    have := mul_le_mul_of_nonneg_left (hMT.trans hopt_ge_T) hc₁.le
    rwa [mul_div_cancel₀ _ hc₁.ne'] at this
  have hgap_le : 1 ≤ (c₂ - c₁) * hcOptParam s μ p δ := by
    have hgap : 1 / (c₂ - c₁) ≤ T := (le_max_right _ _).trans (le_max_right 1 _)
    have hsub : 0 < c₂ - c₁ := sub_pos.mpr hc₂
    have := mul_le_mul_of_nonneg_left (hgap.trans hopt_ge_T) hsub.le
    rwa [mul_one_div_cancel hsub.ne'] at this
  refine ⟨Nat.ceil (c₁ * hcOptParam s μ p δ), ?_, Nat.le_ceil _, ?_⟩
  · exact_mod_cast hM_le.trans (Nat.le_ceil _)
  · have hceil_lt : (Nat.ceil (c₁ * hcOptParam s μ p δ) : ℝ) < c₁ * hcOptParam s μ p δ + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hc₁.le (hcOptParam_pos p hδ0
        (hδe.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)))).le)
    linarith

/-- Existence of a hyperbolic-cross parameter $n \asymp n_*(\delta)$ with $4 r^2 \le n$ and
$\mathrm{card}(\Gamma_n) \le N$ whenever $c_1 N_*(\delta) \le N$ and $\delta > 0$ is small. -/
theorem exists_hc_param_card_le {r : ℕ} (hr : 1 ≤ r) {s μ c₁ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hc₁ : 0 < c₁) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ κ₁ < κ₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {N : ℕ}, c₁ * hcInfoParam s μ p δ ≤ (N : ℝ) →
        ∃ n : ℕ, max 2 (4 * r ^ 2) ≤ n ∧
          κ₁ * hcOptParam s μ p δ ≤ (n : ℝ) ∧ (n : ℝ) ≤ κ₂ * hcOptParam s μ p δ ∧
          (hyperbolicCross r n).card ≤ N := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  set Δ : ℝ := μ - invExp p + 1 / s
  have hΔ : 0 < Δ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith [invExp_le_one hp]
  set κ₁ : ℝ := c₁ * Δ / (12 * (r : ℝ))
  set κ₂ : ℝ := 2 * κ₁
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hκ₁_pos : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ_lt : κ₁ < κ₂ := by dsimp [κ₂]; linarith
  set M : ℕ := max 2 (4 * r ^ 2)
  set T : ℝ := max 1 (max ((M : ℝ) / κ₁) (1 / (κ₂ - κ₁)))
  set L₀ : ℝ := max 2 (max (4 * T ^ Δ) (2 * Δ * max 0 (Real.log κ₂)))
  have hL₀2 : 2 ≤ L₀ := le_max_left 2 _
  have hδ₀_mem : Real.exp (-L₀) ∈ Set.Ioc 0 (Real.exp (-2)) :=
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩
  refine ⟨Real.exp (-L₀), hδ₀_mem, κ₁, κ₂, hκ₁_pos, hκ_lt,
    fun {δ} hδ0 hδle {N} hN_ge ↦ ?_⟩
  have hδe : δ ≤ Real.exp (-2) := hδle.trans hδ₀_mem.2
  have hδ1 : δ < 1 := hδe.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hL_ge : L₀ ≤ Real.log (1 / δ) := le_log_one_div_of_le_exp_neg hδ0 hδle
  have hT_pos : 0 < T := by positivity
  have hopt_ge_T : T ≤ hcOptParam s μ p δ := by
    have hL4 : T ^ Δ ≤ Real.log (1 / δ) / 4 := by
      have := le_trans ((le_max_left _ _).trans (le_max_right 2 _)) hL_ge
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hL4 (one_div_nonneg.mpr hΔ.le)
    rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hΔ.ne', Real.rpow_one] at hrpow
    exact hrpow.trans (hcOptParam_ge_log_div_four_rpow hs p hΔ hδ0 hδe)
  have hM_le : (M : ℝ) ≤ κ₁ * hcOptParam s μ p δ := by
    have hMT : (M : ℝ) / κ₁ ≤ T := (le_max_left _ _).trans (le_max_right 1 _)
    have := mul_le_mul_of_nonneg_left (hMT.trans hopt_ge_T) hκ₁_pos.le
    rwa [mul_div_cancel₀ _ hκ₁_pos.ne'] at this
  have hgap_le : 1 ≤ (κ₂ - κ₁) * hcOptParam s μ p δ := by
    have hgap : 1 / (κ₂ - κ₁) ≤ T := (le_max_right _ _).trans (le_max_right 1 _)
    have hsub : 0 < κ₂ - κ₁ := sub_pos.mpr hκ_lt
    have := mul_le_mul_of_nonneg_left (hgap.trans hopt_ge_T) hsub.le
    rwa [mul_one_div_cancel hsub.ne'] at this
  let n : ℕ := Nat.ceil (κ₁ * hcOptParam s μ p δ)
  have hn_M : M ≤ n := by exact_mod_cast hM_le.trans (Nat.le_ceil _)
  have hn2 : 2 ≤ n := (le_max_left 2 (4 * r ^ 2)).trans hn_M
  have hnc₁ : κ₁ * hcOptParam s μ p δ ≤ (n : ℝ) := Nat.le_ceil _
  have hnc₂ : (n : ℝ) ≤ κ₂ * hcOptParam s μ p δ := by
    have hceil_lt : (n : ℝ) < κ₁ * hcOptParam s μ p δ + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hκ₁_pos.le (hcOptParam_pos p hδ0 hδ1).le)
    linarith
  have hlog_n_le : Real.log (n : ℝ) ≤ (2 / Δ) * Real.log (1 / δ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hopt_pos : 0 < hcOptParam s μ p δ := hcOptParam_pos p hδ0 hδ1
    have hκ₂_pos : 0 < κ₂ := hκ₁_pos.trans hκ_lt
    have h1 := Real.log_le_log hn_pos hnc₂
    rw [Real.log_mul hκ₂_pos.ne' hopt_pos.ne'] at h1
    have h2 : Real.log (hcOptParam s μ p δ) ≤ (3 / (2 * Δ)) * Real.log (1 / δ) :=
      log_hcOptParam_le hs p hp hΔ hδ0 hδe
    have hlogκ : Real.log κ₂ ≤ (1 / (2 * Δ)) * Real.log (1 / δ) := by
      have hLlog : 2 * Δ * max 0 (Real.log κ₂) ≤ Real.log (1 / δ) :=
        ((le_max_right _ _).trans (le_max_right 2 _)).trans hL_ge
      have hdiv : max 0 (Real.log κ₂) ≤ Real.log (1 / δ) / (2 * Δ) :=
        (le_div_iff₀ (by positivity : 0 < 2 * Δ)).mpr (by linarith)
      exact (le_max_right 0 (Real.log κ₂)).trans (hdiv.trans_eq (by ring))
    have hsum_coef : (1 / (2 * Δ) + 3 / (2 * Δ)) * Real.log (1 / δ) =
        (2 / Δ) * Real.log (1 / δ) := by
      field_simp [hΔ.ne']; ring
    linarith
  have hcard_le : ((hyperbolicCross r n).card : ℝ) ≤ (N : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hopt_pos : 0 < hcOptParam s μ p δ := hcOptParam_pos p hδ0 hδ1
    have hκ₂_pos : 0 < κ₂ := hκ₁_pos.trans hκ_lt
    have h1 := card_hyperbolicCross_le hr hn2
    have h2 : 3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
        3 * (r : ℝ) * (κ₂ * hcOptParam s μ p δ) * ((2 / Δ) * Real.log (1 / δ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnc₂ (by positivity)) hlog_n_le hlog_nn
        (mul_nonneg (by positivity) (mul_pos hκ₂_pos hopt_pos).le)
    have h3 : 3 * (r : ℝ) * (κ₂ * hcOptParam s μ p δ) * ((2 / Δ) * Real.log (1 / δ)) =
        c₁ * (hcOptParam s μ p δ * Real.log (1 / δ)) := by
      rw [show κ₂ = 2 * κ₁ from rfl, show κ₁ = c₁ * Δ / (12 * (r : ℝ)) from rfl]
      field_simp [hrpos.ne', hΔ.ne']
      ring
    rw [h3, hcOptParam_mul_log_eq_hcInfoParam hδ0 hδ1 hΔ.ne'] at h2
    exact (h1.trans h2).trans hN_ge
  exact ⟨n, hn_M, hnc₁, hnc₂, Nat.cast_le.mp hcard_le⟩

/-! ### 3. Section 2 Full Error Decomposition, `Th1`, `Cor1`, and `Rem1` -/

/-- Full $L_2(Q)$ error decomposition `(2.2)` combining Lemma 2.1
(`hc_truncation_error_L2`) and Lemma 2.2 (`hc_perturbation_error_L2`) for any $n \ge 2$. -/
theorem hc_full_error_L2 {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ}
    {f : L2Square} (hf : MemSmoothnessSpace s μ f) {fDelta : ℕ × ℕ → ℝ}
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ‖mixedDerivL2 r f - hcTruncationL2 r n fDelta‖ ≤
      hcTruncationErrConstL2 r s μ * smoothnessNorm s μ f *
          (n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s) * Real.log (n : ℝ) ^ (3 / 2 - 1 / s) +
        ((4 : ℝ) ^ r * 8 * (3 : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (2 * (r : ℝ) + 1)) *
          δ * (n : ℝ) ^ (2 * (r : ℝ) - invExp p + 1 / 2) *
          Real.log (n : ℝ) ^ (3 / 2 - invExp p) := by
  have htri : ‖mixedDerivL2 r f - hcTruncationL2 r n fDelta‖ ≤
      ‖mixedDerivL2 r f - hcTruncationL2 r n (coeffSeq f)‖ +
        ‖hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (mixedDerivL2 r f - hcTruncationL2 r n (coeffSeq f))
        (hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta)
  have h1 := hc_truncation_error_L2 hr hn hs hμ hf
  have h2 := hc_perturbation_error_L2 hr hn hp f fDelta hpert
  simp only [← invExp_def] at h2
  exact htri.trans (add_le_add h1 h2)

/-- **Theorem 2.1**: $L_2(Q)$ accuracy estimate for the hyperbolic-cross
truncation method $\mathcal{D}_n^{(r,r)}$ under the optimal parameter rule
$n \asymp \bigl(\delta^{-1} \ln^{1/p - 1/s}(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
theorem hc_accuracy_L2 {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.exp (-2) →
      ∀ {n : ℕ}, 2 ≤ n → c₁ * hcOptParam s μ p δ ≤ (n : ℝ) →
        (n : ℝ) ≤ c₂ * hcOptParam s μ p δ →
        ∀ {f : L2Square}, InSmoothnessUnitBall s μ f →
          ∀ {fDelta : ℕ × ℕ → ℝ}, IsDeltaPerturbation p δ f fDelta →
            ‖mixedDerivL2 r f - hcTruncationL2 r n fDelta‖ ≤ C * hcErrorRateL2 r s μ p δ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  set E₁ : ℝ := μ - 2 * (r : ℝ) + 1 / s - 1 / 2
  set E₂ : ℝ := 2 * (r : ℝ) - invExp p + 1 / 2
  set L₁ : ℝ := 3 / 2 - 1 / s
  set L₂ : ℝ := 3 / 2 - invExp p
  set C₁ : ℝ := hcTruncationErrConstL2 r s μ
  set C₂ : ℝ := (4 : ℝ) ^ r * 8 * (3 : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (2 * (r : ℝ) + 1)
  have hμ' : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ := by linarith
  have hC₁ : 0 ≤ C₁ := (hcTruncationErrConstL2_pos hr hs hμ').le
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hE₁_pos : 0 < E₁ := by dsimp [E₁]; linarith
  have hE₂_pos : 0 < E₂ := by dsimp [E₂]; linarith [invExp_le_one hp]
  have hsumE : E₁ + E₂ = μ - invExp p + 1 / s := by dsimp [E₁, E₂]; ring
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; linarith
  have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂]; linarith [invExp_le_one hp]
  have hsumL : L₂ + (invExp p - 1 / s) = L₁ := by dsimp [L₁, L₂]; ring
  obtain ⟨C, hCpos, hbound⟩ := hc_balance_bound (μ := μ) (p := p) hs hp hE₁_pos hE₂_pos hsumE
    hL₁_nn hL₂_nn hsumL hc₁ hc₂ hC₁ hC₂
  refine ⟨C, hCpos, fun {δ} hδ0 hδe {n} hn2 hnc₁ hnc₂ {f} hf {fDelta} hpert ↦ ?_⟩
  have hfull := hc_full_error_L2 hr hn2 hs hμ' hp hf.1 hpert
  have hball : C₁ * smoothnessNorm s μ f * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ ≤
      C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ := by
    have hsm : C₁ * smoothnessNorm s μ f ≤ C₁ := by nlinarith [hf.2]
    have hmul := mul_le_mul_of_nonneg_right hsm
      (Real.rpow_nonneg (Nat.cast_nonneg n) (-E₁))
    exact mul_le_mul_of_nonneg_right hmul
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) L₁)
  have hE₁_eq : -μ + 2 * (r : ℝ) + 1 / 2 - 1 / s = -E₁ := by dsimp [E₁]; ring
  rw [hE₁_eq] at hfull
  have hcomb : ‖mixedDerivL2 r f - hcTruncationL2 r n fDelta‖ ≤
      C₁ * (n : ℝ) ^ (-E₁) * Real.log (n : ℝ) ^ L₁ +
        C₂ * δ * (n : ℝ) ^ E₂ * Real.log (n : ℝ) ^ L₂ := by
    linarith [hfull, hball]
  exact hcomb.trans ((hbound hδ0 hδe hn2 hnc₁ hnc₂).trans_eq (by
    rw [hcErrorRateL2_def]; dsimp [E₁, L₁]; ring))

/-- **Corollary 2.2, cardinality transfer**: for any $4 r^2 \le n$ with
$c_1 n_*(\delta) \le n \le c_2 n_*(\delta)$ and $0 < \delta \le e^{-2}$, we have both
$\mathrm{card}(\Gamma_n) \asymp n \ln n$ and
$\mathrm{card}(\Gamma_n) \asymp \bigl(\delta^{-1} \ln^\mu(1/\delta)\bigr)^{1/(\mu - 1/p + 1/s)}$. -/
theorem hc_card_asymp_of_param {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∃ K₁ K₂ M₁ M₂ : ℝ,
      0 < K₁ ∧ K₁ ≤ K₂ ∧ 0 < M₁ ∧ M₁ ≤ M₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ {n : ℕ}, 4 * r ^ 2 ≤ n →
        c₁ * hcOptParam s μ p δ ≤ (n : ℝ) → (n : ℝ) ≤ c₂ * hcOptParam s μ p δ →
        K₁ * ((n : ℝ) * Real.log (n : ℝ)) ≤ ((hyperbolicCross r n).card : ℝ) ∧
          ((hyperbolicCross r n).card : ℝ) ≤ K₂ * ((n : ℝ) * Real.log (n : ℝ)) ∧
          M₁ * hcInfoParam s μ p δ ≤ ((hyperbolicCross r n).card : ℝ) ∧
          ((hyperbolicCross r n).card : ℝ) ≤ M₂ * hcInfoParam s μ p δ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  set Δ : ℝ := μ - invExp p + 1 / s
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [invExp_le_one hp]
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set A₁ : ℝ := 1 / (4 * Δ)
  set A₂ : ℝ := 3 / (2 * Δ) + max 0 (Real.log c₂) / 2
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  set L₀ : ℝ := max 2 (4 * Δ * max 0 (-Real.log c₁))
  set K₁ : ℝ := (r : ℝ) / 4
  set K₂ : ℝ := 3 * (r : ℝ)
  set M₁ : ℝ := K₁ * c₁ * A₁
  set M₂ : ℝ := K₂ * c₂ * A₂
  have hK₁ : 0 < K₁ := by positivity
  have hK₁₂ : K₁ ≤ K₂ := by dsimp [K₁, K₂]; linarith
  have hM₁ : 0 < M₁ := by positivity
  have hM₁₂ : M₁ ≤ M₂ := by
    have hA : A₁ ≤ A₂ := by
      have h1 : 1 / (4 * Δ) ≤ 3 / (2 * Δ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h2 : 0 ≤ max 0 (Real.log c₂) / 2 := by positivity
      dsimp [A₁, A₂]; linarith
    exact mul_le_mul (mul_le_mul hK₁₂ hc₂ hc₁.le (by positivity)) hA hA₁.le (by positivity)
  have hL₀2 : 2 ≤ L₀ := le_max_left 2 _
  have hδ₀_mem : Real.exp (-L₀) ∈ Set.Ioc 0 (Real.exp (-2)) :=
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩
  refine ⟨Real.exp (-L₀), hδ₀_mem, K₁, K₂, M₁, M₂, hK₁, hK₁₂, hM₁, hM₁₂,
    fun {δ} hδ0 hδle {n} hn4r hnc₁ hnc₂ ↦ ?_⟩
  have hδe : δ ≤ Real.exp (-2) := hδle.trans hδ₀_mem.2
  have hδ1 : δ < 1 := hδe.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hL_ge : L₀ ≤ Real.log (1 / δ) := le_log_one_div_of_le_exp_neg hδ0 hδle
  have hn2 : 2 ≤ n := by nlinarith [Nat.one_le_pow 2 r hr]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hopt_pos : 0 < hcOptParam s μ p δ := hcOptParam_pos p hδ0 hδ1
  have hlog_ge : A₁ * Real.log (1 / δ) ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (mul_pos hc₁ hopt_pos) hnc₁
    rw [Real.log_mul hc₁.ne' hopt_pos.ne'] at h1
    have h2 : (1 / (2 * Δ)) * Real.log (1 / δ) ≤ Real.log (hcOptParam s μ p δ) :=
      log_hcOptParam_ge hs p hΔ hδ0 hδe
    have h3 : -Real.log c₁ ≤ A₁ * Real.log (1 / δ) := by
      have hL_log : 4 * Δ * max 0 (-Real.log c₁) ≤ Real.log (1 / δ) :=
        (le_max_right 2 _).trans hL_ge
      have hdiv : max 0 (-Real.log c₁) ≤ Real.log (1 / δ) / (4 * Δ) :=
        (le_div_iff₀ (by positivity : 0 < 4 * Δ)).mpr (by linarith)
      exact (le_max_right 0 (-Real.log c₁)).trans
        (hdiv.trans_eq (by rw [show A₁ = 1 / (4 * Δ) from rfl]; ring))
    have h2' : 2 * A₁ * Real.log (1 / δ) ≤ Real.log (hcOptParam s μ p δ) := by
      refine h2.trans_eq' ?_
      rw [show A₁ = 1 / (4 * Δ) from rfl]
      field_simp [hΔ.ne']; ring
    linarith
  have hlog_le : Real.log (n : ℝ) ≤ A₂ * Real.log (1 / δ) := by
    obtain ⟨hlog2, _, _⟩ := log_one_div_ge_two_and_log_log_le hδ0 hδe
    have h1 := Real.log_le_log hn_pos hnc₂
    rw [Real.log_mul hc₂_pos.ne' hopt_pos.ne'] at h1
    have h2 : Real.log (hcOptParam s μ p δ) ≤ (3 / (2 * Δ)) * Real.log (1 / δ) :=
      log_hcOptParam_le hs p hp hΔ hδ0 hδe
    have h3 : Real.log c₂ ≤ (max 0 (Real.log c₂) / 2) * Real.log (1 / δ) := by
      have hmax : Real.log c₂ ≤ max 0 (Real.log c₂) := le_max_right 0 _
      have hL_half : 1 ≤ Real.log (1 / δ) / 2 := by linarith
      nlinarith [le_max_left (0 : ℝ) (Real.log c₂)]
    dsimp [A₂]; linarith
  have hcard_ge := card_hyperbolicCross_ge hr hn4r
  have hcard_le := card_hyperbolicCross_le hr hn2
  have hL_pos : 0 < Real.log (1 / δ) := by linarith
  have hM₁_le : M₁ * hcInfoParam s μ p δ ≤ ((hyperbolicCross r n).card : ℝ) := by
    have hmul := mul_le_mul hnc₁ hlog_ge (by positivity) (by positivity)
    have h1 : M₁ * hcInfoParam s μ p δ ≤ K₁ * ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [← hcOptParam_mul_log_eq_hcInfoParam hδ0 hδ1 hΔ.ne']
      calc M₁ * (hcOptParam s μ p δ * Real.log (1 / δ))
          = K₁ * ((c₁ * hcOptParam s μ p δ) * (A₁ * Real.log (1 / δ))) := by
              rw [show M₁ = K₁ * c₁ * A₁ from rfl]; ring
        _ ≤ K₁ * ((n : ℝ) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hmul hK₁.le
    exact h1.trans (hcard_ge.trans_eq' (by rw [show K₁ = (r : ℝ) / 4 from rfl]; ring))
  have hM₂_ge : ((hyperbolicCross r n).card : ℝ) ≤ M₂ * hcInfoParam s μ p δ := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hmul := mul_le_mul hnc₂ hlog_le hlog_nn (by positivity)
    have h2 : K₂ * ((n : ℝ) * Real.log (n : ℝ)) ≤ M₂ * hcInfoParam s μ p δ := by
      rw [← hcOptParam_mul_log_eq_hcInfoParam hδ0 hδ1 hΔ.ne']
      calc K₂ * ((n : ℝ) * Real.log (n : ℝ))
          ≤ K₂ * ((c₂ * hcOptParam s μ p δ) * (A₂ * Real.log (1 / δ))) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = M₂ * (hcOptParam s μ p δ * Real.log (1 / δ)) := by
            rw [show M₂ = K₂ * c₂ * A₂ from rfl]; ring
    exact (hcard_le.trans_eq (by rw [show K₂ = 3 * (r : ℝ) from rfl]; ring)).trans h2
  exact ⟨hcard_ge.trans_eq' (by rw [show K₁ = (r : ℝ) / 4 from rfl]; ring),
    hcard_le.trans_eq (by rw [show K₂ = 3 * (r : ℝ) from rfl]; ring),
    hM₁_le, hM₂_ge⟩

/-- **Corollary 2.2**: For $r \ge 1$, $s \ge 1$, $1 \le p \le \infty$, and
$\mu > 2r - 1/s + 1/2$, for all sufficiently small $\delta > 0$ there exists a parameter
$n \ge 4 r^2$ (`2 ≤ n`) such that the hyperbolic-cross truncation method $\mathcal{D}_n^{(r,r)}$
simultaneously achieves $O\bigl(\mathrm{hcErrorRateL2}\; r\; s\; \mu\; p\; \delta\bigr)$ accuracy
in $L_2(Q)$ and satisfies $\mathrm{card}(\Gamma_n) \asymp n \ln n \asymp N_*(\delta)$. -/
theorem hc_algo_accuracy_and_card_L2 {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ δ₀ ∈ Set.Ioc 0 (Real.exp (-2)), ∃ C K₁ K₂ M₁ M₂ : ℝ,
      0 < C ∧ 0 < K₁ ∧ K₁ ≤ K₂ ∧ 0 < M₁ ∧ M₁ ≤ M₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∃ n : ℕ, 4 * r ^ 2 ≤ n ∧
          (∀ {f : L2Square}, InSmoothnessUnitBall s μ f →
            ∀ {fDelta : ℕ × ℕ → ℝ}, IsDeltaPerturbation p δ f fDelta →
              ‖mixedDerivL2 r f - hcTruncationL2 r n fDelta‖ ≤
                C * hcErrorRateL2 r s μ p δ) ∧
          K₁ * ((n : ℝ) * Real.log (n : ℝ)) ≤ ((hyperbolicCross r n).card : ℝ) ∧
          ((hyperbolicCross r n).card : ℝ) ≤ K₂ * ((n : ℝ) * Real.log (n : ℝ)) ∧
          M₁ * hcInfoParam s μ p δ ≤ ((hyperbolicCross r n).card : ℝ) ∧
          ((hyperbolicCross r n).card : ℝ) ≤ M₂ * hcInfoParam s μ p δ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hΔ : 0 < μ - invExp p + 1 / s := by linarith [invExp_le_one hp]
  obtain ⟨δ₁, hδ₁, hw⟩ := exists_hc_param_in_window (4 * r ^ 2) hs p hΔ
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨C, hC, hacc⟩ := hc_accuracy_L2 hr hs hμ hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨δ₂, hδ₂, K₁, K₂, M₁, M₂, hK₁, hK₁₂, hM₁, hM₁₂, hcard⟩ :=
    hc_card_asymp_of_param hr hs hμ hp (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨min δ₁ δ₂, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans hδ₁.2⟩,
    C, K₁, K₂, M₁, M₂, hC, hK₁, hK₁₂, hM₁, hM₁₂, fun {δ} hδ0 hδle ↦ ?_⟩
  obtain ⟨n, hn4r, hnc₁, hnc₂⟩ := hw hδ0 (hδle.trans (min_le_left _ _))
  have hn2 : 2 ≤ n := by nlinarith [Nat.one_le_pow 2 r hr]
  have hδe : δ ≤ Real.exp (-2) := hδle.trans ((min_le_left _ _).trans hδ₁.2)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcard hδ0 (hδle.trans (min_le_right _ _)) hn4r hnc₁ hnc₂
  exact ⟨n, hn4r, fun {f} hf {fDelta} hpert ↦ hacc hδ0 hδe hn2 hnc₁ hnc₂ hf hpert,
    hc1, hc2, hc3, hc4⟩

/-- Exact cardinality of the square box $\square_n = [r, n]^2$: $(n + 1 - r)^2$. -/
theorem card_boxDomain (r n : ℕ) : (boxDomain r n).card = (n + 1 - r) ^ 2 := by
  have hbox_eq : boxDomain r n = Finset.Icc r n ×ˢ Finset.Icc r n := by
    ext ⟨k, j⟩; simp only [mem_boxDomain_iff, Finset.mem_product, Finset.mem_Icc, and_assoc]
  rw [hbox_eq, Finset.card_product, Nat.card_Icc, sq]

/-- **Remark 2.5**: Standard square-box truncation
$\mathcal{D}_{\square_n}^{(r,r)}$ with
$n \asymp \delta^{-1 / (\mu + 2r - 2/p + 1/s + 1/2)}$ achieves $L_2(Q)$ accuracy
$O\bigl(\delta^{(\mu - 2r + 1/s - 1/2)/(\mu + 2r - 2/p + 1/s + 1/2)}\bigr)$ using
$\mathrm{card}(\square_n) \asymp n^2 \asymp \delta^{-2/(\mu + 2r - 2/p + 1/s + 1/2)}$
coefficients. -/
theorem box_accuracy_and_card_L2 {r : ℕ} (hr : 1 ≤ r) {s μ c₁ c₂ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C K₁ K₂ M₁ M₂ : ℝ, 0 < C ∧ 0 < K₁ ∧ K₁ ≤ K₂ ∧ 0 < M₁ ∧ M₁ ≤ M₂ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {n : ℕ}, 2 * r ≤ n →
        c₁ * boxOptParamL2 r s μ p δ ≤ (n : ℝ) → (n : ℝ) ≤ c₂ * boxOptParamL2 r s μ p δ →
        (∀ {f : L2Square}, InSmoothnessUnitBall s μ f →
          ∀ {fDelta : ℕ × ℕ → ℝ}, IsDeltaPerturbation p δ f fDelta →
            ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) fDelta‖ ≤
              C * δ ^ ((μ - 2 * (r : ℝ) + 1 / s - 1 / 2) /
                (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2))) ∧
          K₁ * (n : ℝ) ^ 2 ≤ ((boxDomain r n).card : ℝ) ∧
          ((boxDomain r n).card : ℝ) ≤ K₂ * (n : ℝ) ^ 2 ∧
          M₁ * δ ^ (-(2 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2))) ≤
            ((boxDomain r n).card : ℝ) ∧
          ((boxDomain r n).card : ℝ) ≤
            M₂ * δ ^ (-(2 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2))) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  set E₁ : ℝ := μ - 2 * (r : ℝ) + 1 / s - 1 / 2
  set E₂ : ℝ := 4 * (r : ℝ) + 1 - 2 * invExp p
  set Δb : ℝ := μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2
  have hE₁ : 0 < E₁ := by dsimp [E₁]; linarith
  have hE₂ : 0 < E₂ := by dsimp [E₂]; linarith [invExp_le_one hp]
  have hΔb : 0 < Δb := by dsimp [Δb]; linarith [invExp_le_one hp]
  have hsumE : E₁ + E₂ = Δb := by dsimp [E₁, E₂, Δb]; ring
  set C₁ : ℝ := boxTruncationErrConstL2 r s μ
  set C₂ : ℝ := (4 : ℝ) ^ (r + 3)
  have hμ' : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ := by linarith
  have hC₁ : 0 < C₁ := boxTruncationErrConstL2_pos hr hs hμ'
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set C : ℝ := C₁ * c₁ ^ (-E₁) + C₂ * c₂ ^ E₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, 1 / 4, 1, c₁ ^ 2 / 4, c₂ ^ 2, hC_pos, by norm_num, by norm_num,
    by positivity, ?_, fun {δ} hδ0 _hδ1 {n} hn2r hnc₁ hnc₂ ↦ ?_⟩
  · nlinarith [mul_self_nonneg c₁, show c₁ ^ 2 ≤ c₂ ^ 2 by nlinarith]
  · have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hopt_pos : 0 < boxOptParamL2 r s μ p δ := boxOptParamL2_pos r s μ p hδ0
    have hcard_eq : (boxDomain r n).card = (n + 1 - r) ^ 2 := card_boxDomain r n
    have hcard_cast : ((boxDomain r n).card : ℝ) = ((n + 1 - r : ℕ) : ℝ) ^ 2 := by
      rw [hcard_eq, Nat.cast_pow]
    have hlo_lin : (n : ℝ) / 2 ≤ ((n + 1 - r : ℕ) : ℝ) := by
      have : n ≤ 2 * (n + 1 - r) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n + 1 - r : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hhi_lin : ((n + 1 - r : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show n + 1 - r ≤ n by omega)
    have hcard_lo : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ ((boxDomain r n).card : ℝ) := by
      rw [hcard_cast]; nlinarith [pow_le_pow_left₀ (by positivity) hlo_lin 2]
    have hcard_hi : ((boxDomain r n).card : ℝ) ≤ 1 * (n : ℝ) ^ 2 := by
      rw [hcard_cast, one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hhi_lin 2
    have hopt_sq : boxOptParamL2 r s μ p δ ^ 2 = δ ^ (-(2 / Δb)) := by
      rw [boxOptParamL2_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]
      congr 1; push_cast; dsimp [Δb]; ring
    have hM₁_le : (c₁ ^ 2 / 4) * δ ^ (-(2 / Δb)) ≤ ((boxDomain r n).card : ℝ) := by
      have hnsq := pow_le_pow_left₀ (by positivity) hnc₁ 2
      rw [mul_pow, hopt_sq] at hnsq
      calc (c₁ ^ 2 / 4) * δ ^ (-(2 / Δb)) = (1 / 4) * (c₁ ^ 2 * δ ^ (-(2 / Δb))) := by ring
        _ ≤ (1 / 4) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnsq (by norm_num)
        _ ≤ ((boxDomain r n).card : ℝ) := hcard_lo
    have hM₂_ge : ((boxDomain r n).card : ℝ) ≤ c₂ ^ 2 * δ ^ (-(2 / Δb)) := by
      have hnsq := pow_le_pow_left₀ (Nat.cast_nonneg n) hnc₂ 2
      rw [mul_pow, hopt_sq] at hnsq
      exact hcard_hi.trans ((one_mul ((n : ℝ) ^ 2)).symm ▸ hnsq)
    refine ⟨fun {f} hf {fDelta} hpert ↦ ?_, hcard_lo, hcard_hi, hM₁_le, hM₂_ge⟩
    have htri : ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) fDelta‖ ≤
        ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) (coeffSeq f)‖ +
          ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
            truncationMethodL2 r (boxDomain r n) fDelta‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) (coeffSeq f))
          (truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
            truncationMethodL2 r (boxDomain r n) fDelta)
    have hbox_err := box_truncation_error_L2 hr hn2 hs hμ' hf.1
    have hbox_pert := box_perturbation_error_L2 hr hn1 hp f fDelta hpert
    simp only [← invExp_def] at hbox_pert
    have htrunc_b : boxOptParamL2 r s μ p δ ^ (-E₁) = δ ^ (E₁ / Δb) := by
      rw [boxOptParamL2_def, ← Real.rpow_mul hδ0.le]
      congr 1; dsimp [Δb]; ring
    have hpert_b : δ * boxOptParamL2 r s μ p δ ^ E₂ = δ ^ (E₁ / Δb) := by
      rw [boxOptParamL2_def, ← Real.rpow_mul hδ0.le]
      conv_lhs => lhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      congr 1
      have hΔb_eq : μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2 = Δb := rfl
      have hsum0 : E₁ + E₂ ≠ 0 := by rw [hsumE]; exact hΔb.ne'
      rw [hΔb_eq, ← hsumE]
      field_simp [hsum0]; ring
    have ht1 : C₁ * smoothnessNorm s μ f * (n : ℝ) ^ (-E₁) ≤
        (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) := by
      have hn_rpow : (n : ℝ) ^ (-E₁) ≤ (c₁ * boxOptParamL2 r s μ p δ) ^ (-E₁) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hopt_pos) hnc₁ (by linarith)
      rw [Real.mul_rpow hc₁.le hopt_pos.le, htrunc_b] at hn_rpow
      have hsm : C₁ * smoothnessNorm s μ f ≤ C₁ := by nlinarith [hf.2]
      calc C₁ * smoothnessNorm s μ f * (n : ℝ) ^ (-E₁)
          ≤ C₁ * (c₁ ^ (-E₁) * δ ^ (E₁ / Δb)) :=
            mul_le_mul hsm hn_rpow (by positivity) hC₁.le
        _ = (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) := by ring
    have ht2 : C₂ * δ * (n : ℝ) ^ E₂ ≤ (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) := by
      have hn_rpow : (n : ℝ) ^ E₂ ≤ (c₂ * boxOptParamL2 r s μ p δ) ^ E₂ :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hnc₂ hE₂.le
      rw [Real.mul_rpow hc₂_pos.le hopt_pos.le] at hn_rpow
      calc C₂ * δ * (n : ℝ) ^ E₂
          ≤ C₂ * δ * (c₂ ^ E₂ * boxOptParamL2 r s μ p δ ^ E₂) :=
            mul_le_mul_of_nonneg_left hn_rpow (by positivity)
        _ = (C₂ * c₂ ^ E₂) * (δ * boxOptParamL2 r s μ p δ ^ E₂) := by ring
        _ = (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) := by rw [hpert_b]
    have hbox_err' : ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) (coeffSeq f)‖ ≤
        (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) :=
      (hbox_err.trans_eq (by rw [show -μ + 2 * (r : ℝ) + 1 / 2 - 1 / s = -E₁ by
        dsimp [E₁]; ring])).trans ht1
    have hbox_pert' : ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
        truncationMethodL2 r (boxDomain r n) fDelta‖ ≤ (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) :=
      (hbox_pert.trans_eq (by rfl)).trans ht2
    calc ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) fDelta‖
        ≤ ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) (coeffSeq f)‖ +
            ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
              truncationMethodL2 r (boxDomain r n) fDelta‖ := htri
      _ ≤ (C₁ * c₁ ^ (-E₁)) * δ ^ (E₁ / Δb) + (C₂ * c₂ ^ E₂) * δ ^ (E₁ / Δb) :=
          add_le_add hbox_err' hbox_pert'
      _ = C * δ ^ (E₁ / Δb) := by rw [show C = C₁ * c₁ ^ (-E₁) + C₂ * c₂ ^ E₂ from rfl]; ring

/-- **Remark 2.5, comparison of exponents**: for $r \ge 1$, $s \ge 1$,
$1 \le p \le \infty$, and $\mu > 2r - 1/s + 1/2$, the hyperbolic-cross method achieves a strictly
larger $\delta$-convergence exponent (higher accuracy as $\delta \to 0^+$) and a strictly smaller
cardinality exponent (fewer perturbed Fourier–Legendre coefficients as $\delta \to 0^+$) than the
standard square-box truncation method. -/
theorem hc_vs_box_exponents_L2 {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2) <
        (μ - 2 * (r : ℝ) + 1 / s - 1 / 2) / (μ - invExp p + 1 / s) ∧
      1 / (μ - invExp p + 1 / s) < 2 / (μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have h1s_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hp1 : invExp p ≤ 1 := invExp_le_one hp
  have hnum : 0 < μ - 2 * (r : ℝ) + 1 / s - 1 / 2 := by linarith
  have hΔhc : 0 < μ - invExp p + 1 / s := by linarith
  have hΔbox : 0 < μ + 2 * (r : ℝ) - 2 * invExp p + 1 / s + 1 / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hΔbox hΔhc]
    nlinarith
  · rw [div_lt_div_iff₀ hΔhc hΔbox]
    linarith

end Papers.arxiv_2407_03327
