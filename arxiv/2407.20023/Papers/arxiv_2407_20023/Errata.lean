module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Parameters

import PaperLib.NumberTheory.Analytic.HarperSplitting
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2407.20023v1`

Constructive Lean 4 counterexamples on the genuine definitions of `Papers.arxiv_2407_20023` for
the four classes of statement and formula discrepancies identified in
`main.tex` (`arXiv:2407.20023v1`) (see also
`Papers.arxiv_2407_20023.ErrataPartition` for additional counterexamples on line 171's cutoff
exponential bound, the non-reality of the prime-square sum in Lemmas 3 and 4, and Lemma 2 part 1
for small $c_3$):

1. **Sign and parameter discrepancies in exponential constraints**:
   - `erratum_lemma1_pos_exp_ge_four`: the positive-exponent inequality
     $(k a^2 / (a - 1)) \exp(c_2 k (1 - c_3)) < 1 / 4$ never holds for $c_1 > 1$, $c_2 \ge 0$,
     $c_3 < 1$, and $k \ge 1$ (since the left-hand side is always at least $4$).
   - `erratum_sec4_a_neg`: using $a = c_1^{1 - c_4}$ yields $0 < a < 1$, making
     $(k a^2 / (a - 1)) \exp(-a k (1 - c_4))$ negative and distinct from $c_1^{1 - c_3}$.
2. **Optimization parameter and $c_4$-exponent discrepancies**:
   - `erratum_sec4_tao_params_ratio_eq_two`: at $(c_1, c_2, c_3) =
     (1.38, 18.63, 0.56)$, $c_2 / b = 2$ (not $> 2$) and $(c_2 - \log c_1) / b < 2$.
   - `erratum_sec4_tao_b_not_minimal`: $b(1.38, 0.7) < b(1.38, 0.56)$.
   - `erratum_lemma2_proof_c4_gap`: at $(1.38, 0.56)$,
     $c_4 = 27 / 4 < 25 / 3 = (2 c_3 - 1)^{-1} < 23 / 2 = c_1 / (2 c_3 - 1) <
     c_1 / (2 c_3 - 1) + 1$ (reflecting the factor-of-$2$ discrepancy between $4 c_3 - 2$ and
     $2 c_3 - 1$ in the proof of Lemma 2).
   - `erratum_lemma2_small_c3_satisfies_line117`: verifies that $(c_1, c_2, c_3) =
     (6 / 5, 1, 1 / 10)$ satisfies all literal hypotheses of `main.tex` lines 117–119 with
     $0 < c_3 < 1 / 2$ and $c_4 = 1 / 4 > 0$ (while failing Lemma 2 part 1 in
     `ErrataPartition.lean`).
3. **Omitted $2k$ multiplier on the prime-square sum**:
   - `erratum_lemma3_missing_factor_one`, `erratum_lemma3_missing_factor_two`, and
     `erratum_lemma3_lemma4_missing_factor_of_pos`: construct explicit points
     $t \in \mathcal{T}_{k, T}$ (and $\mathcal{T}_{\mathrm{full}}$) at $k = 1, 2$ where
     $\mathrm{Re}\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}} > 0$, so omitting the factor $2k$
     strictly underestimates the exponential integrand.
4. **Upper-tail, first-integral, and $\mathcal{I}_{k, T}$ unboundedness discrepancies in
   Section 2**:
   - `erratum_d3_fourth_integral_fails`: at $k = 10$,
     $T = \exp(\exp((10000 \cdot 10)^2))$, and every $b_3 > 0$, the integral over
     $[T_3, \exp(33(2k + 1))]$ strictly exceeds both upper bounds asserted in Section 2.
   - `erratum_d3_first_integral_coeff`: at $k = 2$ and
     $T = \exp(\exp((10000 \cdot 2)^2))$, the exact integral
     $\int_{-\infty}^{T_1} e^{2kV} T\,dV = \frac{T}{2k} e^{2T_1 k}$ strictly exceeds
     $\frac{T}{2 T_1} e^{2 T_1 k}$.
   - `erratum_harperIndex_unbounded`: for all $c_1 > 1$, $\mathcal{I}_{k, T} \to
     \infty$ as $T \to \infty$, so $C(k)$ on line 168 is $T$-independent only when omitting the
     spurious factor $\mathcal{I}$ from line 153.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- `erratum_lemma1_pos_exp_ge_four`, `erratum_sec4_a_neg`.
- `erratum_sec4_tao_params_ratio_eq_two`, `erratum_sec4_tao_b_not_minimal`,
  `erratum_lemma2_proof_c4_gap`, `erratum_lemma2_small_c3_satisfies_line117`.
- `volume_Icc_sdiff_harperSetTFull_le`, `erratum_lemma3_missing_factor_one`,
  `erratum_lemma3_missing_factor_two`, `erratum_lemma3_lemma4_missing_factor_of_pos`.
- `erratum_d3_fourth_integral_fails`, `erratum_d3_first_integral_coeff`,
  `erratum_harperIndex_unbounded`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Line 106 and lines 350, 353 (`Section 4`): Erratum 1 declarations.
- Lines 117–119, 326 and lines 357–361 (`Section 4`): Erratum 2 declarations.
- Line 128 and line 136: Erratum 3 declarations.
- Lines 153, 168, 196, and 244–247 (`Section 2`, $D_3(k)$ bounds and $\mathcal{I}_{k, T}$):
  Erratum 4 declarations.

## Formalization Notes

All statements in this module document explicit formal counterexamples to the source discrepancies
listed above.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2407_20023

private lemma two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le n
  have h2 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  linarith

private lemma twentySeven_tenths_pow_le_exp_nat (n : ℕ) :
    (27 / 10 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (27 / 10 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  have h2 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  linarith

private lemma harperIndex_le_of_lt {c₁ c₂ k T : ℝ} {n : ℕ}
    (hc₁ : 1 < c₁) (hT : Real.exp 1 < T)
    (hlt : Real.exp (-c₂ * k) < harperBeta c₁ T n) :
    harperIndex c₁ c₂ k T ≤ n := by
  by_contra hgt
  have hle : n ≤ harperIndex c₁ c₂ k T - 1 := by omega
  have hmono := (harperBeta_strictMono hc₁ hT).monotone hle
  linarith [harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT]

/-! ### Erratum 1: Sign and Cutoff Discrepancies -/

/-- Counterexample for the positive exponential sign in Lemma 1 (`line 106` of
`arXiv:2407.20023v1`): for all $c_1 > 1$, $c_2 \ge 0$, $c_3 < 1$, and $k \ge 1$, setting
$a = c_1^{1 - c_3}$ gives $(k a^2 / (a - 1)) \exp(c_2 k (1 - c_3)) \ge 4$, so $< 1 / 4$ fails. -/
theorem erratum_lemma1_pos_exp_ge_four {c₁ c₂ c₃ k : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : c₃ < 1) (hk : 1 ≤ k) :
    let a : ℝ := c₁ ^ (1 - c₃)
    4 ≤ (k * a ^ 2 / (a - 1)) * Real.exp (c₂ * k * (1 - c₃)) ∧
      ¬ ((k * a ^ 2 / (a - 1)) * Real.exp (c₂ * k * (1 - c₃)) < 1 / 4) := by
  intro a
  have ha : 1 < a := Real.one_lt_rpow hc₁ (by linarith)
  have ha_sub : 0 < a - 1 := by linarith
  have hquad : 4 ≤ a ^ 2 / (a - 1) := by
    rw [le_div_iff₀ ha_sub]
    nlinarith [sq_nonneg (a - 2)]
  have hk_mul : 4 ≤ k * a ^ 2 / (a - 1) := by
    rw [mul_div_assoc]
    have h1 : 4 ≤ 1 * (a ^ 2 / (a - 1)) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hk (by linarith))
  have hexp : 1 ≤ Real.exp (c₂ * k * (1 - c₃)) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hc₂ (by linarith)) (by linarith))
  have hge : 4 ≤ (k * a ^ 2 / (a - 1)) * Real.exp (c₂ * k * (1 - c₃)) := by
    have h1 : 4 * 1 ≤ (k * a ^ 2 / (a - 1)) * Real.exp (c₂ * k * (1 - c₃)) :=
      mul_le_mul hk_mul hexp zero_le_one (by linarith)
    linarith
  exact ⟨hge, by linarith⟩

/-- Counterexample for the Section 4 definition $a = c_1^{1 - c_4}$ (`lines 350, 353` of
`arXiv:2407.20023v1`): whenever $c_1 > 1$, $1 / 2 < c_3 < 1$, and $k > 0$, one has $0 < a < 1$,
so $(k a^2 / (a - 1)) \exp(-a k (1 - c_4)) < 0$ and $a \ne c_1^{1 - c_3}$. -/
theorem erratum_sec4_a_neg {c₁ c₃ k : ℝ}
    (hc₁ : 1 < c₁) (hc₃_lo : 1 / 2 < c₃) (hc₃_hi : c₃ < 1) (hk : 0 < k) :
    let a : ℝ := c₁ ^ (1 - harperC4 c₁ c₃)
    (0 < a ∧ a < 1) ∧
      (k * a ^ 2 / (a - 1)) * Real.exp (-a * k * (1 - harperC4 c₁ c₃)) < 0 ∧
      a ≠ harperParamA c₁ c₃ := by
  intro a
  have hc₄_gt : 1 < harperC4 c₁ c₃ := by
    rw [harperC4_def]
    linarith [div_pos (by linarith : 0 < c₁) (by linarith : 0 < 4 * c₃ - 2)]
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have ha_lt : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hc₁ (by linarith)
  have hneg : (k * a ^ 2 / (a - 1)) * Real.exp (-a * k * (1 - harperC4 c₁ c₃)) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (mul_pos hk (sq_pos_of_pos ha_pos))
      (by linarith)) (Real.exp_pos _)
  have hA_gt : 1 < harperParamA c₁ c₃ := by
    rw [harperParamA_def]
    exact Real.one_lt_rpow hc₁ (by linarith)
  exact ⟨⟨ha_pos, ha_lt⟩, hneg, by linarith⟩

/-! ### Erratum 2: Optimization Parameter and `Lemma 2` Gaps -/

/-- Counterexample for $c_2 / b > 2$ (`lines 357–361` of `arXiv:2407.20023v1`) at the reported
optimum $(c_1, c_2, c_3) = (138 / 100, 1863 / 100, 56 / 100)$: the ratio equals $2$ exactly, and
$(c_2 - \log c_1) / b < 2$. -/
theorem erratum_sec4_tao_params_ratio_eq_two :
    let c₁ : ℝ := 138 / 100
    let c₂ : ℝ := 1863 / 100
    let c₃ : ℝ := 56 / 100
    c₂ / harperParamB c₁ c₃ = 2 ∧ ¬ (2 < c₂ / harperParamB c₁ c₃) ∧
      (c₂ - Real.log c₁) / harperParamB c₁ c₃ < 2 := by
  intro c₁ c₂ c₃
  have hb : harperParamB c₁ c₃ = 1863 / 200 := by
    rw [harperParamB_def, harperC4_def]
    dsimp [c₁, c₃]; norm_num
  have hratio : c₂ / harperParamB c₁ c₃ = 2 := by
    rw [hb]; dsimp [c₂]; norm_num
  have hlog_pos : 0 < Real.log c₁ := Real.log_pos (by dsimp [c₁]; norm_num)
  have hb_pos : 0 < harperParamB c₁ c₃ := by rw [hb]; norm_num
  have hsub : (c₂ - Real.log c₁) / harperParamB c₁ c₃ < 2 := by
    rw [← hratio]
    exact div_lt_div_of_pos_right (by linarith) hb_pos
  exact ⟨hratio, by linarith, hsub⟩

/-- Counterexample for the minimality claim at $(c_1, c_3) = (1.38, 0.56)$ (`lines 357–361` of
`arXiv:2407.20023v1`): $b(1.38, 0.7) < b(1.38, 0.56)$. -/
theorem erratum_sec4_tao_b_not_minimal :
    harperParamB (138 / 100) (7 / 10) < harperParamB (138 / 100) (56 / 100) := by
  rw [harperParamB_def, harperC4_def, harperParamB_def, harperC4_def]
  norm_num

/-- Comparison at $(c_1, c_3) = (138 / 100, 56 / 100)$ illustrating the factor-of-$2$ discrepancy
between $c_4 = c_1 / (4 c_3 - 2) + 1 = 27 / 4$, $(2 c_3 - 1)^{-1} = 25 / 3$, and
$c_1 / (2 c_3 - 1) = 23 / 2$ in the proof of Lemma 2 (`line 326` of `arXiv:2407.20023v1`), where
the stated Markov bound omits $c_3$. -/
theorem erratum_lemma2_proof_c4_gap :
    let c₁ : ℝ := 138 / 100
    let c₃ : ℝ := 56 / 100
    harperC4 c₁ c₃ = 27 / 4 ∧
      c₁ / (2 * c₃ - 1) = 23 / 2 ∧
      harperC4 c₁ c₃ < (2 * c₃ - 1)⁻¹ ∧
      harperC4 c₁ c₃ < c₁ / (2 * c₃ - 1) ∧
      harperC4 c₁ c₃ < c₁ / (2 * c₃ - 1) + 1 ∧
      c₁ < harperC4 c₁ c₃ := by
  intro c₁ c₃
  rw [harperC4_def]
  dsimp [c₁, c₃]
  norm_num

/-- Verification that $(c_1, c_2, c_3) = (6 / 5, 1, 1 / 10)$ satisfies all literal parameter
hypotheses of Lemma 2 (`lines 117–119` of `arXiv:2407.20023v1`) — including $c_1 > 1$, $c_2 > 0$,
$0 < c_3 < 1 / 2$, $\log c_1 < c_1 / 2$, $c_4 = 1 / 4 > 0$, $c_2 / (c_1 c_4) = 10 / 3 > 2$, and
$\mathcal{I} - j \le (1 / \beta_j) / \log c_1$ for all $1 \le j < \mathcal{I}$ — even though
$c_3 < 1 / 2$ (and `erratum_lemma2_zero_small_c3` disproves Lemma 2 part 1 for this triple). -/
theorem erratum_lemma2_small_c3_satisfies_line117 :
    let c₁ : ℝ := 6 / 5
    let c₂ : ℝ := 1
    let c₃ : ℝ := 1 / 10
    1 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ c₃ < 1 / 2 ∧
      Real.log c₁ < c₁ / 2 ∧
      harperC4 c₁ c₃ = 1 / 4 ∧
      0 < harperC4 c₁ c₃ ∧
      2 < c₂ / harperParamB c₁ c₃ ∧
      ∀ k : ℝ, 1 ≤ k → ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Finset.Ico 1 (harperIndex c₁ c₂ k T),
          ((harperIndex c₁ c₂ k T - j : ℕ) : ℝ) ≤
            (1 / harperBeta c₁ T j) / Real.log c₁ := by
  intro c₁ c₂ c₃
  have hc₁ : 1 < c₁ := by dsimp [c₁]; norm_num
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; norm_num
  have hlog_lt : Real.log c₁ < c₁ / 2 := by
    have h1 : Real.log c₁ ≤ c₁ - 1 := Real.log_le_sub_one_of_pos hc₁_pos
    dsimp [c₁] at h1 ⊢; linarith
  have hc₄ : harperC4 c₁ c₃ = 1 / 4 := by
    rw [harperC4_def]; dsimp [c₁, c₃]; norm_num
  have hratio : 2 < c₂ / harperParamB c₁ c₃ := by
    rw [harperParamB_def, hc₄]; dsimp [c₁, c₂]; norm_num
  refine ⟨hc₁, by dsimp [c₂]; norm_num, by dsimp [c₃]; norm_num, by dsimp [c₃]; norm_num,
    hlog_lt, hc₄, by linarith, hratio, fun k hk T hT_ge j hj ↦ ?_⟩
  have hT_gt_e : Real.exp 1 < T := by
    have h1 : (1 : ℝ) < Real.exp ((10000 * k) ^ 2) :=
      Real.one_lt_exp_iff.mpr (by nlinarith)
    exact (Real.exp_lt_exp.mpr h1).trans_le hT_ge
  have hβI_le : harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ 1 := by
    set I : ℕ := harperIndex c₁ c₂ k T
    by_cases hI1 : I = 1
    · rw [hI1, harperBeta_succ, pow_zero]
      have hlogT_ge : Real.exp ((10000 * k) ^ 2) ≤ Real.log T :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_ge)
      have hu_ge : (10000 * k) ^ 2 ≤ Real.log (Real.log T) :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogT_ge)
      have hu_ge1 : (1 : ℝ) ≤ Real.log (Real.log T) := by nlinarith
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    · have hI2 : 2 ≤ I := by
        have := one_le_harperIndex c₁ c₂ k T; omega
      have hsub := harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT_gt_e
      have hrat : harperBeta c₁ T I = c₁ * harperBeta c₁ T (I - 1) := by
        have hr := harperBeta_ratio c₁ T (by omega : 1 ≤ I - 1)
        rwa [Nat.sub_add_cancel (by omega)] at hr
      have hexp_le : Real.exp (-c₂ * k) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by dsimp [c₂]; linarith)
      have hc₁_exp : c₁ * Real.exp (-1) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
        dsimp [c₁]; linarith [Real.exp_one_gt_two]
      calc harperBeta c₁ T I = c₁ * harperBeta c₁ T (I - 1) := hrat
        _ ≤ c₁ * Real.exp (-c₂ * k) := mul_le_mul_of_nonneg_left hsub hc₁_pos.le
        _ ≤ c₁ * Real.exp (-1) := mul_le_mul_of_nonneg_left hexp_le hc₁_pos.le
        _ ≤ 1 := hc₁_exp
  obtain ⟨hj1, hjI⟩ := Finset.mem_Ico.mp hj
  exact harperIndex_sub_le_inv_div hc₁ hT_gt_e hβI_le hj1 (by omega)

/-! ### Erratum 3: Omitted $2k$ Factor in Lemmas 3 and 4 -/

private noncomputable def primeSqSum (T t : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
    ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)

private noncomputable def primeSqCos (T t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
    (1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ))

private lemma continuous_primeSqCos (T : ℝ) : Continuous (primeSqCos T) := by
  rw [show primeSqCos T = fun t ↦ ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
      (1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ)) from funext fun _ ↦ rfl]
  fun_prop

private lemma primeSqSum_re_eq (T t : ℝ) : (primeSqSum T t).re = primeSqCos T t := by
  rw [primeSqSum, Complex.re_sum, primeSqCos]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime := (Nat.mem_primesBelow.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hcpow : (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
      (p : ℂ) * (p : ℂ) ^ (2 * (t : ℂ) * Complex.I) := by
    rw [Complex.cpow_add _ _ hp_ne, Complex.cpow_one]
  have hexp : ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
      ((1 / (2 * (p : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(2 * t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [hcpow, div_mul_eq_div_div, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    push_cast
    congr 1
    · ring
    · congr 1; ring
  rw [hexp, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, sub_zero, add_zero, zero_mul, Real.cos_neg]

private lemma meisselMertensConstant_le_thirtyTwo : EulerProduct.meisselMertensConstant ≤ 32 := by
  have hm :=
    abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (x := 2) le_rfl)
  have hsum2 : EulerProduct.mertensSecondSum 2 = 1 / 2 := by
    rw [EulerProduct.mertensSecondSum_eq]
    have hfl : Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} := by
      rw [show (⌊(2 : ℝ)⌋₊ : ℕ) = 2 by norm_num]
      decide
    rw [hfl, Finset.sum_singleton]
    norm_num
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr Real.exp_one_gt_two
  have hloglog : -1 < Real.log (Real.log 2) := by
    have h1 : Real.log (1 / 2 : ℝ) < Real.log (Real.log 2) :=
      Real.log_lt_log (by norm_num) hlog2_gt
    rw [one_div, Real.log_inv] at h1
    linarith
  have h15 : 15 / Real.log 2 < 30 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith [hm.1, hsum2]

private lemma sum_inv_primesBelow_log_le {T : ℝ}
    (hT_lo : Real.exp (Real.exp ((10 : ℝ) ^ 8)) ≤ T)
    (hT_hi : T ≤ Real.exp (Real.exp (4 * (10 : ℝ) ^ 8))) :
    ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1), (1 : ℝ) / (p : ℝ) ≤ 62 := by
  have hlogT_ge : Real.exp ((10 : ℝ) ^ 8) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_lo)
  have hlogT_le : Real.log T ≤ Real.exp (4 * (10 : ℝ) ^ 8) :=
    (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hT_lo) hT_hi).trans_eq (Real.log_exp _)
  have hlog2T_ge : (10 : ℝ) ^ 8 ≤ Real.log (Real.log T) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogT_ge)
  have hlog2T_le : Real.log (Real.log T) ≤ 4 * (10 : ℝ) ^ 8 :=
    (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlogT_ge) hlogT_le).trans_eq
      (Real.log_exp _)
  have hlog3T_lt : Real.log (Real.log (Real.log T)) < 29 := by
    have h29 : 4 * (10 : ℝ) ^ 8 < (2 : ℝ) ^ 29 := by norm_num
    have hexp29 : (2 : ℝ) ^ 29 < Real.exp ((29 : ℕ) : ℝ) :=
      lt_of_lt_of_le (by norm_num : (2 : ℝ) ^ 29 < (27 / 10 : ℝ) ^ 29)
        (twentySeven_tenths_pow_le_exp_nat 29)
    rw [Nat.cast_ofNat] at hexp29
    exact (Real.log_lt_iff_lt_exp (by linarith)).mpr (hlog2T_le.trans_lt (h29.trans hexp29))
  have hlogT_ge2 : 2 ≤ Real.log T := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    have h2 : Real.exp 1 ≤ Real.exp ((10 : ℝ) ^ 8) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hmert := AnalyticNumberTheory.sum_inv_primes_le hlogT_ge2
  have h15 : 15 / Real.log (Real.log T) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith [meisselMertensConstant_le_thirtyTwo]

private lemma abs_primeSqCos_le {T : ℝ} (hT_lo : Real.exp (Real.exp ((10 : ℝ) ^ 8)) ≤ T)
    (hT_hi : T ≤ Real.exp (Real.exp (4 * (10 : ℝ) ^ 8))) (t : ℝ) :
    |primeSqCos T t| ≤ 31 := by
  have hsum_le := sum_inv_primesBelow_log_le hT_lo hT_hi
  have htri : |primeSqCos T t| ≤
      (1 / 2 : ℝ) * ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1), (1 : ℝ) / (p : ℝ) := by
    rw [primeSqCos, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (by positivity),
      show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) by ring]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  linarith

private lemma abs_integral_cos_mul_le {ω a b : ℝ} (hω : ω ≠ 0) :
    |∫ t in a..b, Real.cos (ω * t)| ≤ 2 / |ω| := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id' t).const_mul ω).sin.div_const ω
    refine hd.congr_deriv ?_
    simp [mul_div_cancel_right₀ _ hω]
  have hcont : Continuous fun t : ℝ ↦ Real.cos (ω * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b),
    ← sub_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  calc |Real.sin (ω * b) - Real.sin (ω * a)|
      ≤ |Real.sin (ω * b)| + |Real.sin (ω * a)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

private lemma two_mul_log_two_gt_one : 1 < 2 * Real.log 2 := by
  have h : Real.exp 1 < (2 : ℝ) ^ 2 := Real.exp_one_lt_d9.trans (by norm_num)
  rw [← Real.log_lt_log_iff (Real.exp_pos 1) (by positivity), Real.log_exp, Real.log_pow] at h
  norm_num at h
  exact h

private lemma abs_integral_primeSqCos_le {T : ℝ}
    (hT_lo : Real.exp (Real.exp ((10 : ℝ) ^ 8)) ≤ T)
    (hT_hi : T ≤ Real.exp (Real.exp (4 * (10 : ℝ) ^ 8))) :
    |∫ t in T..(2 * T), primeSqCos T t| ≤ 62 := by
  have hint_sum : ∫ t in T..(2 * T), primeSqCos T t =
      ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
        (1 / (2 * (p : ℝ))) * ∫ t in T..(2 * T), Real.cos (2 * Real.log (p : ℝ) * t) := by
    rw [show (fun t : ℝ ↦ primeSqCos T t) =
        fun t ↦ ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
          (1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ)) from funext fun _ ↦ rfl]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦
      (Continuous.intervalIntegrable (by fun_prop) T (2 * T))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 2 with t; ring_nf
  have hterm : ∀ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
      |(1 / (2 * (p : ℝ))) * ∫ t in T..(2 * T), Real.cos (2 * Real.log (p : ℝ) * t)| ≤
        (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have hlog2_le : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge2
    have hω_gt : 1 < 2 * Real.log (p : ℝ) := by linarith [two_mul_log_two_gt_one]
    have hcos :=
      abs_integral_cos_mul_le (a := T) (b := 2 * T) (by linarith : 2 * Real.log (p : ℝ) ≠ 0)
    rw [abs_of_pos (by linarith : 0 < 2 * Real.log (p : ℝ))] at hcos
    have hcos2 : |∫ t in T..(2 * T), Real.cos (2 * Real.log (p : ℝ) * t)| ≤ 2 :=
      hcos.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (2 * (p : ℝ))) * |∫ t in T..(2 * T), Real.cos (2 * Real.log (p : ℝ) * t)|
        ≤ (1 / (2 * (p : ℝ))) * 2 := mul_le_mul_of_nonneg_left hcos2 (by positivity)
      _ = 1 / (p : ℝ) := by field_simp
  rw [hint_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hterm).trans (sum_inv_primesBelow_log_le hT_lo hT_hi))

private lemma log_cube_le_div_hundred {T : ℝ} (hT_lo : Real.exp (Real.exp ((10 : ℝ) ^ 8)) ≤ T) :
    (Real.log T) ^ 3 ≤ T / 1000 := by
  have hlogT_ge : Real.exp ((10 : ℝ) ^ 8) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_lo)
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_lo
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  set u : ℝ := Real.log (Real.log T)
  have hu_ge : (10 : ℝ) ^ 8 ≤ u :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogT_ge)
  have hu_exp : 1 + u + u ^ 2 / 2 ≤ Real.log T := by
    simpa [u, Real.exp_log hlogT_pos] using Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ u)
  have h1000_exp : (1000 : ℝ) ≤ Real.exp 7 :=
    (by norm_num : (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7).trans
      (by simpa using twentySeven_tenths_pow_le_exp_nat 7)
  have hlin : 3 * u + 7 ≤ Real.log T := by
    have hsq : 10 * u ≤ u ^ 2 / 2 := by nlinarith
    linarith
  have hmul : (Real.log T) ^ 3 * 1000 ≤ T := by
    calc (Real.log T) ^ 3 * 1000
        = (Real.exp u) ^ 3 * 1000 := by rw [Real.exp_log hlogT_pos]
      _ ≤ Real.exp (3 * u) * Real.exp 7 := by
          rw [show (3 : ℝ) * u = ((3 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul]
          exact mul_le_mul_of_nonneg_left h1000_exp (pow_nonneg (Real.exp_pos _).le 3)
      _ = Real.exp (3 * u + 7) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr hlin
      _ = T := Real.exp_log hT_pos
  linarith

private lemma off_diag_pair_integral_le {T : ℝ} (hlogT_ge2 : 2 ≤ Real.log T)
    {p q : ℕ} (hp : p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1))
    (hq : q ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1)) (hpq : p ≠ q) :
    |∫ t in T..(2 * T),
      ((1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ))) *
      ((1 / (2 * (q : ℝ))) * Real.cos (2 * t * Real.log (q : ℝ)))| ≤ Real.log T := by
  wlog hlt : q < p generalizing p q with H
  · have hgt : p < q := lt_of_le_of_ne (not_lt.mp hlt) hpq
    simpa only [mul_comm] using H hq hp hpq.symm hgt
  have hp_prime := (Nat.mem_primesBelow.mp hp).2
  have hq_prime := (Nat.mem_primesBelow.mp hq).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
  have hp_le : (p : ℝ) ≤ Real.log T :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1)).trans
      (Nat.floor_le (by linarith))
  have hlog_diff_ge : 1 / Real.log T ≤ |Real.log (p : ℝ) - Real.log (q : ℝ)| := by
    have hsub_pos : 0 < Real.log (p : ℝ) - Real.log (q : ℝ) :=
      sub_pos.mpr (Real.log_lt_log hq_pos (by exact_mod_cast hlt))
    rw [abs_of_pos hsub_pos, ← Real.log_div hp_pos.ne' hq_pos.ne']
    have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hp_pos hq_pos)
    rw [inv_div] at hinv
    have hpq_diff : (1 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
      have h1 : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
      linarith
    have h1_div : 1 / Real.log T ≤ 1 / (p : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hp_pos hp_le
    have hp_div : 1 / (p : ℝ) ≤ 1 - (q : ℝ) / (p : ℝ) := by
      rw [one_sub_div hp_pos.ne']; exact div_le_div_of_nonneg_right hpq_diff hp_pos.le
    linarith
  have hω1 : 2 / Real.log T ≤ |2 * (Real.log (p : ℝ) - Real.log (q : ℝ))| := by
    rw [abs_mul, abs_of_pos two_pos]
    calc 2 / Real.log T = 2 * (1 / Real.log T) := by ring
      _ ≤ 2 * |Real.log (p : ℝ) - Real.log (q : ℝ)| := by gcongr
  have hω2 : 2 ≤ |2 * (Real.log (p : ℝ) + Real.log (q : ℝ))| := by
    have h1 : 1 < 2 * Real.log (p : ℝ) := by
      linarith [two_mul_log_two_gt_one, Real.log_le_log (by norm_num) hp_ge2]
    have h2 : 1 < 2 * Real.log (q : ℝ) := by
      linarith [two_mul_log_two_gt_one, Real.log_le_log (by norm_num) hq_ge2]
    rw [abs_of_pos (by linarith)]; linarith
  have hid : ∀ t : ℝ,
      ((1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ))) *
      ((1 / (2 * (q : ℝ))) * Real.cos (2 * t * Real.log (q : ℝ))) =
      (1 / (8 * (p : ℝ) * (q : ℝ))) *
        (Real.cos (2 * (Real.log (p : ℝ) - Real.log (q : ℝ)) * t) +
         Real.cos (2 * (Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) := fun t ↦ by
    have hcos := Real.two_mul_cos_mul_cos (2 * t * Real.log (p : ℝ)) (2 * t * Real.log (q : ℝ))
    have h1 : 2 * t * Real.log (p : ℝ) - 2 * t * Real.log (q : ℝ) =
        2 * (Real.log (p : ℝ) - Real.log (q : ℝ)) * t := by ring
    have h2 : 2 * t * Real.log (p : ℝ) + 2 * t * Real.log (q : ℝ) =
        2 * (Real.log (p : ℝ) + Real.log (q : ℝ)) * t := by ring
    rw [h1, h2] at hcos
    calc (1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ)) *
          ((1 / (2 * (q : ℝ))) * Real.cos (2 * t * Real.log (q : ℝ)))
        = (1 / (8 * (p : ℝ) * (q : ℝ))) *
            (2 * Real.cos (2 * t * Real.log (p : ℝ)) * Real.cos (2 * t * Real.log (q : ℝ))) := by
          ring
      _ = _ := by rw [hcos]
  simp_rw [hid]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * (Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) volume T (2 * T) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable T (2 * T)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * (Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) volume T (2 * T) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable T (2 * T)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    abs_mul, abs_of_nonneg (by positivity)]
  have hc1 := abs_integral_cos_mul_le (ω := 2 * (Real.log (p : ℝ) - Real.log (q : ℝ)))
    (a := T) (b := 2 * T) (fun h0 ↦ by
      rw [h0, abs_zero] at hω1; linarith [div_pos two_pos (by linarith : 0 < Real.log T)])
  have hc2 := abs_integral_cos_mul_le (ω := 2 * (Real.log (p : ℝ) + Real.log (q : ℝ)))
    (a := T) (b := 2 * T) (fun h0 ↦ by rw [h0, abs_zero] at hω2; linarith)
  have hbd1 : |∫ t in T..(2 * T), Real.cos (2 * (Real.log (p : ℝ) - Real.log (q : ℝ)) * t)| ≤
      Real.log T := by
    refine hc1.trans ?_
    rw [div_le_iff₀ (by linarith [div_pos two_pos (by linarith : 0 < Real.log T)])]
    calc 2 = Real.log T * (2 / Real.log T) := by field_simp [(by linarith : 0 < Real.log T).ne']
      _ ≤ Real.log T * |2 * (Real.log (p : ℝ) - Real.log (q : ℝ))| :=
        mul_le_mul_of_nonneg_left hω1 (by linarith)
  have hbd2 : |∫ t in T..(2 * T), Real.cos (2 * (Real.log (p : ℝ) + Real.log (q : ℝ)) * t)| ≤ 1 :=
    hc2.trans ((div_le_one (by linarith)).mpr hω2)
  have hcoeff : 1 / (8 * (p : ℝ) * (q : ℝ)) ≤ 1 / 32 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    nlinarith
  have htri := (abs_add_le _ _).trans (add_le_add hbd1 hbd2)
  calc (1 / (8 * (p : ℝ) * (q : ℝ))) * |_|
      ≤ (1 / 32 : ℝ) * (Real.log T + 1) := mul_le_mul hcoeff htri (abs_nonneg _) (by positivity)
    _ ≤ Real.log T := by linarith

private lemma integral_sq_primeSqCos_ge {T : ℝ}
    (hT_lo : Real.exp (Real.exp ((10 : ℝ) ^ 8)) ≤ T) :
    T / 64 ≤ ∫ t in T..(2 * T), (primeSqCos T t) ^ 2 := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_lo
  have hT_le : T ≤ 2 * T := by linarith
  have hlogT_ge : Real.exp ((10 : ℝ) ^ 8) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_lo)
  have hlogT_ge2 : 2 ≤ Real.log T := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    have h2 : Real.exp 1 ≤ Real.exp ((10 : ℝ) ^ 8) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  let P : Finset ℕ := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
  let f : ℕ → ℝ → ℝ := fun p t ↦ (1 / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ))
  have hf_cont : ∀ p : ℕ, Continuous (f p) := fun p ↦ by dsimp [f]; fun_prop
  have hexpand : ∀ t : ℝ, (primeSqCos T t) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, f p t * f q t := fun t ↦ by
    rw [primeSqCos, sq, Finset.sum_mul_sum]
  have hint_expand : ∫ t in T..(2 * T), (primeSqCos T t) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, ∫ t in T..(2 * T), f p t * f q t := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (s := P) (f := fun p t ↦ ∑ q ∈ P, f p t * f q t)
      fun p _ ↦ (Continuous.intervalIntegrable (continuous_finsetSum _ fun q _ ↦
        (hf_cont p).mul (hf_cont q)) T (2 * T))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact intervalIntegral.integral_finsetSum (s := P) (f := fun q t ↦ f p t * f q t) fun q _ ↦
      ((hf_cont p).mul (hf_cont q)).intervalIntegrable T (2 * T)
  have h2_mem : 2 ∈ P := Nat.mem_primesBelow.mpr
    ⟨Nat.lt_succ_of_le (Nat.le_floor (by exact_mod_cast hlogT_ge2)), Nat.prime_two⟩
  have hdiag_ge : T / 32 - 1 ≤ ∑ p ∈ P, ∫ t in T..(2 * T), f p t * f p t := by
    have hnonneg : ∀ p ∈ P.erase 2, 0 ≤ ∫ t in T..(2 * T), f p t * f p t := fun p _ ↦
      intervalIntegral.integral_nonneg hT_le fun t _ ↦ mul_self_nonneg (f p t)
    have hsum_nn : 0 ≤ ∑ p ∈ P.erase 2, ∫ t in T..(2 * T), f p t * f p t :=
      Finset.sum_nonneg hnonneg
    have hsplit := Finset.add_sum_erase P (fun p ↦ ∫ t in T..(2 * T), f p t * f p t) h2_mem
    have h2_int : T / 32 - 1 ≤ ∫ t in T..(2 * T), f 2 t * f 2 t := by
      have hid : ∀ t : ℝ, f 2 t * f 2 t =
          1 / 32 + (1 / 32) * Real.cos ((4 * Real.log 2) * t) := fun t ↦ by
        dsimp [f]
        have hcos2 := Real.two_mul_cos_mul_cos (2 * t * Real.log 2) (2 * t * Real.log 2)
        rw [sub_self, Real.cos_zero] at hcos2
        have hcos_eq : Real.cos (2 * t * Real.log 2) * Real.cos (2 * t * Real.log 2) =
            1 / 2 + (1 / 2) * Real.cos (4 * Real.log 2 * t) := by
          have : 2 * t * Real.log 2 + 2 * t * Real.log 2 = 4 * Real.log 2 * t := by ring
          rw [this] at hcos2; linarith
        calc (1 / (2 * ((2 : ℕ) : ℝ))) * Real.cos (2 * t * Real.log ((2 : ℕ) : ℝ)) *
              ((1 / (2 * ((2 : ℕ) : ℝ))) * Real.cos (2 * t * Real.log ((2 : ℕ) : ℝ)))
            = (1 / 16 : ℝ) * (Real.cos (2 * t * Real.log 2) * Real.cos (2 * t * Real.log 2)) := by
              norm_num; ring
          _ = 1 / 32 + (1 / 32) * Real.cos (4 * Real.log 2 * t) := by rw [hcos_eq]; ring
      simp_rw [hid]
      have hint_cos : IntervalIntegrable
          (fun t : ℝ ↦ (1 / 32 : ℝ) * Real.cos ((4 * Real.log 2) * t)) volume T (2 * T) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable T (2 * T)
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable T (2 * T)) hint_cos,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      have hω : (4 * Real.log 2 : ℝ) ≠ 0 := by linarith [two_mul_log_two_gt_one]
      have hcos_bd := abs_integral_cos_mul_le (a := T) (b := 2 * T) hω
      rw [abs_of_pos (by linarith [two_mul_log_two_gt_one] : 0 < 4 * Real.log 2)] at hcos_bd
      have hcos_le1 : |∫ t in T..(2 * T), Real.cos (4 * Real.log 2 * t)| ≤ 1 :=
        hcos_bd.trans ((div_le_one (by linarith [two_mul_log_two_gt_one])).mpr
          (by linarith [two_mul_log_two_gt_one]))
      have h1 := (abs_le.mp hcos_le1).1
      simp only [smul_eq_mul]
      linarith
    linarith
  have hoff_sum : |∑ p ∈ P, ∑ q ∈ P.erase p, ∫ t in T..(2 * T), f p t * f q t| ≤
      4 * (Real.log T) ^ 3 := by
    have hcard : (P.card : ℝ) ≤ 2 * Real.log T := by
      have hsub : P ⊆ Finset.range (⌊Real.log T⌋₊ + 1) := fun p hp ↦
        Finset.mem_range.mpr (Nat.mem_primesBelow.mp hp).1
      have h1 : (P.card : ℝ) ≤ ((⌊Real.log T⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have h2 := Nat.floor_le (by linarith : 0 ≤ Real.log T)
      push_cast at h1
      linarith
    calc |∑ p ∈ P, ∑ q ∈ P.erase p, ∫ t in T..(2 * T), f p t * f q t|
        ≤ ∑ p ∈ P, |∑ q ∈ P.erase p, ∫ t in T..(2 * T), f p t * f q t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, ∑ q ∈ P.erase p, |∫ t in T..(2 * T), f p t * f q t| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, ∑ _q ∈ P.erase p, Real.log T :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦
            off_diag_pair_integral_le hlogT_ge2 hp (Finset.erase_subset p P hq)
              (Finset.ne_of_mem_erase hq).symm
      _ ≤ ∑ _p ∈ P, (P.card : ℝ) * Real.log T := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (by linarith)
      _ = (P.card : ℝ) ^ 2 * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * Real.log T) ^ 2 * Real.log T := by gcongr
      _ = 4 * (Real.log T) ^ 3 := by ring
  have hsplit_sum : ∑ p ∈ P, ∑ q ∈ P, ∫ t in T..(2 * T), f p t * f q t =
      (∑ p ∈ P, ∫ t in T..(2 * T), f p t * f p t) +
      (∑ p ∈ P, ∑ q ∈ P.erase p, ∫ t in T..(2 * T), f p t * f q t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact (Finset.add_sum_erase P (fun q ↦ ∫ t in T..(2 * T), f p t * f q t) hp).symm
  have hoff_lower := (abs_le.mp hoff_sum).1
  have hcube := log_cube_le_div_hundred hT_lo
  have hT_big : 1000 ≤ T := by
    have h1 : (1000 : ℝ) ≤ Real.exp 7 :=
      (by norm_num : (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7).trans
        (by simpa using twentySeven_tenths_pow_le_exp_nat 7)
    have h7_le : (7 : ℝ) ≤ Real.exp ((2 : ℕ) : ℝ) :=
      (by norm_num : (7 : ℝ) ≤ (27 / 10 : ℝ) ^ 2).trans (twentySeven_tenths_pow_le_exp_nat 2)
    rw [Nat.cast_ofNat] at h7_le
    exact h1.trans (hT_lo.trans' (Real.exp_le_exp.mpr
      (h7_le.trans (Real.exp_le_exp.mpr (by norm_num)))))
  rw [hint_expand, hsplit_sum]
  linarith

private lemma measure_harper_bad_pair_le {M : ℝ} (hM_lo : (10 : ℝ) ^ 8 ≤ M)
    (hM_hi : M ≤ 4 * (10 : ℝ) ^ 8) {I j l : ℕ}
    (hβI_small : harperBeta taoC1 (Real.exp (Real.exp M)) I ≤ (1 : ℝ) / 10 ^ 7)
    (hj1 : j + 1 ≤ l) (hlI : l ≤ I) :
    let T := Real.exp (Real.exp M)
    (volume {t ∈ Set.Icc T (2 * T) |
      (harperBeta taoC1 T (j + 1)) ^ (-taoC3) ≤ ‖harperG taoC1 T (j + 1) l t‖}).toReal ≤
      18 * (10 : ℝ) ^ (-20 : ℤ) * T := by
  intro T
  have hc₁ : 1 < taoC1 := one_lt_taoC1
  have hT_gt_e : Real.exp 1 < T := Real.exp_lt_exp.mpr
    (lt_of_lt_of_le (by linarith : (1 : ℝ) < M + 1) (Real.add_one_le_exp M))
  have hT_gt_1 : 1 < T := (by norm_num : (1 : ℝ) < 2).trans (Real.exp_one_gt_two.trans hT_gt_e)
  have hT_pos : 0 < T := Real.exp_pos _
  have hlogT : Real.log T = Real.exp M := Real.log_exp _
  have hlog2T : Real.log (Real.log T) = M := by rw [hlogT, Real.log_exp]
  have hlogT_ge_pow : (10 : ℝ) ^ 23 ≤ Real.log T := by
    rw [hlogT]
    have h1 := Real.pow_div_factorial_le_exp M (by linarith) 3
    have h2 : (10 : ℝ) ^ 23 ≤ M ^ 3 / ((3 : ℕ).factorial : ℝ) := by
      have : (10 : ℝ) ^ 23 * 6 ≤ ((10 : ℝ) ^ 8) ^ 3 := by norm_num
      have hpow : ((10 : ℝ) ^ 8) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM_lo 3
      rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, le_div_iff₀ (by norm_num)]
      linarith
    exact h2.trans h1
  set βj1 : ℝ := harperBeta taoC1 T (j + 1)
  set βl : ℝ := harperBeta taoC1 T l
  have hβj1_pos : 0 < βj1 := harperBeta_pos (by linarith) hT_gt_e (by omega)
  have hβj1_le_I : βj1 ≤ harperBeta taoC1 T I :=
    (harperBeta_strictMono hc₁ hT_gt_e).monotone (by omega)
  have hβj1_le_l : βj1 ≤ βl := (harperBeta_strictMono hc₁ hT_gt_e).monotone hj1
  have hβ1_le_j1 : 1 / M ^ 2 ≤ βj1 := by
    have h1 : harperBeta taoC1 T 1 ≤ βj1 :=
      (harperBeta_strictMono hc₁ hT_gt_e).monotone (by omega)
    rwa [harperBeta_succ, pow_zero, hlog2T] at h1
  have hβj1_logT : 10 ^ 5 ≤ βj1 * Real.log T := by
    have hM_sq : M ^ 2 ≤ 16 * (10 : ℝ) ^ 16 := by
      have := pow_le_pow_left₀ (by linarith) hM_hi 2; linarith
    calc (10 : ℝ) ^ 5 ≤ (1 / (16 * (10 : ℝ) ^ 16)) * (10 : ℝ) ^ 23 := by norm_num
      _ ≤ (1 / M ^ 2) * Real.log T := by gcongr
      _ ≤ βj1 * Real.log T := mul_le_mul_of_nonneg_right hβ1_le_j1 (by linarith)
  set x : ℝ := T ^ βj1
  have hx_ge2 : 2 ≤ x := by
    have hlogx : 1 ≤ Real.log x := by rw [Real.log_rpow hT_pos]; linarith
    exact Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr hlogx).trans_eq
      (Real.exp_log (Real.rpow_pos_of_pos hT_pos _)))
  have hx_sq_le : x ^ 2 ≤ T := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat, mul_comm βj1 2]
    calc T ^ (2 * βj1) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT_gt_1.le (by linarith [hβj1_le_I.trans hβI_small])
      _ = T := Real.rpow_one T
  have hV_pos : 0 < βj1 ^ (-taoC3) := Real.rpow_pos_of_pos hβj1_pos _
  let c : ℕ → ℂ := fun p ↦
    if p ∈ harperBlockPrimes taoC1 T (j + 1) then
      (AnalyticNumberTheory.harperWeight (T ^ βl) p : ℂ)
    else 0
  have hG_eq : ∀ t : ℝ, harperG taoC1 T (j + 1) l t =
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    rw [harperG_def]
    have hsub_P : harperBlockPrimes taoC1 T (j + 1) ⊆ Nat.primesBelow (⌊x⌋₊ + 1) :=
      Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub_P]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_prime := prime_of_mem_harperBlockPrimes hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hlog_Tβl : Real.log (T ^ βl) = βl * Real.log T := Real.log_rpow hT_pos βl
      have hc_eq : c p = (AnalyticNumberTheory.harperWeight (T ^ βl) p : ℂ) := by
        dsimp [c]; rw [ite_eq_left hp]
      have hcpow : (p : ℂ) ^ (((1 / 2 + 1 / (βl * Real.log T) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I) =
          (p : ℂ) ^ ((1 / (βl * Real.log T) : ℝ) : ℂ) *
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ hp_ne]
        congr 1; push_cast; ring
      have hp_rpow : (((p : ℝ) ^ (-(1 / Real.log (T ^ βl))) : ℝ) : ℂ) =
          ((p : ℂ) ^ ((1 / (βl * Real.log T) : ℝ) : ℂ))⁻¹ := by
        rw [hlog_Tβl, Real.rpow_def_of_pos hp_pos, Complex.cpow_def_of_ne_zero hp_ne,
          ← Complex.exp_neg, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
        push_cast; ring_nf
      rw [hc_eq, AnalyticNumberTheory.harperWeight_def, Complex.ofReal_mul, hcpow, hp_rpow]
      dsimp [βl]
      rw [div_mul_eq_div_div, div_eq_mul_inv, one_div, one_div, inv_mul_eq_div, div_eq_mul_inv]
      push_cast; ring
    · intro p _ hp_not; dsimp [c]; rw [ite_eq_right hp_not, zero_div]
  have hmarkov := AnalyticNumberTheory.volume_norm_sum_prime_div_sqrt_ge_le (k := 2)
    hT_pos hx_ge2 hx_sq_le hV_pos c
  have hset_eq : {t ∈ Set.Icc T (2 * T) |
      (harperBeta taoC1 T (j + 1)) ^ (-taoC3) ≤ ‖harperG taoC1 T (j + 1) l t‖} =
      {t ∈ Set.Icc T (2 * T) |
        βj1 ^ (-taoC3) ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} := by
    ext t; simp [βj1, hG_eq t]
  rw [← hset_eq] at hmarkov
  have hTβl_gt1 : 1 < T ^ βl :=
    Real.one_lt_rpow hT_gt_1 (harperBeta_pos (by linarith) hT_gt_e (by omega))
  have hc_le : ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ) ≤
      ∑ p ∈ harperBlockPrimes taoC1 T (j + 1), (1 : ℝ) / (p : ℝ) := by
    have hterm : ∀ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        ‖c p‖ ^ 2 / (p : ℝ) ≤
          if p ∈ harperBlockPrimes taoC1 T (j + 1) then (1 : ℝ) / (p : ℝ) else 0 := fun p _ ↦ by
      by_cases hp : p ∈ harperBlockPrimes taoC1 T (j + 1)
      · rw [ite_eq_left hp]
        have hp_mem := (mem_harperBlockPrimes_iff hT_pos.le).mp hp
        have hp_ge1 : 1 ≤ p := hp_mem.1.one_le
        have hp_le_l : (p : ℝ) ≤ T ^ βl := hp_mem.2.2.trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hβj1_le_l)
        have hw_nn := AnalyticNumberTheory.harperWeight_nonneg hTβl_gt1 hp_ge1 hp_le_l
        have hw_le1 := AnalyticNumberTheory.harperWeight_le_one hTβl_gt1 hp_ge1 hp_le_l
        have hc_eq : c p = (AnalyticNumberTheory.harperWeight (T ^ βl) p : ℂ) := by
          dsimp [c]; rw [ite_eq_left hp]
        rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg hw_nn]
        exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
      · dsimp [c]; rw [ite_eq_right hp, ite_eq_right hp, norm_zero, sq, zero_mul, zero_div]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2) fun _ _ _ ↦ by positivity
  have hV_pow : (βj1 ^ (-taoC3)) ^ (2 * 2) = βj1 ^ (-3 : ℝ) := by
    rw [taoC3_def, ← Real.rpow_natCast, ← Real.rpow_mul hβj1_pos.le]
    congr 1; norm_num
  have hsum_sq_β : (∑ p ∈ harperBlockPrimes taoC1 T (j + 1), (1 : ℝ) / (p : ℝ)) ^ 2 * βj1 ^ 3 ≤
      (10 : ℝ) ^ (-20 : ℤ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hsub_0 : harperBlockPrimes taoC1 T 1 ⊆ Nat.primesBelow (⌊x⌋₊ + 1) :=
        Finset.filter_subset _ _
      have hinv_le : ∑ p ∈ harperBlockPrimes taoC1 T 1, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_0 fun _ _ _ ↦ by positivity
      have hmert := AnalyticNumberTheory.sum_inv_primes_le hx_ge2
      have hlogx : Real.log x = βj1 * Real.log T := Real.log_rpow hT_pos βj1
      have hlog2x_le : Real.log (Real.log x) ≤ M := by
        rw [hlogx, Real.log_mul hβj1_pos.ne' (by linarith), hlog2T]
        have hβ1_le1 : βj1 ≤ 1 := hβj1_le_I.trans (hβI_small.trans (by norm_num))
        linarith [Real.log_nonpos hβj1_pos.le hβ1_le1]
      have h15 : 15 / Real.log x ≤ 1 := by
        rw [hlogx, div_le_one (by linarith)]; linarith
      have hsum_bd : ∑ p ∈ harperBlockPrimes taoC1 T 1, (1 : ℝ) / (p : ℝ) ≤ 2 * M := by
        have := meisselMertensConstant_le_thirtyTwo; linarith
      have hβ1_eq : βj1 = 1 / M ^ 2 := by
        dsimp [βj1]; rw [harperBeta_succ, pow_zero, hlog2T]
      calc (∑ p ∈ harperBlockPrimes taoC1 T 1, (1 : ℝ) / (p : ℝ)) ^ 2 * βj1 ^ 3
          ≤ (2 * M) ^ 2 * (1 / M ^ 2) ^ 3 := by rw [hβ1_eq]; gcongr
        _ = 4 / M ^ 4 := by field_simp [(by linarith : M ≠ 0)]; ring
        _ ≤ 4 / ((10 : ℝ) ^ 8) ^ 4 := by gcongr
        _ ≤ (10 : ℝ) ^ (-20 : ℤ) := by norm_num
    · set βj := harperBeta taoC1 T j
      have hβj_pos : 0 < βj := harperBeta_pos (by linarith) hT_gt_e hj_pos
      have hratio_eq : βj1 = (5 / 2 : ℝ) * βj := by
        have hr := harperBeta_ratio taoC1 T hj_pos
        rw [taoC1_def] at hr
        exact hr
      have hβj_logT : 10 ^ 5 ≤ (5 / 2 : ℝ) * (βj * Real.log T) := by
        have h1 : βj1 * Real.log T = (5 / 2 : ℝ) * (βj * Real.log T) := by rw [hratio_eq]; ring
        linarith
      have hTβj_ge2 : 2 ≤ T ^ βj := by
        have hlog_ge : 1 ≤ Real.log (T ^ βj) := by
          rw [Real.log_rpow hT_pos]; linarith
        exact Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr hlog_ge).trans_eq
          (Real.exp_log (Real.rpow_pos_of_pos hT_pos _)))
      have hTβj_le : T ^ βj ≤ x :=
        Real.rpow_le_rpow_of_exponent_le hT_gt_1.le
          ((harperBeta_strictMono hc₁ hT_gt_e).monotone (Nat.le_succ j))
      have hblock_eq : harperBlockPrimes taoC1 T (j + 1) =
          (Nat.primesBelow (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ T ^ βj < (p : ℝ)) := by
        rw [harperBlockPrimes_def, show harperBeta taoC1 T (j + 1) = βj1 from rfl,
          show j + 1 - 1 = j from rfl]
      have hmert := AnalyticNumberTheory.sum_inv_primes_Ioc_le hTβj_ge2 hTβj_le
      have hratio : Real.log x / Real.log (T ^ βj) = 5 / 2 := by
        rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos, hratio_eq]
        have hlogT_ne : Real.log T ≠ 0 := by linarith
        field_simp [hβj_pos.ne', hlogT_ne]
      have hlog52 : Real.log (5 / 2 : ℝ) ≤ 1 :=
        (Real.log_le_log (by norm_num) (Real.exp_one_gt_d9.trans' (by norm_num)).le).trans_eq
          (Real.log_exp 1)
      have h30 : 30 / Real.log (T ^ βj) ≤ 1 := by
        rw [Real.log_rpow hT_pos, div_le_one (by linarith)]; linarith
      have hsum_bd : ∑ p ∈ harperBlockPrimes taoC1 T (j + 1), (1 : ℝ) / (p : ℝ) ≤ 2 := by
        rw [hblock_eq]; rw [hratio] at hmert; linarith
      have hβj1_small : βj1 ≤ (1 : ℝ) / 10 ^ 7 := hβj1_le_I.trans hβI_small
      calc (∑ p ∈ harperBlockPrimes taoC1 T (j + 1), (1 : ℝ) / (p : ℝ)) ^ 2 * βj1 ^ 3
          ≤ 2 ^ 2 * ((1 : ℝ) / 10 ^ 7) ^ 3 := by gcongr
        _ ≤ (10 : ℝ) ^ (-20 : ℤ) := by norm_num
  have hdiv_V : T * (1 + 2 * Real.pi) * ((2 : ℕ).factorial : ℝ) *
        (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ 2 /
        (βj1 ^ (-taoC3)) ^ (2 * 2) ≤
      18 * (10 : ℝ) ^ (-20 : ℤ) * T := by
    rw [hV_pow, div_eq_mul_inv, ← Real.rpow_neg hβj1_pos.le, neg_neg,
      show (βj1 ^ (3 : ℝ)) = βj1 ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpi : (1 + 2 * Real.pi) * ((2 : ℕ).factorial : ℝ) ≤ 18 := by
      norm_num; linarith [Real.pi_lt_four]
    have hfac_prod : (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ 2 * βj1 ^ 3 ≤
        (10 : ℝ) ^ (-20 : ℤ) := by
      have h1 : (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ 2 ≤
          (∑ p ∈ harperBlockPrimes taoC1 T (j + 1), (1 : ℝ) / (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hc_le 2
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hsum_sq_β
    calc T * (1 + 2 * Real.pi) * ((2 : ℕ).factorial : ℝ) *
          (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ 2 * βj1 ^ 3
        = ((1 + 2 * Real.pi) * ((2 : ℕ).factorial : ℝ)) *
            ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ 2 * βj1 ^ 3) * T := by
          ring
      _ ≤ 18 * (10 : ℝ) ^ (-20 : ℤ) * T := by gcongr
  exact hmarkov.trans hdiv_V

/-- Complement measure bound on $[T, 2T] \setminus \mathcal{T}_{\mathrm{full}}$ at
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$ for $k \ge 1$ and $T = \exp(\exp(M))$ with
$10^8 \le M \le 4 \cdot 10^8$. -/
theorem volume_Icc_sdiff_harperSetTFull_le {k M : ℝ}
    (hk : 1 ≤ k) (hM_lo : (10 : ℝ) ^ 8 ≤ M) (hM_hi : M ≤ 4 * (10 : ℝ) ^ 8) :
    let T := Real.exp (Real.exp M)
    (volume (Set.Icc T (2 * T) \ harperSetTFull taoC1 taoC2 taoC3 k T)).toReal ≤ T / 10 ^ 12 := by
  intro T
  have hc₁ : 1 < taoC1 := one_lt_taoC1
  have hT_pos : 0 < T := Real.exp_pos _
  have hT_gt_e : Real.exp 1 < T := Real.exp_lt_exp.mpr
    (lt_of_lt_of_le (by linarith : (1 : ℝ) < M + 1) (Real.add_one_le_exp M))
  have hlog2T : Real.log (Real.log T) = M := by dsimp [T]; rw [Real.log_exp, Real.log_exp]
  set I : ℕ := harperIndex taoC1 taoC2 k T
  have hI_le : I ≤ 45 := by
    refine harperIndex_le_of_lt hc₁ hT_gt_e ?_
    rw [harperBeta_succ, taoC1_def, hlog2T]
    have hexp_le1 : Real.exp (-taoC2 * k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by rw [taoC2_def]; norm_num)
        (by linarith))
    have hnum_ge : (1 : ℝ) < (5 / 2 : ℝ) ^ 44 / M ^ 2 := by
      rw [one_lt_div (pow_pos (by linarith) 2)]
      calc M ^ 2 ≤ (4 * (10 : ℝ) ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) hM_hi 2
        _ < (5 / 2 : ℝ) ^ 44 := by norm_num
    linarith
  have hβI_le : harperBeta taoC1 T I ≤ (5 / 2 : ℝ) * Real.exp (-93 / 5) := by
    by_cases hβ1 : harperBeta taoC1 T 1 ≤ Real.exp (-taoC2 * k)
    · have h2 := (two_le_harperIndex_of_beta_one_le hc₁ hT_gt_e hβ1).2
      have hexp_le : Real.exp (-taoC2 * k) ≤ Real.exp (-93 / 5) :=
        Real.exp_le_exp.mpr (by rw [taoC2_def]; nlinarith)
      rw [taoC1_def] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
    · push Not at hβ1
      have hI_eq : I = 1 :=
        le_antisymm (harperIndex_le_of_lt hc₁ hT_gt_e hβ1)
          (one_le_harperIndex taoC1 taoC2 k T)
      rw [hI_eq, harperBeta_succ, pow_zero, hlog2T]
      have h1 : 1 / M ^ 2 ≤ 1 / (10 : ℝ) ^ 16 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num)
          ((by norm_num : (10 : ℝ) ^ 16 ≤ ((10 : ℝ) ^ 8) ^ 2).trans
            (pow_le_pow_left₀ (by norm_num) hM_lo 2))
      have h2 : (1 / (10 : ℝ) ^ 16) ≤ (5 / 2 : ℝ) * Real.exp (-93 / 5) := by
        rw [show (-93 / 5 : ℝ) = -(93 / 5) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
        have hexp19 : Real.exp (93 / 5 : ℝ) ≤ Real.exp 19 := Real.exp_le_exp.mpr (by norm_num)
        have hexp3 : Real.exp 19 ≤ (3 : ℝ) ^ 19 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h := pow_le_pow_left₀ (Real.exp_pos 1).le he3 19
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
        have h319 : (3 : ℝ) ^ 19 ≤ (5 / 2 : ℝ) * (10 : ℝ) ^ 16 := by norm_num
        linarith
      exact h1.trans h2
  have hβI_small : harperBeta taoC1 T I ≤ (1 : ℝ) / 10 ^ 7 := by
    refine hβI_le.trans ?_
    rw [show (-93 / 5 : ℝ) = -(93 / 5) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hexp18 : (27 / 10 : ℝ) ^ 18 ≤ Real.exp ((18 : ℕ) : ℝ) :=
      twentySeven_tenths_pow_le_exp_nat 18
    rw [Nat.cast_ofNat] at hexp18
    have hexp18_le : Real.exp 18 ≤ Real.exp (93 / 5 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have hpow : (5 / 2 : ℝ) * 10 ^ 7 ≤ (27 / 10 : ℝ) ^ 18 := by norm_num
    linarith
  let A : ℕ → ℕ → Set ℝ := fun j l ↦
    {t ∈ Set.Icc T (2 * T) |
      (harperBeta taoC1 T (j + 1)) ^ (-taoC3) ≤ ‖harperG taoC1 T (j + 1) l t‖}
  have hsub : Set.Icc T (2 * T) \ harperSetTFull taoC1 taoC2 taoC3 k T ⊆
      ⋃ j ∈ Finset.range I, ⋃ l ∈ Finset.Icc (j + 1) I, A j l := by
    intro t ⟨ht_icc, ht_not⟩
    have hcov := Icc_eq_harperSetTFull_union_biUnion_harperSetS taoC1 taoC2 taoC3 k T
    have ht_mem : t ∈ harperSetTFull taoC1 taoC2 taoC3 k T ∪
        ⋃ j ∈ Finset.range I, harperSetS taoC1 taoC2 taoC3 k T j := by
      rw [← hcov]; exact ht_icc
    rcases ht_mem with htT | htS
    · exact absurd htT ht_not
    · simp only [Set.mem_iUnion, Finset.mem_range, mem_harperSetS_iff, Finset.mem_Icc] at htS ⊢
      rcases htS with ⟨j, hjI, _, _, l, ⟨hl1, hl2⟩, hl_gt⟩
      exact ⟨j, hjI, l, ⟨hl1, hl2⟩, ht_icc, hl_gt.le.trans (Complex.abs_re_le_norm _)⟩
  have hA_ne_top : ∀ j l, volume (A j l) ≠ ⊤ := fun j l ↦ by
    refine ne_of_lt ((measure_mono fun _ (ht : _ ∈ A j l) ↦ ht.1).trans_lt ?_)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hmeas_union :
      volume (Set.Icc T (2 * T) \ harperSetTFull taoC1 taoC2 taoC3 k T) ≤
        ∑ j ∈ Finset.range I, ∑ l ∈ Finset.Icc (j + 1) I, volume (A j l) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    exact Finset.sum_le_sum fun j _ ↦ measure_biUnion_finset_le _ _
  have hsum_ne_top :
      (∑ j ∈ Finset.range I, ∑ l ∈ Finset.Icc (j + 1) I, volume (A j l)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ ENNReal.sum_ne_top.mpr fun l _ ↦ hA_ne_top j l
  calc (volume (Set.Icc T (2 * T) \ harperSetTFull taoC1 taoC2 taoC3 k T)).toReal
      ≤ (∑ j ∈ Finset.range I, ∑ l ∈ Finset.Icc (j + 1) I, volume (A j l)).toReal :=
        ENNReal.toReal_mono hsum_ne_top hmeas_union
    _ = ∑ j ∈ Finset.range I, ∑ l ∈ Finset.Icc (j + 1) I, (volume (A j l)).toReal := by
        rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.sum_ne_top.mpr fun l _ ↦ hA_ne_top j l]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact ENNReal.toReal_sum fun l _ ↦ hA_ne_top j l
    _ ≤ ∑ j ∈ Finset.range I, ∑ _l ∈ Finset.Icc (j + 1) I, 18 * (10 : ℝ) ^ (-20 : ℤ) * T :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l hl ↦
          measure_harper_bad_pair_le hM_lo hM_hi hβI_small (Finset.mem_Icc.mp hl).1
            (Finset.mem_Icc.mp hl).2
    _ ≤ ∑ _j ∈ Finset.range I, 45 * (18 * (10 : ℝ) ^ (-20 : ℤ) * T) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc (j + 1) I).card : ℝ) ≤ 45 := by
          have : (Finset.Icc (j + 1) I).card ≤ 45 := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 45 * (45 * (18 * (10 : ℝ) ^ (-20 : ℤ) * T)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hI_r : ((Finset.range I).card : ℝ) ≤ 45 := by
          exact_mod_cast (by rw [Finset.card_range]; exact hI_le)
        exact mul_le_mul_of_nonneg_right hI_r (by positivity)
    _ ≤ T / 10 ^ 12 := by
        have hnum : (45 * (45 * (18 * (10 : ℝ) ^ (-20 : ℤ))) : ℝ) ≤ 1 / 10 ^ 12 := by norm_num
        linarith [mul_le_mul_of_nonneg_right hnum hT_pos.le]

private lemma exists_mem_harperSetTFull_primeSqCos_pos {k M : ℝ}
    (hk : 1 ≤ k) (hM_lo : (10 : ℝ) ^ 8 ≤ M) (hM_hi : M ≤ 4 * (10 : ℝ) ^ 8) :
    let T := Real.exp (Real.exp M)
    ∃ t ∈ harperSetTFull taoC1 taoC2 taoC3 k T, 0 < primeSqCos T t := by
  intro T
  have hT_lo : Real.exp (Real.exp ((10 : ℝ) ^ 8)) ≤ T :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hM_lo)
  have hT_hi : T ≤ Real.exp (Real.exp (4 * (10 : ℝ) ^ 8)) :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hM_hi)
  have hT_big : 10 ^ 8 ≤ T := by
    have h1 : (10 : ℝ) ^ 8 ≤ Real.exp ((100 : ℕ) : ℝ) :=
      (by norm_num : (10 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 100).trans (two_pow_le_exp_nat 100)
    have h100_le : (100 : ℝ) ≤ Real.exp ((5 : ℕ) : ℝ) :=
      (by norm_num : (100 : ℝ) ≤ (27 / 10 : ℝ) ^ 5).trans (twentySeven_tenths_pow_le_exp_nat 5)
    rw [Nat.cast_ofNat] at h1 h100_le
    exact h1.trans (hT_lo.trans' (Real.exp_le_exp.mpr
      (h100_le.trans (Real.exp_le_exp.mpr (by norm_num)))))
  by_contra hno
  push Not at hno
  set S_T := harperSetTFull taoC1 taoC2 taoC3 k T
  set S_C := Set.Icc T (2 * T) \ S_T
  have hS_T_sub : S_T ⊆ Set.Icc T (2 * T) := harperSetTFull_subset_Icc taoC1 taoC2 taoC3 k T
  have hS_T_meas : MeasurableSet S_T := measurableSet_harperSetTFull taoC1 taoC2 taoC3 k T
  have hS_C_meas : MeasurableSet S_C := measurableSet_Icc.diff hS_T_meas
  have hdisj : Disjoint S_T S_C := disjoint_sdiff_self_right
  have hunion : S_T ∪ S_C = Set.Icc T (2 * T) := Set.union_sdiff_cancel hS_T_sub
  have hint_sq_icc : IntegrableOn (fun t ↦ (primeSqCos T t) ^ 2) (Set.Icc T (2 * T)) :=
    ((continuous_primeSqCos T).pow 2).continuousOn.integrableOn_Icc
  have hint_icc : IntegrableOn (primeSqCos T) (Set.Icc T (2 * T)) :=
    (continuous_primeSqCos T).continuousOn.integrableOn_Icc
  have hmeas_C := volume_Icc_sdiff_harperSetTFull_le hk hM_lo hM_hi
  have hC_ne_top : volume S_C ≠ ⊤ := by
    refine ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt ?_)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hT_sq_ge : T / 100 ≤ ∫ t in S_T, (primeSqCos T t) ^ 2 := by
    have hsplit : ∫ t in Set.Icc T (2 * T), (primeSqCos T t) ^ 2 =
        (∫ t in S_T, (primeSqCos T t) ^ 2) + ∫ t in S_C, (primeSqCos T t) ^ 2 := by
      rw [← hunion, setIntegral_union hdisj hS_C_meas (hint_sq_icc.mono_set hS_T_sub)
        (hint_sq_icc.mono_set Set.sdiff_subset)]
    have hC_bd : ∫ t in S_C, (primeSqCos T t) ^ 2 ≤ 961 * (T / 10 ^ 12) := by
      have hle : ∫ t in S_C, (primeSqCos T t) ^ 2 ≤ ∫ _ in S_C, (961 : ℝ) :=
        setIntegral_mono_on (hint_sq_icc.mono_set Set.sdiff_subset)
          (integrableOn_const hC_ne_top) hS_C_meas fun t _ ↦ by
          have h1 := abs_primeSqCos_le hT_lo hT_hi t
          have h2 : (primeSqCos T t) ^ 2 ≤ 31 ^ 2 := by
            rw [← sq_abs (primeSqCos T t)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          linarith
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmeas_C (by norm_num))
    have hfull : T / 64 ≤ ∫ t in Set.Icc T (2 * T), (primeSqCos T t) ^ 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
      exact integral_sq_primeSqCos_ge hT_lo
    linarith
  have hT_sq_le : ∫ t in S_T, (primeSqCos T t) ^ 2 ≤ 31 * (31 * (T / 10 ^ 12) + 62) := by
    have hmono : ∫ t in S_T, (primeSqCos T t) ^ 2 ≤ ∫ t in S_T, 31 * (-primeSqCos T t) :=
      setIntegral_mono_on (hint_sq_icc.mono_set hS_T_sub)
        ((hint_icc.mono_set hS_T_sub).neg.const_mul 31) hS_T_meas fun t ht ↦ by
        have h1 := abs_primeSqCos_le hT_lo hT_hi t
        have hle0 := hno t ht
        rw [abs_of_nonpos hle0] at h1
        nlinarith
    have hlin : ∫ t in S_T, 31 * (-primeSqCos T t) =
        31 * ((∫ t in S_C, primeSqCos T t) - ∫ t in Set.Icc T (2 * T), primeSqCos T t) := by
      have hsplit : ∫ t in Set.Icc T (2 * T), primeSqCos T t =
          (∫ t in S_T, primeSqCos T t) + ∫ t in S_C, primeSqCos T t := by
        rw [← hunion, setIntegral_union hdisj hS_C_meas (hint_icc.mono_set hS_T_sub)
          (hint_icc.mono_set Set.sdiff_subset)]
      rw [integral_const_mul, integral_neg]
      linarith
    have hC_int : ∫ t in S_C, primeSqCos T t ≤ 31 * (T / 10 ^ 12) := by
      have hle : ∫ t in S_C, primeSqCos T t ≤ ∫ _ in S_C, (31 : ℝ) :=
        setIntegral_mono_on (hint_icc.mono_set Set.sdiff_subset)
          (integrableOn_const hC_ne_top) hS_C_meas fun t _ ↦
          (abs_le.mp (abs_primeSqCos_le hT_lo hT_hi t)).2
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmeas_C (by norm_num))
    have hicc_int : |∫ t in Set.Icc T (2 * T), primeSqCos T t| ≤ 62 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
      exact abs_integral_primeSqCos_le hT_lo hT_hi
    have hicc_lo := (abs_le.mp hicc_int).1
    linarith
  linarith

/-- Pointwise discrepancy for the omitted $2k$ multiplier in Lemmas 3 and 4 (`lines 128, 136` of
`arXiv:2407.20023v1`): whenever $k \ge 1$ and the real part of the prime-square sum is positive,
leaving out $2k$ strictly lowers the exponent and its exponential. -/
theorem erratum_lemma3_lemma4_missing_factor_of_pos {k T t : ℝ} (hk : 1 ≤ k)
    (G : ℝ)
    (hpos : 0 < (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
      ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) :
    let S := ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
      ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)
    2 * k * G + S.re < 2 * k * G + 2 * k * S.re ∧
      Real.exp (2 * k * G + S.re) < Real.exp (2 * k * G + 2 * k * S.re) := by
  intro S
  have hlt : S.re < 2 * k * S.re := by nlinarith
  exact ⟨by linarith, Real.exp_lt_exp.mpr (by linarith)⟩

/-- Counterexample for Lemma 3 (`line 128` of `arXiv:2407.20023v1`) at $k = 1$ and
$T = \exp(\exp(10000^2))$: there exists $t \in \mathcal{T}_{1, T}$ where the prime-square sum has
strictly positive real part, so the integrand without $2k$ strictly underestimates the true
exponential integrand with $2k$. -/
theorem erratum_lemma3_missing_factor_one :
    let k : ℝ := 1
    let T : ℝ := Real.exp (Real.exp ((10000 : ℝ) ^ 2))
    ∃ t ∈ harperSetT taoC1 taoC2 taoC3 k T,
      let G : ℂ := ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T
          (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^
          (((1 / 2 + 1 / (harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) *
            Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)
      let S : ℂ := ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)
      0 < S.re ∧
        2 * k * G.re + S.re < 2 * k * G.re + 2 * k * S.re ∧
        Real.exp (2 * k * G.re + S.re) < Real.exp (2 * k * G.re + 2 * k * S.re) := by
  intro k T
  obtain ⟨t, ht_full, ht_pos⟩ := exists_mem_harperSetTFull_primeSqCos_pos (k := k)
    (M := (10000 : ℝ) ^ 2) le_rfl (by norm_num) (by norm_num)
  have ht : t ∈ harperSetT taoC1 taoC2 taoC3 k T :=
    harperSetTFull_subset_harperSetT taoC1 taoC2 taoC3 k T ht_full
  refine ⟨t, ht, ?_⟩
  have hS_pos : 0 < (primeSqSum T t).re := by rwa [primeSqSum_re_eq]
  obtain ⟨h1, h2⟩ := erratum_lemma3_lemma4_missing_factor_of_pos (k := k) le_rfl
    ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
      (1 : ℂ) / (p : ℂ) ^
        (((1 / 2 + 1 / (harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) *
          Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
          Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)).re)
    hS_pos
  exact ⟨hS_pos, h1, h2⟩

/-- Counterexample for Lemma 3 (`line 128` of `arXiv:2407.20023v1`) at $k = 2$ and
$T = \exp(\exp((10000 \cdot 2)^2))$: there exists $t \in \mathcal{T}_{2, T}$ where the
prime-square sum has strictly positive real part, so omitting $2k$ strictly underestimates the
exponential integrand. -/
theorem erratum_lemma3_missing_factor_two :
    let k : ℝ := 2
    let T : ℝ := Real.exp (Real.exp ((10000 * 2 : ℝ) ^ 2))
    ∃ t ∈ harperSetT taoC1 taoC2 taoC3 k T,
      let G : ℂ := ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T
          (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^
          (((1 / 2 + 1 / (harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) *
            Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
            Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)
      let S : ℂ := ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)
      0 < S.re ∧
        2 * k * G.re + S.re < 2 * k * G.re + 2 * k * S.re ∧
        Real.exp (2 * k * G.re + S.re) < Real.exp (2 * k * G.re + 2 * k * S.re) := by
  intro k T
  obtain ⟨t, ht_full, ht_pos⟩ := exists_mem_harperSetTFull_primeSqCos_pos (k := k)
    (M := (10000 * 2 : ℝ) ^ 2) (by norm_num) (by norm_num) (by norm_num)
  have ht : t ∈ harperSetT taoC1 taoC2 taoC3 k T :=
    harperSetTFull_subset_harperSetT taoC1 taoC2 taoC3 k T ht_full
  refine ⟨t, ht, ?_⟩
  have hS_pos : 0 < (primeSqSum T t).re := by rwa [primeSqSum_re_eq]
  obtain ⟨h1, h2⟩ := erratum_lemma3_lemma4_missing_factor_of_pos (k := k) (by norm_num)
    ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
      (1 : ℂ) / (p : ℂ) ^
        (((1 / 2 + 1 / (harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) *
          Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
          Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)).re)
    hS_pos
  exact ⟨hS_pos, h1, h2⟩

/-! ### Erratum 4: $D_3(k)$ Upper-Tail, First-Integral, and $\mathcal{I}_{k, T}$ Discrepancies -/

/-- Counterexample for the fourth-integral upper bounds in $D_3(k)$ (`lines 244–247` of
`arXiv:2407.20023v1`) at $k = 10$ and $T = \exp(\exp((10000 \cdot 10)^2))$, valid for every
positive Soundararajan constant $b_3 > 0$: the integral over $[T_3, \exp(33 (2k + 1))]$ strictly
exceeds both stated upper bounds. -/
theorem erratum_d3_fourth_integral_fails {b₃ : ℝ} (hb₃ : 0 < b₃) :
    let k : ℝ := 10
    let T : ℝ := Real.exp (Real.exp ((10000 * 10 : ℝ) ^ 2))
    let T₃ : ℝ := (1 / 2 : ℝ) * Real.log (Real.log T) * Real.log (Real.log (Real.log T))
    (b₃ / (132 * k)) * T * (Real.log T) ^ (11 * k ^ 2) <
        b₃ * ∫ V in T₃..(Real.exp (33 * (2 * k + 1))),
          Real.exp (2 * k * V) * T * V ^ (-V / 33) ∧
      (b₃ / (132 * k)) * T *
          (Real.log (Real.log T) * Real.log (Real.log (Real.log T))) ^ 2 *
          (Real.log T) ^ (k * Real.log (Real.log (Real.log T))) <
        b₃ * ∫ V in T₃..(Real.exp (33 * (2 * k + 1))),
          Real.exp (2 * k * V) * T * V ^ (-V / 33) := by
  intro k T T₃
  have hT_pos : 0 < T := Real.exp_pos _
  have hlogT : Real.log T = Real.exp ((10 : ℝ) ^ 10) := by
    dsimp [T]; rw [Real.log_exp]; norm_num
  have hlog2T : Real.log (Real.log T) = (10 : ℝ) ^ 10 := by
    rw [hlogT, Real.log_exp]
  have hlog3_pos : 0 < Real.log (Real.log (Real.log T)) := by
    rw [hlog2T]; exact Real.log_pos (by norm_num)
  have hlog3_lt : Real.log (Real.log (Real.log T)) < 30 := by
    rw [hlog2T]
    have h1 : (10 : ℝ) ^ 10 < (2 : ℝ) ^ 34 := by norm_num
    have h2 : (2 : ℝ) ^ 34 < Real.exp ((30 : ℕ) : ℝ) :=
      (by norm_num : (2 : ℝ) ^ 34 < (27 / 10 : ℝ) ^ 30).trans_le
        (twentySeven_tenths_pow_le_exp_nat 30)
    rw [Nat.cast_ofNat] at h2
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (h1.trans h2)
  have hT₃_pos : 0 < T₃ := by dsimp [T₃]; rw [hlog2T]; positivity
  have h30 : Real.log ((10 : ℝ) ^ 10) < 30 := by rwa [← hlog2T]
  have hT₃_lt : T₃ < Real.exp 627 := by
    have hT₃_le : T₃ < 15 * (10 : ℝ) ^ 11 := by
      calc T₃ = 1 / 2 * (10 : ℝ) ^ 10 * Real.log ((10 : ℝ) ^ 10) := by dsimp [T₃]; rw [hlog2T]
        _ ≤ 1 / 2 * (10 : ℝ) ^ 10 * 30 := by gcongr
        _ < 15 * (10 : ℝ) ^ 11 := by norm_num
    have h3 : (2 : ℝ) ^ 627 ≤ Real.exp ((627 : ℕ) : ℝ) := two_pow_le_exp_nat 627
    rw [Nat.cast_ofNat] at h3
    calc T₃ < 15 * (10 : ℝ) ^ 11 := hT₃_le
      _ < (2 : ℝ) ^ 41 := by norm_num
      _ ≤ (2 : ℝ) ^ 627 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ Real.exp 627 := h3
  have hexp627_gt : 1 < Real.exp 627 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp627_add_lt : Real.exp 627 + 1 < Real.exp 628 := by
    have h1 : Real.exp 627 + 1 < 2 * Real.exp 627 := by linarith
    have h2 : 2 * Real.exp 627 < Real.exp 1 * Real.exp 627 :=
      mul_lt_mul_of_pos_right Real.exp_one_gt_two (Real.exp_pos _)
    rw [← Real.exp_add, show (1 : ℝ) + 627 = 628 by norm_num] at h2
    linarith
  have hexp628_lt : Real.exp 628 < Real.exp (33 * (2 * k + 1)) := by
    apply Real.exp_lt_exp.mpr; dsimp [k]; norm_num
  let f : ℝ → ℝ := fun V ↦ Real.exp (2 * k * V) * T * V ^ (-V / 33)
  have hf_cont : ContinuousOn f (Set.Icc T₃ (Real.exp (33 * (2 * k + 1)))) := by
    have hpow_cont : ContinuousOn (fun v : ℝ ↦ v ^ (-v / 33)) (Set.Ioi 0) :=
      continuousOn_id.rpow (continuousOn_id.neg.div_const 33) fun _ h ↦ Or.inl h.ne'
    have hexp_cont : Continuous fun v : ℝ ↦ Real.exp (2 * k * v) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (hexp_cont.continuousOn.mul continuousOn_const).mul
      (hpow_cont.mono fun _ hV ↦ hT₃_pos.trans_le hV.1)
  have hf_int_sub : ∀ a b : ℝ, T₃ ≤ a → a ≤ b → b ≤ Real.exp (33 * (2 * k + 1)) →
      IntervalIntegrable f volume a b := fun a b ha hab hb ↦
    (hf_cont.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hf_nn_sub : ∀ a b : ℝ, T₃ ≤ a → a ≤ b → b ≤ Real.exp (33 * (2 * k + 1)) →
      0 ≤ ∫ V in a..b, f V := fun a b ha hab _ ↦
    intervalIntegral.integral_nonneg hab fun V hV ↦ by
      dsimp [f]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hT_pos.le)
        (Real.rpow_nonneg (hT₃_pos.trans_le (ha.trans hV.1)).le _)
  have hint_sub : ∫ V in (Real.exp 627)..(Real.exp 627 + 1), f V ≤
      ∫ V in T₃..(Real.exp (33 * (2 * k + 1))), f V := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_sub T₃ (Real.exp 627) le_rfl hT₃_lt.le (by linarith))
      (hf_int_sub (Real.exp 627) (Real.exp 627 + 1) hT₃_lt.le (by linarith) (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_sub T₃ (Real.exp 627 + 1) le_rfl (by linarith) (by linarith))
      (hf_int_sub (Real.exp 627 + 1) (Real.exp (33 * (2 * k + 1))) (by linarith)
        (by linarith) le_rfl)
    have hn1 := hf_nn_sub T₃ (Real.exp 627) le_rfl hT₃_lt.le (by linarith)
    have hn2 := hf_nn_sub (Real.exp 627 + 1) (Real.exp (33 * (2 * k + 1))) (by linarith)
      (by linarith) le_rfl
    linarith
  have hexp627_pow : (10 : ℝ) ^ 15 ≤ (32 / 33 : ℝ) * Real.exp 627 := by
    have h3 : (2 : ℝ) ^ 627 ≤ Real.exp ((627 : ℕ) : ℝ) := two_pow_le_exp_nat 627
    rw [Nat.cast_ofNat] at h3
    have h4 : (10 : ℝ) ^ 15 * 33 ≤ 32 * Real.exp 627 := by
      calc (10 : ℝ) ^ 15 * 33 ≤ 32 * (2 : ℝ) ^ 52 := by norm_num
        _ ≤ 32 * (2 : ℝ) ^ 627 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by norm_num)
        _ ≤ 32 * Real.exp 627 := by gcongr
    have h5 : (10 : ℝ) ^ 15 ≤ 32 * Real.exp 627 / 33 := (le_div_iff₀ (by norm_num)).mpr h4
    exact h5.trans_eq (by ring)
  have hpt_ge : ∀ V ∈ Set.Icc (Real.exp 627) (Real.exp 627 + 1),
      T * Real.exp ((10 : ℝ) ^ 15) ≤ f V := fun V hV ↦ by
    have hV_pos : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV.1
    have hlogV : Real.log V ≤ 628 :=
      (Real.log_le_log hV_pos (hV.2.trans hexp627_add_lt.le)).trans_eq (Real.log_exp 628)
    have hrpow_ge : Real.exp ((-V / 33) * 628) ≤ V ^ (-V / 33) := by
      rw [Real.rpow_def_of_pos hV_pos]
      refine Real.exp_le_exp.mpr ?_
      have hneg : -V / 33 ≤ 0 := by linarith
      nlinarith
    have hexp_prod : Real.exp ((10 : ℝ) ^ 15) ≤ Real.exp (2 * k * V) * V ^ (-V / 33) := by
      have h1 : Real.exp (2 * k * V) * Real.exp ((-V / 33) * 628) =
          Real.exp ((32 / 33 : ℝ) * V) := by
        rw [← Real.exp_add]; congr 1; dsimp [k]; ring
      have h2 : Real.exp ((10 : ℝ) ^ 15) ≤ Real.exp ((32 / 33 : ℝ) * V) :=
        Real.exp_le_exp.mpr (by linarith [hV.1])
      exact h2.trans (h1 ▸ mul_le_mul_of_nonneg_left hrpow_ge (Real.exp_pos _).le)
    calc T * Real.exp ((10 : ℝ) ^ 15)
        ≤ T * (Real.exp (2 * k * V) * V ^ (-V / 33)) :=
          mul_le_mul_of_nonneg_left hexp_prod hT_pos.le
      _ = f V := by dsimp [f]; ring
  have hint_ge : T * Real.exp ((10 : ℝ) ^ 15) ≤ ∫ V in T₃..(Real.exp (33 * (2 * k + 1))), f V := by
    have hconst : T * Real.exp ((10 : ℝ) ^ 15) =
        ∫ _ in (Real.exp 627)..(Real.exp 627 + 1), T * Real.exp ((10 : ℝ) ^ 15) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono : ∫ _ in (Real.exp 627)..(Real.exp 627 + 1), T * Real.exp ((10 : ℝ) ^ 15) ≤
        ∫ V in (Real.exp 627)..(Real.exp 627 + 1), f V :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hf_int_sub (Real.exp 627) (Real.exp 627 + 1) hT₃_lt.le (by linarith) (by linarith))
        hpt_ge
    linarith
  have hlogT_nn : 0 ≤ Real.log T := by rw [hlogT]; exact (Real.exp_pos _).le
  have h1 : (1 / (132 * k)) * T * (Real.log T) ^ (11 * k ^ 2) <
      T * Real.exp ((10 : ℝ) ^ 15) := by
    have hpow : (Real.log T) ^ (11 * k ^ 2) = Real.exp (1100 * (10 : ℝ) ^ 10) := by
      rw [hlogT, ← Real.exp_mul]; congr 1; dsimp [k]; ring
    have hexp_lt : Real.exp (1100 * (10 : ℝ) ^ 10) < Real.exp ((10 : ℝ) ^ 15) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hfac : (1 / (132 * k)) ≤ 1 := by dsimp [k]; norm_num
    calc (1 / (132 * k)) * T * (Real.log T) ^ (11 * k ^ 2)
        ≤ 1 * T * Real.exp (1100 * (10 : ℝ) ^ 10) := by rw [hpow]; gcongr
      _ = T * Real.exp (1100 * (10 : ℝ) ^ 10) := by rw [one_mul]
      _ < T * Real.exp ((10 : ℝ) ^ 15) := mul_lt_mul_of_pos_left hexp_lt hT_pos
  have h2 : (1 / (132 * k)) * T *
        (Real.log (Real.log T) * Real.log (Real.log (Real.log T))) ^ 2 *
        (Real.log T) ^ (k * Real.log (Real.log (Real.log T))) <
      T * Real.exp ((10 : ℝ) ^ 15) := by
    have hsq : (Real.log (Real.log T) * Real.log (Real.log (Real.log T))) ^ 2 < Real.exp 80 := by
      have hprod : Real.log (Real.log T) * Real.log (Real.log (Real.log T)) <
          4 * (10 : ℝ) ^ 11 := by
        rw [hlog2T]
        calc (10 : ℝ) ^ 10 * Real.log ((10 : ℝ) ^ 10) ≤ (10 : ℝ) ^ 10 * 30 := by gcongr
          _ < 4 * (10 : ℝ) ^ 11 := by norm_num
      have h1' : (4 * (10 : ℝ) ^ 11) ^ 2 < (2 : ℝ) ^ 80 := by norm_num
      have h2' : (2 : ℝ) ^ 80 ≤ Real.exp ((80 : ℕ) : ℝ) := two_pow_le_exp_nat 80
      rw [Nat.cast_ofNat] at h2'
      have hsq_nn : 0 ≤ Real.log (Real.log T) * Real.log (Real.log (Real.log T)) := by
        rw [hlog2T]; positivity
      exact (pow_le_pow_left₀ hsq_nn hprod.le 2).trans_lt (h1'.trans_le h2')
    have hpow : (Real.log T) ^ (k * Real.log (Real.log (Real.log T))) ≤
        Real.exp (300 * (10 : ℝ) ^ 10) := by
      rw [hlogT, ← Real.exp_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_exp]
      calc (10 : ℝ) ^ 10 * (k * Real.log ((10 : ℝ) ^ 10))
          ≤ (10 : ℝ) ^ 10 * (10 * 30) := by dsimp [k]; gcongr
        _ = 300 * (10 : ℝ) ^ 10 := by ring
    have hfac : (1 / (132 * k)) ≤ 1 := by dsimp [k]; norm_num
    have hexp_lt : Real.exp (80 + 300 * (10 : ℝ) ^ 10) < Real.exp ((10 : ℝ) ^ 15) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpow_nn : 0 ≤ (Real.log T) ^ (k * Real.log (Real.log (Real.log T))) :=
      Real.rpow_nonneg hlogT_nn _
    calc (1 / (132 * k)) * T *
          (Real.log (Real.log T) * Real.log (Real.log (Real.log T))) ^ 2 *
          (Real.log T) ^ (k * Real.log (Real.log (Real.log T)))
        ≤ 1 * T * Real.exp 80 * Real.exp (300 * (10 : ℝ) ^ 10) := by gcongr
      _ = T * Real.exp (80 + 300 * (10 : ℝ) ^ 10) := by rw [one_mul, mul_assoc, ← Real.exp_add]
      _ < T * Real.exp ((10 : ℝ) ^ 15) := mul_lt_mul_of_pos_left hexp_lt hT_pos
  have hm1 : b₃ * ((1 / (132 * k)) * T * (Real.log T) ^ (11 * k ^ 2)) <
      b₃ * ∫ V in T₃..(Real.exp (33 * (2 * k + 1))), f V :=
    mul_lt_mul_of_pos_left (h1.trans_le hint_ge) hb₃
  have hm2 : b₃ * ((1 / (132 * k)) * T *
        (Real.log (Real.log T) * Real.log (Real.log (Real.log T))) ^ 2 *
        (Real.log T) ^ (k * Real.log (Real.log (Real.log T)))) <
      b₃ * ∫ V in T₃..(Real.exp (33 * (2 * k + 1))), f V :=
    mul_lt_mul_of_pos_left (h2.trans_le hint_ge) hb₃
  refine ⟨?_, ?_⟩
  · refine hm1.trans_eq' ?_; ring
  · refine hm2.trans_eq' ?_; ring

/-- Counterexample for the first-integral coefficient in $D_3(k)$ (`line 196` of
`arXiv:2407.20023v1`) at $k = 2$ and $T = \exp(\exp((10000 \cdot 2)^2))$: with
$T_1 = 10 \sqrt{\log \log T} = 200000$, one has $2 k < 2 T_1$, and
$\int_{-\infty}^{T_1} e^{2 k V} T\,dV = \frac{T}{2 k} e^{2 T_1 k} > \frac{T}{2 T_1} e^{2 T_1 k}$.
-/
theorem erratum_d3_first_integral_coeff :
    let k : ℝ := 2
    let T : ℝ := Real.exp (Real.exp ((10000 * 2 : ℝ) ^ 2))
    let T₁ : ℝ := 10 * Real.sqrt (Real.log (Real.log T))
    T₁ = 200000 ∧ 2 * k < 2 * T₁ ∧
      ∫ V in Set.Iic T₁, Real.exp (2 * k * V) * T = T / (2 * k) * Real.exp (2 * T₁ * k) ∧
      T / (2 * T₁) * Real.exp (2 * T₁ * k) < ∫ V in Set.Iic T₁, Real.exp (2 * k * V) * T := by
  intro k T T₁
  have hT_pos : 0 < T := Real.exp_pos _
  have hlog2 : Real.log (Real.log T) = 20000 ^ 2 := by
    dsimp [T]; rw [Real.log_exp, Real.log_exp]; norm_num
  have hT₁ : T₁ = 200000 := by
    dsimp [T₁]
    rw [hlog2, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlt_k : 2 * k < 2 * T₁ := by rw [hT₁]; dsimp [k]; norm_num
  let F : ℝ → ℝ := fun V ↦ (T / (2 * k)) * Real.exp (2 * k * V)
  have hderiv : ∀ V, HasDerivAt F (Real.exp (2 * k * V) * T) V := fun V ↦ by
    have hd := (((hasDerivAt_id' V).const_mul (2 * k)).exp).const_mul (T / (2 * k))
    refine hd.congr_deriv ?_
    dsimp [k]; ring
  have hint_eq : ∫ V in Set.Iic T₁, Real.exp (2 * k * V) * T =
      T / (2 * k) * Real.exp (2 * T₁ * k) := by
    have hfi : ∀ a : ℝ, IntegrableOn (fun V ↦ Real.exp (2 * k * V) * T) (Set.Ioc a T₁) :=
      fun _ ↦ (Continuous.integrableOn_Ioc (by fun_prop))
    have hbd : ∀ᶠ a : ℝ in Filter.atBot,
        (∫ V in a..T₁, ‖Real.exp (2 * k * V) * T‖) ≤ F T₁ := by
      refine Filter.eventually_atBot.mpr ⟨T₁, fun a _ ↦ ?_⟩
      have hcongr : ∫ V in a..T₁, ‖Real.exp (2 * k * V) * T‖ =
          ∫ V in a..T₁, Real.exp (2 * k * V) * T :=
        intervalIntegral.integral_congr fun V _ ↦
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hT_pos.le)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun V _ ↦ hderiv V)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hF_nn : 0 ≤ F a := by
        dsimp [F]; exact mul_nonneg (div_nonneg hT_pos.le (by dsimp [k]; norm_num))
          (Real.exp_pos _).le
      linarith
    have hint_Iic : IntegrableOn (fun V ↦ Real.exp (2 * k * V) * T) (Set.Iic T₁) :=
      integrableOn_Iic_of_intervalIntegral_norm_bounded (F T₁) T₁ hfi Filter.tendsto_id hbd
    have htend : Filter.Tendsto F Filter.atBot (𝓝 0) := by
      have h1 : Filter.Tendsto (fun V : ℝ ↦ 2 * k * V) Filter.atBot Filter.atBot :=
        Filter.Tendsto.const_mul_atBot (by dsimp [k]; norm_num) Filter.tendsto_id
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa [F] using h2.const_mul (T / (2 * k))
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (fun V _ ↦ hderiv V) hint_Iic htend
    rw [hftc, sub_zero]
    dsimp [F]
    congr 2; ring
  have hlt_int : T / (2 * T₁) * Real.exp (2 * T₁ * k) <
      ∫ V in Set.Iic T₁, Real.exp (2 * k * V) * T := by
    rw [hint_eq]
    have hdiv : T / (2 * T₁) < T / (2 * k) :=
      div_lt_div_of_pos_left hT_pos (by dsimp [k]; norm_num) hlt_k
    exact mul_lt_mul_of_pos_right hdiv (Real.exp_pos _)
  exact ⟨hT₁, hlt_k, hint_eq, hlt_int⟩

/-- Unboundedness of $\mathcal{I}_{k, T}$ as $T \to \infty$ for $c_1 > 1$: for every
$M \in \mathbb{N}$, $M \le \mathcal{I}_{k, T}$ for all sufficiently large $T$. Thus the quantity
$\mathcal{I} e^{2 k N} D_2(k)$ in `line 168` of `arXiv:2407.20023v1` grows without bound in $T$,
whereas dropping the spurious $\mathcal{I}$ from `line 153` via the sharp `≤ 1` bound (`line 151`)
makes $C(k)$ independent of $T$. -/
theorem erratum_harperIndex_unbounded {c₁ c₂ k : ℝ} (hc₁ : 1 < c₁) (M : ℕ) :
    ∃ T₀ : ℝ, Real.exp 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → M ≤ harperIndex c₁ c₂ k T := by
  let A : ℝ := Real.sqrt (c₁ ^ (M - 1) * Real.exp (c₂ * k)) + Real.exp 1 + 1
  let T₀ : ℝ := Real.exp (Real.exp A)
  have hA_gt1 : 1 < A := by
    have hsq_nn : 0 ≤ Real.sqrt (c₁ ^ (M - 1) * Real.exp (c₂ * k)) := Real.sqrt_nonneg _
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    dsimp [A]; linarith
  have hT₀_gt : Real.exp 1 < T₀ :=
    Real.exp_lt_exp.mpr (hA_gt1.trans_le (by linarith [Real.add_one_le_exp A]))
  refine ⟨T₀, hT₀_gt, fun T hT ↦ ?_⟩
  by_cases hM1 : M ≤ 1
  · exact hM1.trans (one_le_harperIndex c₁ c₂ k T)
  · have hM2 : 2 ≤ M := by omega
    have hT_gt : Real.exp 1 < T := hT₀_gt.trans_le hT
    have hlog2T : A ≤ Real.log (Real.log T) := by
      have h1 : Real.exp A ≤ Real.log T :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
      exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    have hA_le_sq : c₁ ^ (M - 1) * Real.exp (c₂ * k) ≤ (Real.log (Real.log T)) ^ 2 := by
      have h1 : Real.sqrt (c₁ ^ (M - 1) * Real.exp (c₂ * k)) ≤ A := by
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        dsimp [A]; linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans hlog2T) 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hβM_le : harperBeta c₁ T M ≤ Real.exp (-c₂ * k) := by
      rw [show M = (M - 1) + 1 by omega, harperBeta_succ, show (-c₂ * k : ℝ) = -(c₂ * k) by ring,
        Real.exp_neg, ← one_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (Real.exp_pos _)]
      simpa [mul_one] using hA_le_sq
    have hlt := exp_neg_lt_harperBeta_harperIndex c₁ c₂ k T hc₁ hT_gt
    by_contra hlt_M
    have hle_M : harperIndex c₁ c₂ k T ≤ M := by omega
    have hmono := (harperBeta_strictMono hc₁ hT_gt).monotone hle_M
    linarith

end Papers.arxiv_2407_20023
