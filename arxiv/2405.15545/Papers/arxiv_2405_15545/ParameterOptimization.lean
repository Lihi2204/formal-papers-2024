module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.EquilibriumExamples

/-!
# Optimal Minibatch Size and Sampling Probability for Freya PAGE and Freya SGD

Formalization of the time-complexity upper bounds and parameter optimization theory for Freya PAGE
and Freya SGD under heterogeneous worker processing bounds $\tau$, covering $p^*(S)$, $S^*$,
closed-form regimes in $\frac{L_{\pm} \sqrt{m}}{L_-}$, large-scale choices, and Freya SGD minibatch
optimization under standard Lean axioms.

## Main declarations

* **Objectives & optimal probability**: `Papers.arxiv_2405_15545.pageTimeBound`,
  `Papers.arxiv_2405_15545.pageTimeBoundENNReal`,
  `Papers.arxiv_2405_15545.pageTimeBoundENNReal_ofReal`,
  `Papers.arxiv_2405_15545.pageNormTimeBound`,
  `Papers.arxiv_2405_15545.twelve_mul_pageNormTimeBound_le_pageTimeBound`,
  `Papers.arxiv_2405_15545.pageTimeBound_le_fortyEight_mul_pageNormTimeBound`,
  `Papers.arxiv_2405_15545.pageObjectiveF`, `Papers.arxiv_2405_15545.pageOptProbBound`,
  `Papers.arxiv_2405_15545.optimalProb`, `Papers.arxiv_2405_15545.optimalProb_pos`,
  `Papers.arxiv_2405_15545.optimalProb_le_one`,
  `Papers.arxiv_2405_15545.half_mul_pageOptProbBound_le_pageNormTimeBound`,
  `Papers.arxiv_2405_15545.pageNormTimeBound_optimalProb_le`,
  `Papers.arxiv_2405_15545.six_mul_pageOptProbBound_le_pageTimeBound`,
  `Papers.arxiv_2405_15545.pageTimeBound_optimalProb_le`.
* **Minibatch optimization, explicit regimes, large-scale & SGD**:
  `Papers.arxiv_2405_15545.pageBestBound`,
  `Papers.arxiv_2405_15545.half_mul_pageBestBound_le_pageNormTimeBound`,
  `Papers.arxiv_2405_15545.exists_opt_S_in_Icc`,
  `Papers.arxiv_2405_15545.exists_argmin_pageObjectiveF`,
  `Papers.arxiv_2405_15545.not_exists_argmin_pageObjectiveF_of_L_minus_zero`,
  `Papers.arxiv_2405_15545.rpage_opt_regime_mid`,
  `Papers.arxiv_2405_15545.rpage_opt_regime_low`,
  `Papers.arxiv_2405_15545.rpage_opt_regime_high`,
  `Papers.arxiv_2405_15545.pageIterBound_largeScale_le`,
  `Papers.arxiv_2405_15545.pageTimeBound_largeScale_le`,
  `Papers.arxiv_2405_15545.pageTimeBoundENNReal_largeScale_le`,
  `Papers.arxiv_2405_15545.largeScale_opt_lower_bound`,
  `Papers.arxiv_2405_15545.pageTimeBound_largeScale_ratio_le`,
  `Papers.arxiv_2405_15545.sgdTimeBound`, `Papers.arxiv_2405_15545.sgdTimeBound_opt_le`,
  `Papers.arxiv_2405_15545.half_mul_sgdTimeBound_opt_le`.

## Source correspondence
In `neurips_2024.tex` (`arXiv:2405.15545v1`): `\eqref{eq:compl_p_S_indep}`,
`\label{thm:rennala_sgd_indep}`.
## Formalization Notes
In `neurips_2024.tex` (`arXiv:2405.15545v1`), Theorem 5 (`\label{thm:opt_S_main}`, L385–399) writes
$S^* = \arg\min_{S \in \mathbb{N}} F(S)$ without $L_- > 0$; when $L_- = 0 < L_{\pm}$, $F(S)$ is
strictly decreasing in $S \ge 1$ and has no minimizer over $\mathbb{N}$
(`not_exists_argmin_pageObjectiveF_of_L_minus_zero`), whereas minimizing over $S \in [m]$
(`exists_opt_S_in_Icc`, Theorem 12 `\label{thm:opt_S}`) holds for all $L_- \ge 0$.
-/

public section
open Finset
open scoped BigOperators ENNReal NNReal
namespace Papers.arxiv_2405_15545

/-- Expected time complexity bound `T(p, S, τ)` of Freya PAGE in `ℝ` with constants `12`, `48`. -/
noncomputable def pageTimeBound {n : ℕ} (hn : 0 < n) (m S p delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ) : ℝ :=
  12 * equilTimeReal hn m τ + (48 * delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S)))
    * (p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ)
/-- Defining formula for `pageTimeBound`. -/
theorem pageTimeBound_def {n : ℕ} (hn : 0 < n) (m S p delta0 L_minus L_pm eps : ℝ) (τ : Fin n → ℝ) :
    pageTimeBound hn m S p delta0 L_minus L_pm eps τ = 12 * equilTimeReal hn m τ +
      (48 * delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S))) *
        (p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ) := by rfl
/-- Extended nonnegative real time complexity bound `T(p, S, τ)` in `ℝ≥0∞`. -/
noncomputable def pageTimeBoundENNReal {n : ℕ} (hn : 0 < n) (m S : ℝ≥0∞)
    (p delta0 L_minus L_pm eps : ℝ) (τ : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  12 * equilTime hn m τ + ENNReal.ofReal ((48 * delta0 / eps) *
    (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S.toReal)))) *
    (ENNReal.ofReal p * equilTime hn m τ + ENNReal.ofReal (1 - p) * equilTime hn S τ)
/-- Defining formula for `pageTimeBoundENNReal`. -/
theorem pageTimeBoundENNReal_def {n : ℕ} (hn : 0 < n) (m S : ℝ≥0∞) (p delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ≥0∞) : pageTimeBoundENNReal hn m S p delta0 L_minus L_pm eps τ =
      12 * equilTime hn m τ + ENNReal.ofReal ((48 * delta0 / eps) *
        (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S.toReal)))) *
        (ENNReal.ofReal p * equilTime hn m τ + ENNReal.ofReal (1 - p) * equilTime hn S τ) := by rfl
/-- Exact bridge between `pageTimeBoundENNReal` in `ℝ≥0∞` and `pageTimeBound` in `ℝ`. -/
theorem pageTimeBoundENNReal_ofReal {n : ℕ} (hn : 0 < n) {m S p delta0 L_minus L_pm eps : ℝ}
    (hm : 0 ≤ m) (hS : 0 ≤ S) (hp0 : 0 < p) (hp1 : p ≤ 1) (hdelta0 : 0 ≤ delta0)
    (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    pageTimeBoundENNReal hn (ENNReal.ofReal m) (ENNReal.ofReal S) p delta0 L_minus L_pm eps
      (fun i ↦ ENNReal.ofReal (τ i)) =
      ENNReal.ofReal (pageTimeBound hn m S p delta0 L_minus L_pm eps τ) := by
  rw [pageTimeBoundENNReal_def, pageTimeBound_def, ENNReal.toReal_ofReal hS,
    equilTime_ofReal hn hm hτ, equilTime_ofReal hn hS hτ]
  have htm := equilTimeReal_nonneg hn hm hτ; have htS := equilTimeReal_nonneg hn hS hτ
  have hpref := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hdelta0) heps.le)
    (add_nonneg hLm (mul_nonneg hLpm (Real.sqrt_nonneg ((1 - p) / (p * S)))))
  rw [show (12 : ℝ≥0∞) * ENNReal.ofReal (equilTimeReal hn m τ) =
      ENNReal.ofReal (12 * equilTimeReal hn m τ) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hp1),
    ← ENNReal.ofReal_add (mul_nonneg hp0.le htm) (mul_nonneg (sub_nonneg.2 hp1) htS),
    ← ENNReal.ofReal_mul hpref, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) htm)
      (mul_nonneg hpref (add_nonneg (mul_nonneg hp0.le htm) (mul_nonneg (sub_nonneg.2 hp1) htS)))]

/-- Normalized time complexity objective stripping the numerical constants `12` and `48`. -/
noncomputable def pageNormTimeBound {n : ℕ} (hn : 0 < n) (m S p delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ) : ℝ :=
  equilTimeReal hn m τ + (delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S))) *
    (p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ)
/-- Defining formula for `pageNormTimeBound`. -/
theorem pageNormTimeBound_def {n : ℕ} (hn : 0 < n) (m S p delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ) : pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ =
      equilTimeReal hn m τ + (delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S))) *
        (p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ) := by rfl
/-- `pageTimeBound` dominates `12 * pageNormTimeBound` when the iteration term is nonnegative. -/
theorem twelve_mul_pageNormTimeBound_le_pageTimeBound {n : ℕ} (hn : 0 < n)
    {m S p delta0 L_minus L_pm eps : ℝ} (hm : 0 ≤ m) (hS : 0 ≤ S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    12 * pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ ≤
      pageTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  rw [pageNormTimeBound_def, pageTimeBound_def]
  linear_combination 36 * mul_nonneg (mul_nonneg (div_nonneg hdelta0 heps.le)
    (add_nonneg hLm (mul_nonneg hLpm (Real.sqrt_nonneg ((1 - p) / (p * S))))))
    (add_nonneg (mul_nonneg hp0 (equilTimeReal_nonneg hn hm hτ))
      (mul_nonneg (sub_nonneg.2 hp1) (equilTimeReal_nonneg hn hS hτ)))
/-- `pageTimeBound` is bounded above by `48 * pageNormTimeBound` whenever `0 ≤ m` and `τ > 0`. -/
theorem pageTimeBound_le_fortyEight_mul_pageNormTimeBound {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 ≤ m)
    (S p delta0 L_minus L_pm eps : ℝ) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    pageTimeBound hn m S p delta0 L_minus L_pm eps τ ≤
      48 * pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  rw [pageTimeBound_def, pageNormTimeBound_def]
  linear_combination 36 * equilTimeReal_nonneg hn hm hτ

/-- Auxiliary minibatch objective `F(S) = L_- * t^*(S) + L_± * √(t^*(m) * t^*(S) / S)`. -/
noncomputable def pageObjectiveF {n : ℕ} (hn : 0 < n) (m S L_minus L_pm : ℝ) (τ : Fin n → ℝ) : ℝ :=
  L_minus * equilTimeReal hn S τ +
    L_pm * Real.sqrt (equilTimeReal hn m τ * equilTimeReal hn S τ / S)
/-- Defining formula for `pageObjectiveF`. -/
theorem pageObjectiveF_def {n : ℕ} (hn : 0 < n) (m S L_minus L_pm : ℝ) (τ : Fin n → ℝ) :
    pageObjectiveF hn m S L_minus L_pm τ = L_minus * equilTimeReal hn S τ +
      L_pm * Real.sqrt (equilTimeReal hn m τ * equilTimeReal hn S τ / S) := by rfl
/-- Time complexity objective `t^*(m) + (δ^0 / ε) * min(L_- * t^*(m), F(S))` optimizing `p`. -/
noncomputable def pageOptProbBound {n : ℕ} (hn : 0 < n) (m S delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ) : ℝ :=
  equilTimeReal hn m τ +
    (delta0 / eps) * min (L_minus * equilTimeReal hn m τ) (pageObjectiveF hn m S L_minus L_pm τ)
/-- Defining formula for `pageOptProbBound`. -/
theorem pageOptProbBound_def {n : ℕ} (hn : 0 < n) (m S delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ) : pageOptProbBound hn m S delta0 L_minus L_pm eps τ = equilTimeReal hn m τ +
      (delta0 / eps) * min (L_minus * equilTimeReal hn m τ)
        (pageObjectiveF hn m S L_minus L_pm τ) := by rfl
/-- Optimal full-gradient sampling probability `p^*(S)` in `(0, 1]`. -/
noncomputable def optimalProb {n : ℕ} (hn : 0 < n) (m S L_minus L_pm : ℝ) (τ : Fin n → ℝ) : ℝ :=
  if L_minus * equilTimeReal hn m τ ≤ pageObjectiveF hn m S L_minus L_pm τ then 1
  else equilTimeReal hn S τ / equilTimeReal hn m τ
/-- Defining formula for `optimalProb`. -/
theorem optimalProb_def {n : ℕ} (hn : 0 < n) (m S L_minus L_pm : ℝ) (τ : Fin n → ℝ) :
    optimalProb hn m S L_minus L_pm τ =
      if L_minus * equilTimeReal hn m τ ≤ pageObjectiveF hn m S L_minus L_pm τ then 1
      else equilTimeReal hn S τ / equilTimeReal hn m τ := by rfl
/-- Strict positivity `0 < optimalProb hn m S L_minus L_pm τ` for `0 < m`, `0 < S`, and `τ > 0`. -/
theorem optimalProb_pos {n : ℕ} (hn : 0 < n) {m S : ℝ} (hm : 0 < m) (hS : 0 < S) (L_minus L_pm : ℝ)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) : 0 < optimalProb hn m S L_minus L_pm τ := by
  rw [optimalProb_def]; split_ifs
  exacts [zero_lt_one, div_pos (equilTimeReal_pos hn hS.le hτ) (equilTimeReal_pos hn hm.le hτ)]
/-- Upper bound `optimalProb ≤ 1` for `0 < m`, `0 < S`, `0 ≤ L_minus`, `0 ≤ L_pm`, and `τ > 0`. -/
theorem optimalProb_le_one {n : ℕ} (hn : 0 < n) {m S L_minus L_pm : ℝ} (hm : 0 < m) (hS : 0 < S)
    (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    optimalProb hn m S L_minus L_pm τ ≤ 1 := by
  rw [optimalProb_def]; split_ifs with h; · exact le_rfl
  push Not at h; rw [pageObjectiveF_def] at h
  have hnn := mul_nonneg hLpm (Real.sqrt_pos.2 (div_pos
    (mul_pos (equilTimeReal_pos hn hm.le hτ) (equilTimeReal_pos hn hS.le hτ)) hS)).le
  exact (div_le_one (equilTimeReal_pos hn hm.le hτ)).2 (lt_of_mul_lt_mul_left (by linarith) hLm).le

/-- Lower bound in probability optimization: `(1 / 2) * pageOptProbBound ≤ pageNormTimeBound`. -/
theorem half_mul_pageOptProbBound_le_pageNormTimeBound {n : ℕ} (hn : 0 < n)
    {m S p delta0 L_minus L_pm eps : ℝ} (hm : 0 < m) (hS : 0 < S) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    (1 / 2 : ℝ) * pageOptProbBound hn m S delta0 L_minus L_pm eps τ ≤
      pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  rw [pageOptProbBound_def, pageNormTimeBound_def]
  set tm := equilTimeReal hn m τ; set tS := equilTimeReal hn S τ
  have htm := equilTimeReal_pos hn hm.le hτ; have htS := equilTimeReal_pos hn hS.le hτ
  have hp_sub : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hlin_nn := add_nonneg (mul_nonneg hp0.le htm.le) (mul_nonneg hp_sub htS.le)
  suffices hinner : (1 / 2 : ℝ) * min (L_minus * tm) (pageObjectiveF hn m S L_minus L_pm τ) ≤
      (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S))) * (p * tm + (1 - p) * tS) by
    linarith [mul_le_mul_of_nonneg_left hinner (div_nonneg hdelta0 heps.le)]
  rw [add_mul]; by_cases hp_half : (1 / 2 : ℝ) ≤ p
  · linear_combination mul_le_mul_of_nonneg_left
      (min_le_left (L_minus * tm) (pageObjectiveF hn m S L_minus L_pm τ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) + mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg hp_sub htS.le] : (1 / 2 : ℝ) * tm ≤ p * tm + (1 - p) * tS) hLm +
      mul_nonneg (mul_nonneg hLpm (Real.sqrt_nonneg ((1 - p) / (p * S)))) hlin_nn
  · push Not at hp_half
    have hmin := mul_le_mul_of_nonneg_left
      (min_le_right (L_minus * tm) (pageObjectiveF hn m S L_minus L_pm τ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsq_rad : (2 * (1 - p)) ^ 2 * (tm * tS / S) ≤
        ((1 - p) / (p * S)) * (p * tm + (1 - p) * tS) ^ 2 :=
      (le_of_eq (by field_simp [hp0.ne', hS.ne']; ring)).trans (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (p * tm - (1 - p) * tS)] :
          4 * (p * tm) * ((1 - p) * tS) ≤ (p * tm + (1 - p) * tS) ^ 2)
        (div_nonneg hp_sub (mul_pos hp0 hS).le))
    have hrt : (1 / 2 : ℝ) * Real.sqrt (tm * tS / S) ≤
        Real.sqrt ((1 - p) / (p * S)) * (p * tm + (1 - p) * tS) :=
      (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 2 * (1 - p))
        (Real.sqrt_nonneg (tm * tS / S))).trans (by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (1 - p)), ← Real.sqrt_mul (sq_nonneg _),
            ← Real.sqrt_sq hlin_nn, ← Real.sqrt_mul (div_nonneg hp_sub (mul_pos hp0 hS).le)]
          exact Real.sqrt_le_sqrt hsq_rad)
    have hF : pageObjectiveF hn m S L_minus L_pm τ =
        L_minus * tS + L_pm * Real.sqrt (tm * tS / S) := rfl
    rw [hF] at hmin ⊢
    linear_combination hmin + mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg hp0.le htm.le] : (1 / 2 : ℝ) * tS ≤ p * tm + (1 - p) * tS) hLm +
      mul_le_mul_of_nonneg_left hrt hLpm
/-- Upper bound at `p = optimalProb`: `pageNormTimeBound ≤ 2 * pageOptProbBound`. -/
theorem pageNormTimeBound_optimalProb_le {n : ℕ} (hn : 0 < n) {m S delta0 L_minus L_pm eps : ℝ}
    (hm : 0 < m) (hS : 0 < S) (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm)
    (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    pageNormTimeBound hn m S (optimalProb hn m S L_minus L_pm τ) delta0 L_minus L_pm eps τ ≤
      2 * pageOptProbBound hn m S delta0 L_minus L_pm eps τ := by
  rw [pageNormTimeBound_def, pageOptProbBound_def, optimalProb_def]
  set tm := equilTimeReal hn m τ; set tS := equilTimeReal hn S τ
  have htm : 0 < tm := equilTimeReal_pos hn hm.le hτ
  have htS : 0 < tS := equilTimeReal_pos hn hS.le hτ
  have hde : 0 ≤ delta0 / eps := div_nonneg hdelta0 heps.le
  split_ifs with h
  · rw [min_eq_left h]
    simp only [sub_self, zero_div, Real.sqrt_zero, mul_zero, add_zero, one_mul, zero_mul]
    linarith [mul_nonneg hde (mul_nonneg hLm htm.le)]
  · push Not at h; rw [min_eq_right h.le]; have hp0 : 0 < tS / tm := div_pos htS htm
    have hlin_le : (tS / tm) * tm + (1 - tS / tm) * tS ≤ 2 * tS := by
      linarith [div_mul_cancel₀ tS htm.ne',
        mul_le_mul_of_nonneg_right (sub_le_self 1 hp0.le) htS.le]
    have harg_le := (div_le_div_of_nonneg_right (sub_le_self 1 hp0.le) (mul_pos hp0 hS).le).trans_eq
      (show 1 / ((tS / tm) * S) = tm / (tS * S) by field_simp [htm.ne', htS.ne', hS.ne'])
    have hsqrt_le : Real.sqrt ((1 - tS / tm) / ((tS / tm) * S)) * tS ≤ Real.sqrt (tm * tS / S) := by
      rw [show Real.sqrt ((1 - tS / tm) / ((tS / tm) * S)) * tS =
          Real.sqrt (((1 - tS / tm) / ((tS / tm) * S)) * tS ^ 2) by
        rw [Real.sqrt_mul' _ (sq_nonneg tS), Real.sqrt_sq htS.le]]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right harg_le (sq_nonneg tS)).trans_eq
        (by field_simp [htS.ne', hS.ne']))
    have hprod_le : (L_minus + L_pm * Real.sqrt ((1 - tS / tm) / ((tS / tm) * S))) *
        ((tS / tm) * tm + (1 - tS / tm) * tS) ≤ 2 * pageObjectiveF hn m S L_minus L_pm τ :=
      (mul_le_mul_of_nonneg_left hlin_le (add_nonneg hLm (mul_nonneg hLpm
        (Real.sqrt_nonneg _)))).trans (by
          rw [pageObjectiveF_def]; linear_combination 2 * mul_le_mul_of_nonneg_left hsqrt_le hLpm)
    linarith [mul_le_mul_of_nonneg_left hprod_le hde]
/-- Two-sided lower bound for `pageTimeBound`: `6 * pageOptProbBound ≤ pageTimeBound`. -/
theorem six_mul_pageOptProbBound_le_pageTimeBound {n : ℕ} (hn : 0 < n)
    {m S p delta0 L_minus L_pm eps : ℝ} (hm : 0 < m) (hS : 0 < S) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    6 * pageOptProbBound hn m S delta0 L_minus L_pm eps τ ≤
      pageTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  linarith [half_mul_pageOptProbBound_le_pageNormTimeBound hn hm hS hp0 hp1 hdelta0 hLm hLpm heps
      hτ, twelve_mul_pageNormTimeBound_le_pageTimeBound hn hm.le hS.le hp0.le hp1 hdelta0 hLm hLpm
      heps hτ]
/-- Two-sided upper bound for `pageTimeBound`: `pageTimeBound ≤ 96 * pageOptProbBound`. -/
theorem pageTimeBound_optimalProb_le {n : ℕ} (hn : 0 < n) {m S delta0 L_minus L_pm eps : ℝ}
    (hm : 0 < m) (hS : 0 < S) (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm)
    (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    pageTimeBound hn m S (optimalProb hn m S L_minus L_pm τ) delta0 L_minus L_pm eps τ ≤
      96 * pageOptProbBound hn m S delta0 L_minus L_pm eps τ := by
  linarith [pageTimeBound_le_fortyEight_mul_pageNormTimeBound hn hm.le S
      (optimalProb hn m S L_minus L_pm τ) delta0 L_minus L_pm eps hτ,
    pageNormTimeBound_optimalProb_le hn hm hS hdelta0 hLm hLpm heps hτ]

/-- Optimal Freya PAGE time complexity bound minimizing over minibatch sizes `S ∈ [1, m]`. -/
noncomputable def pageBestBound {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    (delta0 L_minus L_pm eps : ℝ) (τ : Fin n → ℝ) : ℝ :=
  equilTimeReal hn m τ + (delta0 / eps) * min (L_minus * equilTimeReal hn m τ)
    ((Finset.Icc 1 m).inf' (Finset.nonempty_Icc.2 hm)
      fun S : ℕ ↦ pageObjectiveF hn m S L_minus L_pm τ)
/-- Defining formula for `pageBestBound`. -/
theorem pageBestBound_def {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m) (delta0 L_minus L_pm eps : ℝ)
    (τ : Fin n → ℝ) : pageBestBound hn hm delta0 L_minus L_pm eps τ = equilTimeReal hn m τ +
      (delta0 / eps) * min (L_minus * equilTimeReal hn m τ)
        ((Finset.Icc 1 m).inf' (Finset.nonempty_Icc.2 hm)
          fun S : ℕ ↦ pageObjectiveF hn m S L_minus L_pm τ) := by rfl
private lemma bestMin_le_optProbMin {n m S : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 1 ≤ S)
    {L_minus L_pm : ℝ} (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    min (L_minus * equilTimeReal hn m τ) ((Finset.Icc 1 m).inf' (Finset.nonempty_Icc.2 hm)
      fun k : ℕ ↦ pageObjectiveF hn m k L_minus L_pm τ) ≤
      min (L_minus * equilTimeReal hn m τ) (pageObjectiveF hn m S L_minus L_pm τ) := by
  by_cases hSm : S ≤ m; · exact min_le_min_left _ (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hS, hSm⟩))
  push Not at hSm; refine (min_le_left _ _).trans (le_min le_rfl ?_); rw [pageObjectiveF_def]
  linarith [mul_le_mul_of_nonneg_left (equilTimeReal_mono_S hn (Nat.cast_le.2 hSm.le) hτ) hLm,
    mul_nonneg hLpm (Real.sqrt_nonneg (equilTimeReal hn m τ * equilTimeReal hn S τ / S))]
/-- Universal lower bound over all `S ≥ 1` (`S : ℕ`) and `p ∈ (0, 1]`. -/
theorem half_mul_pageBestBound_le_pageNormTimeBound {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {S : ℕ} (hS : 1 ≤ S) {p delta0 L_minus L_pm eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    (1 / 2 : ℝ) * pageBestBound hn hm delta0 L_minus L_pm eps τ ≤
      pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
    (half_mul_pageOptProbBound_le_pageNormTimeBound hn (Nat.cast_pos.2 hm)
      (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hS)) hp0 hp1 hdelta0 hLm hLpm heps hτ)
  rw [pageBestBound_def, pageOptProbBound_def]
  linarith [mul_le_mul_of_nonneg_left (bestMin_le_optProbMin hn hm hS hLm hLpm hτ)
    (div_nonneg hdelta0 heps.le)]
/-- Attainment of `2 * pageBestBound` at some `S_star ∈ Finset.Icc 1 m` and `p = optimalProb`. -/
theorem exists_opt_S_in_Icc {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {delta0 L_minus L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm)
    (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    ∃ S_star ∈ Finset.Icc 1 m, pageNormTimeBound hn m S_star
      (optimalProb hn m S_star L_minus L_pm τ) delta0 L_minus L_pm eps τ ≤
      2 * pageBestBound hn hm delta0 L_minus L_pm eps τ := by
  obtain ⟨S, hmem, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.2 hm)
    fun S : ℕ ↦ pageObjectiveF hn m S L_minus L_pm τ
  have hub := pageNormTimeBound_optimalProb_le hn (Nat.cast_pos.2 hm)
    (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 hmem).1))
    hdelta0 hLm hLpm heps hτ
  exact ⟨S, hmem, by rwa [pageOptProbBound_def, ← hmin, ← pageBestBound_def] at hub⟩
/-- Existence of a global minimizer `S_star ≥ 1` of `pageObjectiveF` over all `S ≥ 1` (when
`0 < L_minus`) that simultaneously achieves `2 * pageBestBound` at `p = optimalProb`. -/
theorem exists_argmin_pageObjectiveF {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {delta0 L_minus L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLm : 0 < L_minus) (hLpm : 0 ≤ L_pm)
    (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    ∃ S_star : ℕ, 1 ≤ S_star ∧
      (∀ S : ℕ, 1 ≤ S → pageObjectiveF hn m S_star L_minus L_pm τ ≤
        pageObjectiveF hn m S L_minus L_pm τ) ∧
      pageNormTimeBound hn m S_star (optimalProb hn m S_star L_minus L_pm τ) delta0 L_minus
        L_pm eps τ ≤ 2 * pageBestBound hn hm delta0 L_minus L_pm eps τ := by
  set R : ℝ := ∑ i : Fin n, (τ i)⁻¹
  have hR_pos : 0 < R := Finset.sum_pos (fun i _ ↦ inv_pos.2 (hτ i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlin : ∀ S : ℕ, (L_minus * R⁻¹) * S ≤ pageObjectiveF hn m S L_minus L_pm τ := fun S ↦ by
    have ht : R⁻¹ * S ≤ equilTimeReal hn S τ := le_equilTimeReal_iff.2 fun j ↦ by
      rw [equilTermReal_apply]; exact mul_le_mul (inv_anti₀ (sum_Iic_inv_pos hτ j)
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ inv_nonneg.2 (hτ i).le))
        (by linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]) (Nat.cast_nonneg S)
        (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)
    rw [pageObjectiveF_def, mul_assoc]; linarith [mul_le_mul_of_nonneg_left ht hLm.le,
      mul_nonneg hLpm (Real.sqrt_nonneg (equilTimeReal hn m τ * equilTimeReal hn S τ / S))]
  set F1 := pageObjectiveF hn m (1 : ℕ) L_minus L_pm τ
  set N : ℕ := max m (Nat.ceil (F1 / (L_minus * R⁻¹)))
  have hN_pos : 0 < N := lt_of_lt_of_le hm (le_max_left _ _)
  obtain ⟨S_star, hmem, hminN⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.2 hN_pos)
    fun S : ℕ ↦ pageObjectiveF hn m S L_minus L_pm τ
  have hS1 : 1 ≤ S_star := (Finset.mem_Icc.1 hmem).1
  have hglobal : ∀ S : ℕ, 1 ≤ S →
      pageObjectiveF hn m S_star L_minus L_pm τ ≤ pageObjectiveF hn m S L_minus L_pm τ :=
    fun S hS ↦ by
      by_cases hSN : S ≤ N; · rw [← hminN]; exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hS, hSN⟩)
      push Not at hSN
      have hle_F1 : pageObjectiveF hn m S_star L_minus L_pm τ ≤ F1 :=
        hminN ▸ Finset.inf'_le (fun k : ℕ ↦ pageObjectiveF hn m k L_minus L_pm τ)
          (Finset.mem_Icc.2 ⟨le_rfl, hN_pos⟩)
      have hF1_le := (div_le_iff₀ (mul_pos hLm (inv_pos.2 hR_pos))).1
        ((Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right m _).trans hSN.le)))
      exact hle_F1.trans ((by linarith : F1 ≤ (L_minus * R⁻¹) * S).trans (hlin S))
  have hub := pageNormTimeBound_optimalProb_le hn (Nat.cast_pos.2 hm)
    (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1)) hdelta0 hLm.le hLpm heps hτ
  have hmin_eq := le_antisymm (min_le_min_left _ ((Finset.le_inf'_iff _ _).2 fun S hSm ↦
    hglobal S (Finset.mem_Icc.1 hSm).1)) (bestMin_le_optProbMin hn hm hS1 hLm.le hLpm hτ)
  exact ⟨S_star, hS1, hglobal, by rwa [pageOptProbBound_def, hmin_eq, ← pageBestBound_def] at hub⟩
/-- Counterexample (`n = 1`, `m = 2`, `L_- = 0`, `L_± = 1`, `τ = ![1]`): when `L_- = 0 < L_±`,
`pageObjectiveF` is strictly decreasing for `S ≥ 1` and has no minimizer over `S ≥ 1`. -/
theorem not_exists_argmin_pageObjectiveF_of_L_minus_zero :
    ¬ ∃ S_star : ℕ, 1 ≤ S_star ∧
      ∀ S : ℕ, 1 ≤ S → pageObjectiveF (by omega : 0 < 1) (2 : ℝ) (S_star : ℝ) 0 1 ![1] ≤
        pageObjectiveF (by omega : 0 < 1) (2 : ℝ) (S : ℝ) 0 1 ![1] := by
  have heq : ∀ W : ℝ, equilTimeReal (by omega : 0 < 1) W ![1] = W + 1 := fun W ↦ by
    rw [equilTimeReal_def]; simp [equilTermReal_apply]
  rintro ⟨S, hS1, hmin⟩
  have hlt := hmin (S + 1) (by omega)
  simp only [pageObjectiveF_def, heq, zero_mul, zero_add, one_mul, Nat.cast_add,
    Nat.cast_one] at hlt
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS1
  have hrad : (2 + 1) * ((S : ℝ) + 1 + 1) / ((S : ℝ) + 1) < (2 + 1) * ((S : ℝ) + 1) / (S : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hS_pos]; nlinarith
  exact not_lt_of_ge hlt (Real.sqrt_lt_sqrt (by positivity) hrad)

private lemma le_sqrt_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt h
private lemma equilTimeReal_div_le_div {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    equilTimeReal hn b τ / b ≤ equilTimeReal hn a τ / a := by
  have hb : 0 < b := ha.trans_le hab; rw [div_le_div_iff₀ hb ha]
  exact (le_of_eq (by field_simp [hb.ne'])).trans
    (mul_le_mul_of_nonneg_right (div_mul_equilTimeReal_le hn ha hab hτ) hb.le)
private lemma half_mul_equilTimeReal_le_div_mul {n : ℕ} (hn : 0 < n) {m S_star : ℝ} (hm : 0 < m)
    (hlo : (n : ℝ) ≤ S_star) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    (1 / 2 : ℝ) * equilTimeReal hn S_star τ ≤ (S_star / m) * equilTimeReal hn m τ := by
  obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn m τ; rw [← hj]
  refine (mul_le_mul_of_nonneg_left (equilTimeReal_le_equilTermReal hn S_star τ j)
    (by norm_num)).trans ?_
  rw [equilTermReal_apply, equilTermReal_apply, mul_left_comm (1 / 2 : ℝ),
    mul_left_comm (S_star / m)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)
  have hj_le : ((j.1 : ℝ) + 1) ≤ S_star :=
    (show ((j.1 : ℝ) + 1) ≤ n by exact_mod_cast j.2).trans hlo
  nlinarith [div_mul_cancel₀ S_star hm.ne', div_nonneg ((Nat.cast_pos.2 hn).le.trans hlo) hm.le,
    (Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
private lemma smooth_le_two_mul_of_sq_le {p S L_minus L_pm : ℝ} (hp : 0 < p) (hS : 0 < S)
    (hLm : 0 < L_minus) (hLpm : 0 < L_pm) (hpS : (L_pm / L_minus) ^ 2 ≤ p * S) :
    L_minus + L_pm * Real.sqrt ((1 - p) / (p * S)) ≤ 2 * L_minus := by
  have harg : (1 - p) / (p * S) ≤ (L_minus / L_pm) ^ 2 :=
    ((div_le_div_of_nonneg_right (sub_le_self 1 hp.le) (mul_pos hp hS).le).trans
      (one_div_le_one_div_of_le (sq_pos_of_pos (div_pos hLpm hLm)) hpS)).trans_eq
      (by field_simp [hLm.ne', hLpm.ne'])
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨(div_pos hLm hLpm).le, harg⟩) hLpm.le,
    mul_div_cancel₀ L_minus hLpm.ne']
private lemma pageIterTerm_le {n : ℕ} (hn : 0 < n) {m S B p C L_minus L_pm : ℝ}
    (hm : 0 ≤ m) (hS : 0 ≤ S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) {τ : Fin n → ℝ}
    (hτ : ∀ i, 0 < τ i) (hsm : L_minus + L_pm * Real.sqrt ((1 - p) / (p * S)) ≤ 2 * C)
    (hlin : p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ ≤ 2 * equilTimeReal hn B τ) :
    (L_minus + L_pm * Real.sqrt ((1 - p) / (p * S))) *
      (p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ) ≤ 4 * C * equilTimeReal hn B τ :=
  (mul_le_mul hsm hlin (add_nonneg (mul_nonneg hp0 (equilTimeReal_nonneg hn hm hτ))
    (mul_nonneg (sub_nonneg.2 hp1) (equilTimeReal_nonneg hn hS hτ))) (by linarith)).trans_eq
    (by ring)
private lemma c_mul_le_pageNormTimeBound {n : ℕ} (hn : 0 < n)
    {m S B p c delta0 L_minus L_pm eps : ℝ} (hm : 0 < m) (hS : 0 < S) (hB : 0 ≤ B) (hBm : B ≤ m)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hc1 : c ≤ 1) (hdelta0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus)
    (hLpm : 0 ≤ L_pm) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i)
    (h2 : c * (L_minus * equilTimeReal hn B τ) ≤ pageObjectiveF hn m S L_minus L_pm τ) :
    (c / 2) * (equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn B τ) ≤
      pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  have hprob := half_mul_pageOptProbBound_le_pageNormTimeBound hn hm hS hp0 hp1
    hdelta0 hLm hLpm heps hτ
  rw [pageOptProbBound_def] at hprob
  have h1 : c * (L_minus * equilTimeReal hn B τ) ≤ L_minus * equilTimeReal hn m τ :=
    (mul_le_mul_of_nonneg_right hc1 (mul_nonneg hLm (equilTimeReal_nonneg hn hB hτ))).trans
      (by simpa using mul_le_mul_of_nonneg_left (equilTimeReal_mono_S hn hBm hτ) hLm)
  linear_combination hprob + (1 / 2) * mul_le_mul_of_nonneg_right hc1
    (equilTimeReal_nonneg hn hm.le hτ) +
    (1 / 2) * mul_le_mul_of_nonneg_left (le_min h1 h2) (div_nonneg hdelta0 heps.le)

/-- Mid-ratio regime `n ≤ L_± * √m / L_- ≤ m`: `S^*` and `p^*` are optimal within constants. -/
theorem rpage_opt_regime_mid {n : ℕ} (hn : 0 < n) {m delta0 L_minus L_pm eps : ℝ} (hm : 0 < m)
    (hLm : 0 < L_minus) (hLpm : 0 < L_pm) (hlo : (n : ℝ) ≤ L_pm * Real.sqrt m / L_minus)
    (hhi : L_pm * Real.sqrt m / L_minus ≤ m) (hdelta0 : 0 ≤ delta0) (heps : 0 < eps)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    let S_star := L_pm * Real.sqrt m / L_minus; let p_star := L_pm / (L_minus * Real.sqrt m)
    pageNormTimeBound hn m S_star p_star delta0 L_minus L_pm eps τ ≤
        4 * (equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn S_star τ) ∧
      ∀ S : ℝ, 1 ≤ S → ∀ p : ℝ, 0 < p → p ≤ 1 → (1 / (2 * Real.sqrt 2)) *
        (equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn S_star τ) ≤
          pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  intro S_star p_star; have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hS_star_pos : 0 < S_star := div_pos (mul_pos hLpm hsm_pos) hLm
  have hp_star_eq : p_star = S_star / m := by
    dsimp [p_star, S_star]; have := Real.mul_self_sqrt hm.le
    field_simp [hLm.ne', hsm_pos.ne', hm.ne']; nlinarith
  have hp_star_pos : 0 < p_star := div_pos hLpm (mul_pos hLm hsm_pos)
  have htm := equilTimeReal_pos hn hm.le hτ; have htS_star := equilTimeReal_pos hn hS_star_pos.le hτ
  constructor
  · rw [pageNormTimeBound_def]
    have hlin : p_star * equilTimeReal hn m τ + (1 - p_star) * equilTimeReal hn S_star τ ≤
        2 * equilTimeReal hn S_star τ := by
      rw [hp_star_eq]; linarith [div_mul_equilTimeReal_le hn hS_star_pos hhi hτ,
        mul_le_mul_of_nonneg_right (sub_le_self 1 (div_pos hS_star_pos hm).le) htS_star.le]
    have hcoef := smooth_le_two_mul_of_sq_le hp_star_pos hS_star_pos hLm hLpm
      (by dsimp [p_star, S_star]; exact le_of_eq (by field_simp [hLm.ne', hsm_pos.ne']))
    have hiter := pageIterTerm_le hn hm.le hS_star_pos.le hp_star_pos.le
      (by rw [hp_star_eq]; exact (div_le_one hm).2 hhi) hLm.le hτ hcoef hlin
    linear_combination 3 * htm.le + mul_le_mul_of_nonneg_left hiter (div_nonneg hdelta0 heps.le)
  · intro S hS1 p hp0 hp1; have hS_pos : 0 < S := zero_lt_one.trans_le hS1
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hinv_le1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hrt2).2 (Real.one_le_sqrt.2 (by norm_num))
    have h2 : (1 / Real.sqrt 2) * (L_minus * equilTimeReal hn S_star τ) ≤
        pageObjectiveF hn m S L_minus L_pm τ := by
      rw [pageObjectiveF_def]; by_cases hSS : S_star ≤ S
      · have hle := (mul_le_mul_of_nonneg_right hinv_le1 (mul_nonneg hLm.le htS_star.le)).trans
          (by simpa using mul_le_mul_of_nonneg_left (equilTimeReal_mono_S hn hSS hτ) hLm.le)
        linarith [mul_nonneg hLpm.le
          (Real.sqrt_nonneg (equilTimeReal hn m τ * equilTimeReal hn S τ / S))]
      · push Not at hSS
        have htm_ge : (m / (2 * S_star)) * equilTimeReal hn S_star τ ≤ equilTimeReal hn m τ := by
          have hmul := mul_le_mul_of_nonneg_left (half_mul_equilTimeReal_le_div_mul hn hm hlo hτ)
            (div_pos hm hS_star_pos).le
          have hcancel : (m / S_star) * ((S_star / m) * equilTimeReal hn m τ) =
              equilTimeReal hn m τ := by field_simp [hm.ne', hS_star_pos.ne']
          linear_combination hmul + hcancel
        have hprod := (mul_le_mul htm_ge (equilTimeReal_div_le_div hn hS_pos hSS.le hτ)
          (by positivity) htm.le).trans_eq (mul_div_assoc _ _ _).symm
        have hlhs_eq : (L_minus * equilTimeReal hn S_star τ / (Real.sqrt 2 * L_pm)) ^ 2 =
            ((m / (2 * S_star)) * equilTimeReal hn S_star τ) *
              (equilTimeReal hn S_star τ / S_star) := by
          dsimp [S_star]; field_simp [hLm.ne', hLpm.ne', hsm_pos.ne', hrt2.ne']
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hm.le]; ring
        have hrt_ge := le_sqrt_of_sq_le (div_nonneg (mul_nonneg hLm.le htS_star.le)
          (mul_nonneg hrt2.le hLpm.le)) (hlhs_eq.le.trans hprod)
        have hmul_rt := (le_of_eq (show (1 / Real.sqrt 2) * (L_minus * equilTimeReal hn S_star τ) =
          L_pm * (L_minus * equilTimeReal hn S_star τ / (Real.sqrt 2 * L_pm)) by
            field_simp [hLpm.ne', hrt2.ne'])).trans (mul_le_mul_of_nonneg_left hrt_ge hLpm.le)
        linarith [mul_nonneg hLm.le (equilTimeReal_nonneg hn hS_pos.le hτ)]
    have hres := c_mul_le_pageNormTimeBound hn hm hS_pos hS_star_pos.le hhi hp0 hp1 hinv_le1
      hdelta0 hLm.le hLpm.le heps hτ h2
    rwa [show (1 / Real.sqrt 2) / 2 = 1 / (2 * Real.sqrt 2) by ring] at hres
/-- Small-ratio regime `L_± * √m / L_- ≤ 1` (`1 ≤ m`): `S^* = 1` and `p^* = 1 / m` are optimal. -/
theorem rpage_opt_regime_low {n : ℕ} (hn : 0 < n) {m delta0 L_minus L_pm eps : ℝ}
    (hm : 1 ≤ m) (hLm : 0 < L_minus) (hLpm : 0 ≤ L_pm) (hlow : L_pm * Real.sqrt m / L_minus ≤ 1)
    (hdelta0 : 0 ≤ delta0) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    pageNormTimeBound hn m 1 (1 / m) delta0 L_minus L_pm eps τ ≤
        4 * (equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn 1 τ) ∧
      ∀ S : ℝ, 1 ≤ S → ∀ p : ℝ, 0 < p → p ≤ 1 →
        (1 / 2 : ℝ) * (equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn 1 τ) ≤
          pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm; constructor
  · rw [pageNormTimeBound_def]; have hp_pos : 0 < 1 / m := one_div_pos.2 hm_pos
    have hlin : (1 / m) * equilTimeReal hn m τ + (1 - 1 / m) * equilTimeReal hn 1 τ ≤
        2 * equilTimeReal hn 1 τ :=
      (add_le_add (div_mul_equilTimeReal_le hn zero_lt_one hm hτ)
        (mul_le_mul_of_nonneg_right (sub_le_self 1 hp_pos.le)
          (equilTimeReal_nonneg hn zero_le_one hτ))).trans_eq (by ring)
    have hcoef : L_minus + L_pm * Real.sqrt ((1 - 1 / m) / ((1 / m) * 1)) ≤ 2 * L_minus := by
      have harg : (1 - 1 / m) / ((1 / m) * 1) ≤ m :=
        (le_of_eq (by field_simp [hm_pos.ne'])).trans (sub_le_self m zero_le_one)
      linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hLpm, (div_le_one hLm).1 hlow]
    have hiter := pageIterTerm_le hn hm_pos.le zero_le_one hp_pos.le ((div_le_one hm_pos).2 hm)
      hLm.le hτ hcoef hlin
    linear_combination 3 * equilTimeReal_nonneg hn hm_pos.le hτ +
      mul_le_mul_of_nonneg_left hiter (div_nonneg hdelta0 heps.le)
  · intro S hS1 p hp0 hp1
    refine c_mul_le_pageNormTimeBound hn hm_pos (zero_lt_one.trans_le hS1) zero_le_one hm hp0 hp1
      le_rfl hdelta0 hLm.le hLpm heps hτ ?_; rw [one_mul, pageObjectiveF_def]
    linarith [mul_le_mul_of_nonneg_left (equilTimeReal_mono_S hn hS1 hτ) hLm.le,
      mul_nonneg hLpm (Real.sqrt_nonneg (equilTimeReal hn m τ * equilTimeReal hn S τ / S))]
/-- Large-ratio regime `m ≤ L_± * √m / L_-` (`0 < m`): `p^* = 1` is optimal within `1 / 2`. -/
theorem rpage_opt_regime_high {n : ℕ} (hn : 0 < n) {m delta0 L_minus L_pm eps : ℝ}
    (hm : 0 < m) (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (hhigh : m ≤ L_pm * Real.sqrt m / L_minus)
    (hdelta0 : 0 ≤ delta0) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    (∀ S : ℝ, 0 < S → pageNormTimeBound hn m S 1 delta0 L_minus L_pm eps τ =
      equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn m τ) ∧
      ∀ S : ℝ, 0 < S → ∀ p : ℝ, 0 < p → p ≤ 1 →
        (1 / 2 : ℝ) * (equilTimeReal hn m τ + (delta0 * L_minus / eps) * equilTimeReal hn m τ) ≤
          pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  have hLm_pos : 0 < L_minus := lt_of_le_of_ne' hLm fun h0 ↦ by subst h0; simp at hhigh; linarith
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hLm_sqrt_le : L_minus * Real.sqrt m ≤ L_pm := by
    nlinarith [(le_div_iff₀ hLm_pos).1 hhigh, Real.mul_self_sqrt hm.le]
  constructor
  · intro S _; rw [pageNormTimeBound_def]
    simp only [sub_self, zero_div, Real.sqrt_zero, mul_zero, add_zero, one_mul, zero_mul]; ring
  · intro S hS p hp0 hp1
    refine c_mul_le_pageNormTimeBound hn hm hS hm.le le_rfl hp0 hp1 le_rfl hdelta0 hLm hLpm
      heps hτ ?_; rw [one_mul, pageObjectiveF_def]; by_cases hSm : S ≤ m
    · have htm := equilTimeReal_pos hn hm.le hτ
      have hmul := (mul_le_mul_of_nonneg_left (equilTimeReal_div_le_div hn hS hSm hτ)
        htm.le).trans_eq (mul_div_assoc _ _ _).symm
      have hlhs : (equilTimeReal hn m τ / Real.sqrt m) ^ 2 =
          equilTimeReal hn m τ * (equilTimeReal hn m τ / m) := by
        field_simp [hm.ne', hsm_pos.ne']; rw [Real.sq_sqrt hm.le]
      have hrt := le_sqrt_of_sq_le (div_pos htm hsm_pos).le (hlhs.le.trans hmul)
      have h2 := (show L_minus * equilTimeReal hn m τ =
          (L_minus * Real.sqrt m) * (equilTimeReal hn m τ / Real.sqrt m) by
            field_simp [hsm_pos.ne']).le.trans
        (mul_le_mul hLm_sqrt_le hrt (div_pos htm hsm_pos).le hLpm)
      linarith [mul_nonneg hLm (equilTimeReal_nonneg hn hS.le hτ)]
    · push Not at hSm
      linarith [mul_le_mul_of_nonneg_left (equilTimeReal_mono_S hn hSm.le hτ) hLm,
        mul_nonneg hLpm (Real.sqrt_nonneg (equilTimeReal hn m τ * equilTimeReal hn S τ / S))]

private lemma ceil_sqrt_step_le {m : ℕ} (hm : 1 ≤ m) (b : ℝ) (hb : 0 ≤ b) :
    (1 - 1 / Real.sqrt m) * (Nat.ceil (Real.sqrt m) + b) ≤ Real.sqrt m + b := by
  set x := Real.sqrt m; have hx1 : 1 ≤ x := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have h1 := mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one hx0.le] :
    (Nat.ceil x : ℝ) + b ≤ x + 1 + b) (sub_nonneg.2 ((div_le_one hx0).2 hx1))
  nlinarith [one_div_mul_cancel hx0.ne', one_div_pos.2 hx0]
private lemma largeScale_smooth_factor_le {m : ℕ} (hm : 1 ≤ m) {L_minus L_pm : ℝ}
    (hLpm : 0 ≤ L_pm) : L_minus + L_pm * Real.sqrt ((1 - 1 / Real.sqrt m) /
      ((1 / Real.sqrt m) * Nat.ceil (Real.sqrt m))) ≤ 2 * max L_minus L_pm := by
  set x := Real.sqrt m
  have hx0 : 0 < x := zero_lt_one.trans_le (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm))
  have hpS : 1 ≤ (1 / x) * Nat.ceil x := by
    simpa [one_div, div_eq_inv_mul] using
      (le_div_iff₀ hx0).2 (by linarith [Nat.le_ceil x] : 1 * x ≤ Nat.ceil x)
  have harg := (div_le_one (zero_lt_one.trans_le hpS)).2
    (by linarith [one_div_pos.2 hx0] : 1 - 1 / x ≤ (1 / x) * Nat.ceil x)
  linarith [show L_pm * Real.sqrt ((1 - 1 / x) / ((1 / x) * Nat.ceil x)) ≤ L_pm by
    simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 harg) hLpm,
    le_max_left L_minus L_pm, le_max_right L_minus L_pm]
private lemma mul_equilTime_ofReal_le {n : ℕ} (hn : 0 < n) {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hstep : ∀ j : Fin n, c * (a + (j.1 + 1)) ≤ b + (j.1 + 1)) (τ : Fin n → ℝ≥0∞) :
    ENNReal.ofReal c * equilTime hn (ENNReal.ofReal a) τ ≤ equilTime hn (ENNReal.ofReal b) τ := by
  rw [le_equilTime_iff]; intro j
  refine (mul_le_mul_right (equilTime_le_equilTerm hn _ τ j) _).trans ?_
  rw [equilTerm_apply, equilTerm_apply, ← mul_assoc, mul_comm (ENNReal.ofReal c), mul_assoc]
  have hle_enn : ENNReal.ofReal c * (ENNReal.ofReal a + (j.1 + 1)) ≤
      ENNReal.ofReal b + (j.1 + 1) := by
    rw [show ((j.1 : ℝ≥0∞) + 1) = ENNReal.ofReal (j.1 + 1) by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg j.1) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one],
      ← ENNReal.ofReal_add ha (by positivity), ← ENNReal.ofReal_add hb (by positivity),
      ← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hstep j)
  gcongr
/-- Smoothness-agnostic iteration complexity upper bound at `S = ⌈√m⌉` and `p = 1 / √m`. -/
theorem pageIterBound_largeScale_le {m : ℕ} (hm : 1 ≤ m) (L_minus : ℝ)
    {delta0 L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLpm : 0 ≤ L_pm) (heps : 0 < eps) :
    (2 * delta0 / eps) * (L_minus + L_pm * Real.sqrt ((1 - 1 / Real.sqrt m) /
      ((1 / Real.sqrt m) * Nat.ceil (Real.sqrt m)))) ≤ 4 * delta0 * max L_minus L_pm / eps :=
  (mul_le_mul_of_nonneg_left (largeScale_smooth_factor_le hm (L_minus := L_minus) hLpm)
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdelta0) heps.le)).trans_eq (by ring)
/-- Exact constant `192` time complexity upper bound in `ℝ` for `S = ⌈√m⌉` and `p = 1 / √m`. -/
theorem pageTimeBound_largeScale_le {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (L_minus : ℝ)
    {delta0 L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    pageTimeBound hn m (Nat.ceil (Real.sqrt m)) (1 / Real.sqrt m) delta0 L_minus L_pm eps τ ≤
      12 * equilTimeReal hn m τ +
        (192 * delta0 * max L_minus L_pm / eps) * equilTimeReal hn (Real.sqrt m) τ := by
  rw [pageTimeBound_def]; set x := Real.sqrt m
  have hx1 : 1 ≤ x := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1; have hp_le1 : 1 / x ≤ 1 := (div_le_one hx0).2 hx1
  have h1 : (1 / x) * equilTimeReal hn m τ ≤ equilTimeReal hn x τ := by
    have hsq : x * x = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
    rw [show 1 / x = x / m by rw [← hsq]; field_simp [hx0.ne']]
    exact div_mul_equilTimeReal_le hn hx0 (by nlinarith) hτ
  have h2 : (1 - 1 / x) * equilTimeReal hn (Nat.ceil x) τ ≤ equilTimeReal hn x τ :=
    le_equilTimeReal_iff.2 fun j ↦ (mul_le_mul_of_nonneg_left
      (equilTimeReal_le_equilTermReal hn _ τ j) (sub_nonneg.2 hp_le1)).trans (by
        rw [equilTermReal_apply, equilTermReal_apply, mul_left_comm (1 - 1 / x)]
        exact mul_le_mul_of_nonneg_left (ceil_sqrt_step_le hm (j.1 + 1) (by positivity))
          (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le))
  have hiter := pageIterTerm_le (B := x) hn (Nat.cast_nonneg m) (Nat.cast_nonneg _)
    (one_div_pos.2 hx0).le hp_le1 (hLpm.trans (le_max_right L_minus L_pm)) hτ
    (largeScale_smooth_factor_le hm hLpm) ((add_le_add h1 h2).trans_eq (two_mul _).symm)
  linear_combination mul_le_mul_of_nonneg_left hiter
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hdelta0) heps.le)
/-- Extended nonnegative real large-scale time complexity upper bound in `ℝ≥0∞`. -/
theorem pageTimeBoundENNReal_largeScale_le {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (L_minus : ℝ)
    {delta0 L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    (τ : Fin n → ℝ≥0∞) :
    pageTimeBoundENNReal hn m (Nat.ceil (Real.sqrt m)) (1 / Real.sqrt m) delta0 L_minus L_pm eps τ ≤
      largeScaleTimeBound hn m delta0 L_minus L_pm eps τ := by
  rw [pageTimeBoundENNReal_def, largeScaleTimeBound_def, ENNReal.toReal_natCast]
  set x := Real.sqrt m; have hx1 : 1 ≤ x := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1; have hp_le1 : 1 / x ≤ 1 := (div_le_one hx0).2 hx1
  have hpart1 : ENNReal.ofReal (1 / x) * equilTime hn m τ ≤ equilTime hn (ENNReal.ofReal x) τ := by
    rw [← ENNReal.ofReal_natCast m]
    refine mul_equilTime_ofReal_le hn (by positivity) (Nat.cast_nonneg m) hx0.le (fun j ↦ ?_) τ
    have hsq : x * x = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
    have h1 : (1 / x) * m = x := by rw [← hsq]; field_simp [hx0.ne']
    linarith [mul_add (1 / x) (m : ℝ) (j.1 + 1),
      mul_le_of_le_one_left (by positivity : 0 ≤ (j.1 : ℝ) + 1) hp_le1]
  have hpart2 : ENNReal.ofReal (1 - 1 / x) * equilTime hn (Nat.ceil x) τ ≤
      equilTime hn (ENNReal.ofReal x) τ := by
    rw [← ENNReal.ofReal_natCast (Nat.ceil x)]
    exact mul_equilTime_ofReal_le hn (sub_nonneg.2 hp_le1) (Nat.cast_nonneg _) hx0.le
      (fun j ↦ ceil_sqrt_step_le hm (j.1 + 1) (by positivity)) τ
  have hcoef_le := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (largeScale_smooth_factor_le hm (L_minus := L_minus) hLpm)
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hdelta0) heps.le)).trans_eq
    (show _ = 96 * delta0 * max L_minus L_pm / eps by ring))
  have h96_nn := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) hdelta0)
    (hLpm.trans (le_max_right L_minus L_pm))) heps.le
  have h2_eq : ENNReal.ofReal (96 * delta0 * max L_minus L_pm / eps) *
      (2 * equilTime hn (ENNReal.ofReal x) τ) = ENNReal.ofReal
        (192 * delta0 * max L_minus L_pm / eps) * equilTime hn (ENNReal.ofReal x) τ := by
    rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul h96_nn]
    congr 2; ring
  exact add_le_add le_rfl
    ((mul_le_mul' hcoef_le ((add_le_add hpart1 hpart2).trans_eq (two_mul _).symm)).trans_eq h2_eq)
/-- Optimality up to smoothness constants in the large-scale regime `(n : ℝ) ≤ √m`. -/
theorem largeScale_opt_lower_bound {n m : ℕ} (hn : 0 < n) (hlarge : (n : ℝ) ≤ Real.sqrt m)
    {delta0 L_minus L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLm : 0 < L_minus) (hLpm : 0 < L_pm)
    (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) {S : ℝ} (hS : 1 ≤ S) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 / (2 * Real.sqrt 2)) * (equilTimeReal hn m τ +
      (delta0 * min L_minus L_pm / eps) * equilTimeReal hn (Real.sqrt m) τ) ≤
      pageNormTimeBound hn m S p delta0 L_minus L_pm eps τ := by
  set L0 := min L_minus L_pm; have hL0_pos : 0 < L0 := lt_min hLm hLpm
  have hsm_ge1 : 1 ≤ Real.sqrt m := (Nat.one_le_cast.2 hn).trans hlarge
  have hm_pos : 0 < (m : ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
  have hratio_eq : L0 * Real.sqrt m / L0 = Real.sqrt m := mul_div_cancel_left₀ _ hL0_pos.ne'
  have hlow := (rpage_opt_regime_mid hn hm_pos hL0_pos hL0_pos (by rwa [hratio_eq])
    (by rw [hratio_eq]; nlinarith [Real.mul_self_sqrt hm_pos.le]) hdelta0 heps hτ).2 S hS p hp0 hp1
  rw [hratio_eq] at hlow; refine hlow.trans ?_; rw [pageNormTimeBound_def, pageNormTimeBound_def]
  have hlin_nn := add_nonneg (mul_nonneg hp0.le (equilTimeReal_nonneg hn hm_pos.le hτ))
    (mul_nonneg (sub_nonneg.2 hp1) (equilTimeReal_nonneg hn (zero_le_one.trans hS) hτ))
  have hsm_mono := add_le_add (min_le_left L_minus L_pm)
    (mul_le_mul_of_nonneg_right (min_le_right L_minus L_pm) (Real.sqrt_nonneg ((1 - p) / (p * S))))
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsm_mono (div_nonneg hdelta0 heps.le)) hlin_nn]
/-- Ratio-aware large-scale parameter bound (`S = min(max(⌈L_± * √m / L_-⌉, 1), m)`). -/
theorem pageTimeBound_largeScale_ratio_le {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    {delta0 L_minus L_pm eps : ℝ} (hdelta0 : 0 ≤ delta0) (hLm : 0 < L_minus) (hLpm : 0 ≤ L_pm)
    (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    let S : ℕ := min (max (Nat.ceil (L_pm * Real.sqrt m / L_minus)) 1) m; let p : ℝ := (S : ℝ) / m
    pageTimeBound hn m S p delta0 L_minus L_pm eps τ ≤ 12 * equilTimeReal hn m τ +
      (192 * delta0 * L_minus / eps) * equilTimeReal hn S τ := by
  intro S p; rw [pageTimeBound_def]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.2 (le_min (le_max_right _ _) hm)
  have hS_le_m : (S : ℝ) ≤ m := Nat.cast_le.2 (min_le_right _ m)
  have hp_pos : 0 < p := div_pos hS_pos hm_pos
  have hlin : p * equilTimeReal hn m τ + (1 - p) * equilTimeReal hn S τ ≤
      2 * equilTimeReal hn S τ := by
    linarith [div_mul_equilTimeReal_le hn hS_pos hS_le_m hτ,
      mul_le_mul_of_nonneg_right (sub_le_self 1 hp_pos.le) (equilTimeReal_nonneg hn hS_pos.le hτ)]
  have hcoef : L_minus + L_pm * Real.sqrt ((1 - p) / (p * S)) ≤ 2 * L_minus := by
    by_cases hcap : max (Nat.ceil (L_pm * Real.sqrt m / L_minus)) 1 ≤ m
    · rcases eq_or_lt_of_le hLpm with rfl | hLpm_pos; · simp; linarith
      · have hr_le_S : L_pm * Real.sqrt m / L_minus ≤ S :=
          (Nat.le_ceil _).trans (Nat.cast_le.2 (by
            rw [show S = _ from min_eq_left hcap]; exact le_max_left _ _))
        have hdiv := div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [div_pos (mul_pos hLpm_pos (Real.sqrt_pos.2 hm_pos)) hLm])
            hr_le_S) hm_pos.le
        have hlhs : (L_pm * Real.sqrt m / L_minus) ^ 2 / m = (L_pm / L_minus) ^ 2 := by
          field_simp [hLm.ne', hm_pos.ne']; rw [Real.sq_sqrt hm_pos.le]
        rw [hlhs, show (S : ℝ) ^ 2 / m = p * S by dsimp [p]; ring] at hdiv
        exact smooth_le_two_mul_of_sq_le hp_pos hS_pos hLm hLpm_pos hdiv
    · push Not at hcap; rw [show p = 1 by
        dsimp [p]; rw [show S = m from min_eq_right hcap.le, div_self hm_pos.ne']]
      simp only [sub_self, zero_div, Real.sqrt_zero, mul_zero, add_zero]; linarith
  have hiter := pageIterTerm_le hn hm_pos.le hS_pos.le hp_pos.le ((div_le_one hm_pos).2 hS_le_m)
    hLm.le hτ hcoef hlin
  linear_combination mul_le_mul_of_nonneg_left hiter
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hdelta0) heps.le)

/-- Normalized expected time complexity bound `T_SGD(S, τ)` of Freya SGD. -/
noncomputable def sgdTimeBound {n : ℕ} (hn : 0 < n)
    (S delta0 L_minus L_max delta_star eps : ℝ) (τ : Fin n → ℝ) : ℝ :=
  (delta0 * L_minus / eps) * (1 - 1 / S + (L_max / (eps * S)) * (delta0 + delta_star)) *
    equilTimeReal hn S τ
/-- Defining formula for `sgdTimeBound`. -/
theorem sgdTimeBound_def {n : ℕ} (hn : 0 < n) (S delta0 L_minus L_max delta_star eps : ℝ)
    (τ : Fin n → ℝ) : sgdTimeBound hn S delta0 L_minus L_max delta_star eps τ =
      (delta0 * L_minus / eps) * (1 - 1 / S + (L_max / (eps * S)) * (delta0 + delta_star)) *
        equilTimeReal hn S τ := by rfl
/-- Upper bound for `sgdTimeBound` at `S^* = (L_max / ε) * (δ^0 + Δ^*)` when `1 / 2 < S^*`. -/
theorem sgdTimeBound_opt_le {n : ℕ} (hn : 0 < n) {delta0 L_minus L_max delta_star eps : ℝ}
    (hS_star : (1 / 2 : ℝ) < (L_max / eps) * (delta0 + delta_star)) (hdelta0 : 0 ≤ delta0)
    (hLm : 0 ≤ L_minus) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    let S_star := (L_max / eps) * (delta0 + delta_star)
    sgdTimeBound hn S_star delta0 L_minus L_max delta_star eps τ ≤
      (2 * delta0 * L_minus / eps) * equilTimeReal hn S_star τ := by
  intro S_star; rw [sgdTimeBound_def]
  have hS_pos : 0 < S_star := (by norm_num : (0 : ℝ) < 1 / 2).trans hS_star
  rw [show (L_max / (eps * S_star)) * (delta0 + delta_star) = 1 by
    rw [div_mul_eq_div_div, div_mul_eq_mul_div,
      show L_max / eps * (delta0 + delta_star) = S_star from rfl, div_self hS_pos.ne']]
  linear_combination mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [one_div_pos.2 hS_pos] : 1 - 1 / S_star + 1 ≤ 2)
      (div_nonneg (mul_nonneg hdelta0 hLm) heps.le))
    (equilTimeReal_nonneg hn hS_pos.le hτ)
/-- Universal lower bound for Freya SGD over all integer minibatch sizes `S ≥ 1`. -/
theorem half_mul_sgdTimeBound_opt_le {n S : ℕ} (hn : 0 < n) (hS : 1 ≤ S)
    {delta0 L_minus L_max delta_star eps : ℝ}
    (hS_star : (1 / 2 : ℝ) < (L_max / eps) * (delta0 + delta_star)) (hdelta0 : 0 ≤ delta0)
    (hLm : 0 ≤ L_minus) (heps : 0 < eps) {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    let S_star := (L_max / eps) * (delta0 + delta_star)
    (1 / 2 : ℝ) * ((delta0 * L_minus / eps) * equilTimeReal hn S_star τ) ≤
      sgdTimeBound hn S delta0 L_minus L_max delta_star eps τ := by
  intro S_star; rw [sgdTimeBound_def]
  have hS_star_pos : 0 < S_star := (by norm_num : (0 : ℝ) < 1 / 2).trans hS_star
  have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.2 hS
  rw [show (L_max / (eps * S)) * (delta0 + delta_star) = S_star / S by
    rw [div_mul_eq_div_div, div_mul_eq_mul_div]]
  suffices hinner : (1 / 2 : ℝ) * equilTimeReal hn S_star τ ≤
      (1 - 1 / (S : ℝ) + S_star / S) * equilTimeReal hn S τ by
    linear_combination mul_le_mul_of_nonneg_left hinner
      (div_nonneg (mul_nonneg hdelta0 hLm) heps.le)
  rcases eq_or_lt_of_le hS with rfl | hS_gt1
  · simp only [Nat.cast_one, div_one, sub_self, zero_add]
    obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn 1 τ; rw [← hj]
    refine (mul_le_mul_of_nonneg_left (equilTimeReal_le_equilTermReal hn S_star τ j)
      (by norm_num)).trans ?_
    rw [equilTermReal_apply, equilTermReal_apply, mul_left_comm (1 / 2 : ℝ), mul_left_comm S_star]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)])
      (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)
  · have hS_ge2 : (2 : ℝ) ≤ S := by exact_mod_cast hS_gt1
    by_cases hcase : S_star ≤ S
    · have hcoef_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (S : ℝ) + S_star / S := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hS_ge2,
          div_nonneg hS_star_pos.le hS_pos.le]
      exact (mul_le_mul_of_nonneg_left (equilTimeReal_mono_S hn hcase hτ) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hcoef_ge (equilTimeReal_nonneg hn hS_pos.le hτ))
    · push Not at hcase
      have hmul := mul_le_mul_of_nonneg_left (equilTimeReal_div_le_div hn hS_pos hcase.le hτ)
        hS_star_pos.le
      linear_combination (1 / 2) * equilTimeReal_nonneg hn hS_star_pos.le hτ + hmul -
        mul_div_cancel₀ (equilTimeReal hn S_star τ) hS_star_pos.ne' +
        mul_nonneg (sub_nonneg.2 ((div_le_one hS_pos).2 (Nat.one_le_cast.2 hS)))
          (equilTimeReal_nonneg hn hS_pos.le hτ)

end Papers.arxiv_2405_15545
