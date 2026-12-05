module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xiaomeng Chen, Aimin Li, Shaohua Wu,
"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
arXiv:2405.02924 (v1), https://arxiv.org/abs/2405.02924.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_02924/README.md.
-/

public import Papers.arxiv_2405_02924.BellmanEquations

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1 Transition-Exponent and Appendix C Proof Errata

This module formalizes complete counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) to two Case-1 source discrepancies in Xiaomeng Chen, Aimin Li, and
Shaohua Wu, *"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring
System"* (`arXiv:2405.02924v1`):

1. **Theorem 1 and Appendix B transition-exponent erratum** (`document.tex:324-325, 335-336,
   536-540, 555-556, 591-595, 607-608, 625-626, 672-673`): replacing the sampling-time belief
   $\tau^{Z_{i+1}}(\omega)$ at $G_{i+1} = R_i + Z_{i+1}$ by the reception-time belief
   $\tau^{Z_{i+1} + Y_{i+1}}(\omega)$ at $R_{i+1} = R_i + Z_{i+1} + Y_{i+1}$ in the SMDP Bellman
   equation yields `SatisfiesPaperSMDPBellman`, which has no solution at the true optimal average
   UoI `pOpt_fig3_unit` on the Fig. 3 source ($p = 7/10$, $q = 19/20$) with unit delay
   $\nu = \delta_1$, and forces any solution value `pPaper` to satisfy `pPaper < pOpt_fig3_unit`.
2. **Appendix C proof slips** (`document.tex:740-741, 785-800`):
   - starting the $y$-slot evolution from $\omega \in \{p, 1 - q\}$ produces $p^{(y+1)}$ and
     $1 - q^{(y+1)}$ rather than $p^{(y)}$ and $1 - q^{(y)}$;
   - exchanging $\inf_{\mu \in \mathbb{N}}$ with stationary post-delay expectation in `\label{c-20}`
     fails strictly at $p = 7/10$, $q = 19/20$, $\nu = \delta_1$, $\beta = 17/20$;
   - for every $\beta \le 0$, the infimum over $\mu \in \mathbb{N}$ in `\label{c-20}` is identically
     $0$, so its limit as $\beta \to -\infty$ (`Filter.atBot`) is $0$ rather than $+\infty$.

## Main declarations

* `Papers.arxiv_2405_02924.binaryMarkovChainLaw_samplingTime_vs_receptionTime`: path-space
  probability comparison at sampling time $G_{i+1}$ vs. reception time $R_{i+1}$.
* `Papers.arxiv_2405_02924.beliefEvol_add_ne_beliefEvol` and
  `Papers.arxiv_2405_02924.paperExpectedRelFutureVal_ne_expectedRelFutureVal`: strict separation
  between the two relative future value functionals.
* `Papers.arxiv_2405_02924.pOpt_fig3_unit`,
  `Papers.arxiv_2405_02924.theorem1_paperBellman_lt_opt`, and
  `Papers.arxiv_2405_02924.theorem1_paperBellman_not_exists_at_opt`: refutation of the
  literal-paper SMDP Bellman equation at optimal average UoI on the Fig. 3 parameters.
* `Papers.arxiv_2405_02924.appendixC_initial_belief_shift_erratum`,
  `Papers.arxiv_2405_02924.appendixC_inf_expect_swap_erratum`, and
  `Papers.arxiv_2405_02924.appendixC_neg_infty_limit_erratum`: refutations of the three
  Appendix C proof claims.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-! ### 1. Rational Bounds on Natural Logarithms and Binary Entropy -/

private lemma log_le_of_le_pow {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (m : ℕ) (h : u ≤ r ^ m) :
    Real.log u ≤ (m : ℝ) * (r - 1) := by
  calc Real.log u ≤ Real.log (r ^ m) := Real.log_le_log hu h
    _ = (m : ℝ) * Real.log r := Real.log_pow r m
    _ ≤ (m : ℝ) * (r - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) (Nat.cast_nonneg m)

private lemma log_ge_of_pow_le {u r : ℝ} (hr : 0 < r) (m : ℕ) (h : r ^ m ≤ u) :
    (m : ℝ) * (1 - r⁻¹) ≤ Real.log u := by
  calc (m : ℝ) * (1 - r⁻¹)
      ≤ (m : ℝ) * Real.log r :=
        mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) (Nat.cast_nonneg m)
    _ = Real.log (r ^ m) := (Real.log_pow r m).symm
    _ ≤ Real.log u := Real.log_le_log (pow_pos hr m) h

private lemma binEntropy_eq_mul_log_inv (x : ℝ) :
    Real.binEntropy x = x * Real.log x⁻¹ + (1 - x) * Real.log (1 - x)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    Real.log_inv, Real.log_inv]
  ring

private lemma log_two_bounds :
    (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma binaryEntropy_seven_tenths_bounds :
    880 / 1000 ≤ binaryEntropy (7 / 10) ∧ binaryEntropy (7 / 10) ≤ 890 / 1000 := by
  rw [binaryEntropy_def, binEntropy_eq_mul_log_inv]
  have h1 : (7 / 10 : ℝ)⁻¹ = 10 / 7 := by norm_num
  have h2 : (1 - (7 / 10 : ℝ))⁻¹ = 2 * (5 / 3) := by norm_num
  rw [h1, h2, Real.log_mul (by norm_num) (by norm_num)]
  have h10_7_lo : 3560 / 10000 ≤ Real.log (10 / 7) := by
    linarith [show (3560 / 10000 : ℝ) ≤ 256 * (1 - (719 / 718 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 10 / 7) (r := 719 / 718) (by norm_num) 256 (by norm_num)]
  have h10_7_hi : Real.log (10 / 7) ≤ 3596 / 10000 := by
    linarith [show (32 : ℝ) * (90 / 89 - 1) ≤ 3596 / 10000 by norm_num,
      log_le_of_le_pow (u := 10 / 7) (r := 90 / 89) (by norm_num) (by norm_num) 32 (by norm_num)]
  have h5_3_lo : 5099 / 10000 ≤ Real.log (5 / 3) := by
    linarith [show (5099 / 10000 : ℝ) ≤ 256 * (1 - (502 / 501 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 5 / 3) (r := 502 / 501) (by norm_num) 256 (by norm_num)]
  have h5_3_hi : Real.log (5 / 3) ≤ 5162 / 10000 := by
    linarith [show (32 : ℝ) * (63 / 62 - 1) ≤ 5162 / 10000 by norm_num,
      log_le_of_le_pow (u := 5 / 3) (r := 63 / 62) (by norm_num) (by norm_num) 32 (by norm_num)]
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by rw [le_div_iff₀ hlog2_pos]; nlinarith, by rw [div_le_iff₀ hlog2_pos]; nlinarith⟩

private lemma binaryEntropy_one_twentieth_bounds :
    280 / 1000 ≤ binaryEntropy (1 / 20) ∧ binaryEntropy (1 / 20) ≤ 300 / 1000 := by
  rw [binaryEntropy_def, binEntropy_eq_mul_log_inv]
  have h1 : (1 / 20 : ℝ)⁻¹ = 2 ^ 4 * (5 / 4) := by norm_num
  have h2 : (1 - (1 / 20 : ℝ))⁻¹ = 20 / 19 := by norm_num
  rw [h1, h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h5_4_lo : 2222 / 10000 ≤ Real.log (5 / 4) := by
    linarith [show (2222 / 10000 : ℝ) ≤ 32 * (1 - (144 / 143 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 5 / 4) (r := 144 / 143) (by norm_num) 32 (by norm_num)]
  have h5_4_hi : Real.log (5 / 4) ≤ 2254 / 10000 := by
    linarith [show (32 : ℝ) * (143 / 142 - 1) ≤ 2254 / 10000 by norm_num,
      log_le_of_le_pow (u := 5 / 4) (r := 143 / 142) (by norm_num) (by norm_num) 32 (by norm_num)]
  have h20_19_lo : 512 / 10000 ≤ Real.log (20 / 19) := by
    linarith [show (512 / 10000 : ℝ) ≤ 32 * (1 - (625 / 624 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 20 / 19) (r := 625 / 624) (by norm_num) 32 (by norm_num)]
  have h20_19_hi : Real.log (20 / 19) ≤ 514 / 10000 := by
    linarith [show (32 : ℝ) * (624 / 623 - 1) ≤ 514 / 10000 by norm_num,
      log_le_of_le_pow (u := 20 / 19) (r := 624 / 623) (by norm_num) (by norm_num) 32 (by norm_num)]
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by rw [le_div_iff₀ hlog2_pos]; nlinarith, by rw [div_le_iff₀ hlog2_pos]; nlinarith⟩

private lemma binaryEntropy_forty_nine_two_hundredths_le :
    binaryEntropy (49 / 200) ≤ 820 / 1000 := by
  rw [binaryEntropy_def, binEntropy_eq_mul_log_inv]
  have h1 : (49 / 200 : ℝ)⁻¹ = 2 ^ 2 * (50 / 49) := by norm_num
  have h2 : (1 - (49 / 200 : ℝ))⁻¹ = 200 / 151 := by norm_num
  rw [h1, h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h50_49 : Real.log (50 / 49) ≤ 21 / 1000 := by
    linarith [show (32 : ℝ) * (1584 / 1583 - 1) ≤ 21 / 1000 by norm_num,
      log_le_of_le_pow (u := 50 / 49) (r := 1584 / 1583) (by norm_num) (by norm_num) 32
        (by norm_num)]
  have h200_151 : Real.log (200 / 151) ≤ 284 / 1000 := by
    linarith [show (32 : ℝ) * (114 / 113 - 1) ≤ 284 / 1000 by norm_num,
      log_le_of_le_pow (u := 200 / 151) (r := 114 / 113) (by norm_num) (by norm_num) 32
        (by norm_num)]
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith

private lemma binaryEntropy_ge_of_mem_Icc_symm {a x : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (hx : x ∈ Set.Icc a (1 - a)) : binaryEntropy a ≤ binaryEntropy x := by
  have ha_lt_sub : 0 < 1 - 2 * a := by linarith
  set w₁ : ℝ := (1 - a - x) / (1 - 2 * a)
  set w₂ : ℝ := (x - a) / (1 - 2 * a)
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith [hx.2]) ha_lt_sub.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith [hx.1]) ha_lt_sub.le
  have hwsum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]; rw [← add_div, div_eq_one_iff_eq ha_lt_sub.ne']; ring
  have hxcomb : w₁ * a + w₂ * (1 - a) = x := by
    dsimp [w₁, w₂]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff ha_lt_sub.ne']; ring
  have hconc := strictConcaveOn_binaryEntropy.concaveOn.2
    (x := a) (y := 1 - a) ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ hw₁ hw₂ hwsum
  simp only [smul_eq_mul, binaryEntropy_one_sub, hxcomb, ← add_mul, hwsum, one_mul] at hconc
  exact hconc

private lemma binaryEntropy_ge_eighty_eight_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (3 / 10) (7 / 10)) : 88 / 100 ≤ binaryEntropy x := by
  have hsym := binaryEntropy_ge_of_mem_Icc_symm (a := 3 / 10) (by norm_num) (by norm_num)
    ⟨hx.1, by linarith [hx.2]⟩
  have h3_10 : binaryEntropy (3 / 10) = binaryEntropy (7 / 10) := by
    rw [show (3 / 10 : ℝ) = 1 - 7 / 10 by norm_num, binaryEntropy_one_sub]
  linarith [binaryEntropy_seven_tenths_bounds.1]

private lemma binaryEntropy_ge_eighty_three_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (266 / 1000) (734 / 1000)) : 83 / 100 ≤ binaryEntropy x := by
  have hsym := binaryEntropy_ge_of_mem_Icc_symm (a := 266 / 1000) (by norm_num) (by norm_num)
    ⟨hx.1, by linarith [hx.2]⟩
  suffices 83 / 100 ≤ binaryEntropy (266 / 1000) by linarith
  rw [binaryEntropy_def, binEntropy_eq_mul_log_inv]
  have h1 : (266 / 1000 : ℝ)⁻¹ = 2 * (250 / 133) := by norm_num
  have h2 : (1 - (266 / 1000 : ℝ))⁻¹ = 500 / 367 := by norm_num
  rw [h1, h2, Real.log_mul (by norm_num) (by norm_num)]
  have h250_133 : 6270 / 10000 ≤ Real.log (250 / 133) := by
    linarith [show (6270 / 10000 : ℝ) ≤ 64 * (1 - (102 / 101 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 250 / 133) (r := 102 / 101) (by norm_num) 64 (by norm_num)]
  have h500_367 : 3076 / 10000 ≤ Real.log (500 / 367) := by
    linarith [show (3076 / 10000 : ℝ) ≤ 32 * (1 - (104 / 103 : ℝ)⁻¹) by norm_num,
      log_ge_of_pow_le (u := 500 / 367) (r := 104 / 103) (by norm_num) 32 (by norm_num)]
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  nlinarith

/-! ### 2. Source Erratum 1: Theorem 1 & Appendix B Transition Exponent -/

/-- Starting from initial belief distribution $(1 - \omega)\delta_0 + \omega\delta_1$ at reception
time $R_i$, the path-space probability under `binaryMarkovChainLaw` that the sampled source state
$S(G_{i+1})$ at $G_{i+1} = R_i + Z_i$ equals $1$ is `ENNReal.ofReal (beliefEvol p q (Z i) ω)`,
whereas `ENNReal.ofReal (beliefEvol p q (Z i + Y (i + 1)) ω)` is the probability at the next
reception time $R_{i+1} = R_i + Z_i + Y_{i+1}$. -/
theorem binaryMarkovChainLaw_samplingTime_vs_receptionTime
    {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1)
    (Y Z : ℕ → ℕ) (i : ℕ) :
    binaryMarkovChainLaw p q h
      (ENNReal.ofReal (1 - ω) • Measure.dirac (0 : Fin 2) +
        ENNReal.ofReal ω • Measure.dirac 1)
      {x | x (samplingTime Y Z (i + 1) - receptionTime Y Z i) = 1} =
      ENNReal.ofReal (beliefEvol p q (Z i) ω) ∧
    binaryMarkovChainLaw p q h
      (ENNReal.ofReal (1 - ω) • Measure.dirac (0 : Fin 2) +
        ENNReal.ofReal ω • Measure.dirac 1)
      {x | x (receptionTime Y Z (i + 1) - receptionTime Y Z i) = 1} =
      ENNReal.ofReal (beliefEvol p q (Z i + Y (i + 1)) ω) := by
  rw [samplingTime_succ_sub_receptionTime, receptionTime_succ_sub_receptionTime]
  exact ⟨binaryMarkovChainLaw_cond_eval_one h hω (Z i),
    binaryMarkovChainLaw_cond_eval_one h hω (Z i + Y (i + 1))⟩

/-- Whenever $\omega \ne \omega^* = p / (p + q)$ and $y \ge 1$, the post-reception belief
$\tau^{Z + y}(\omega)$ differs strictly from the sampling-time belief $\tau^Z(\omega)$. -/
theorem beliefEvol_add_ne_beliefEvol {p q : ℝ} (h : IsValidMarkovSource p q)
    {ω : ℝ} (hω : ω ≠ equilibriumBelief p q) (Z : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    beliefEvol p q (Z + y) ω ≠ beliefEvol p q Z ω := by
  intro heq
  have hsub : beliefEvol p q (Z + y) ω - equilibriumBelief p q =
      beliefEvol p q Z ω - equilibriumBelief p q := by rw [heq]
  rw [beliefEvol_sub_equilibriumBelief h.add_ne_zero,
    beliefEvol_sub_equilibriumBelief h.add_ne_zero, pow_add] at hsub
  have hfac : (ω - equilibriumBelief p q) * (1 - p - q) ^ Z * ((1 - p - q) ^ y - 1) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with h1 | hy1
  · rcases mul_eq_zero.mp h1 with hω0 | hZ0
    · exact hω (sub_eq_zero.mp hω0)
    · exact pow_ne_zero Z h.one_sub_add_ne_zero hZ0
  · have hpow_lt : |(1 - p - q) ^ y| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) h.abs_one_sub_add_lt_one (by omega)
    have hpow_eq : (1 - p - q) ^ y = 1 := sub_eq_zero.mp hy1
    rw [hpow_eq, abs_one] at hpow_lt
    exact lt_irrefl 1 hpow_lt

private lemma diracDelayPMF_one_tsum (f : ℕ → ℝ) :
    (∑' y : ℕ, (diracDelayPMF 1 y).toReal * f y) = f 1 := by
  rw [diracDelayPMF_def]
  have hfun : (fun y : ℕ ↦ (PMF.pure 1 y).toReal * f y) =
      fun y : ℕ ↦ if y = 1 then f 1 else 0 := by
    ext y
    by_cases hy : y = 1
    · subst hy; simp
    · simp [hy]
  rw [hfun, tsum_ite_eq]

/-- On unit delay $\nu = \delta_1$, `paperExpectedRelFutureVal` differs strictly from
`expectedRelFutureVal` whenever $\omega \ne \omega^*$ and $V(1 - q) \ne V(p)$. -/
theorem paperExpectedRelFutureVal_ne_expectedRelFutureVal
    {p q : ℝ} (h : IsValidMarkovSource p q) {V : ℝ → ℝ} (hV : V (1 - q) ≠ V p)
    {ω : ℝ} (hω : ω ≠ equilibriumBelief p q) (Z : ℕ) :
    paperExpectedRelFutureVal p q (diracDelayPMF 1) V ω Z ≠
      expectedRelFutureVal p q (diracDelayPMF 1) V ω Z := by
  rw [paperExpectedRelFutureVal_def, expectedRelFutureVal_def,
    diracDelayPMF_one_tsum, diracDelayPMF_one_tsum,
    pStep_one h.add_ne_zero, qStep_one h.add_ne_zero]
  intro heq
  have hdiff : (beliefEvol p q (Z + 1) ω - beliefEvol p q Z ω) * (V (1 - q) - V p) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff with hb | hv
  · exact beliefEvol_add_ne_beliefEvol h hω Z le_rfl (sub_eq_zero.mp hb)
  · exact hV (sub_eq_zero.mp hv)

/-- The exact optimal average UoI on the Fig. 3 Markov source ($p = 7/10$, $q = 19/20$) under
deterministic unit delay $\nu = \delta_1$ (attained by the zero-wait policy $Z \equiv 0$). -/
noncomputable def pOpt_fig3_unit : ℝ :=
  ((19 / 20 : ℝ) * binaryEntropy (7 / 10) + (7 / 10 : ℝ) * binaryEntropy (1 - 19 / 20)) /
    ((7 / 10 : ℝ) + 19 / 20)

/-- Definitional unfolding of `pOpt_fig3_unit`. -/
theorem pOpt_fig3_unit_def :
    pOpt_fig3_unit =
      ((19 / 20 : ℝ) * binaryEntropy (7 / 10) + (7 / 10 : ℝ) * binaryEntropy (1 - 19 / 20)) /
        ((7 / 10 : ℝ) + 19 / 20) := by
  rfl

private lemma paperBellmanActionObj_fig3_unit (Vstar : ℝ → ℝ) (ω pPaper : ℝ) (Z : ℕ) :
    paperBellmanActionObj (7 / 10) (19 / 20) (diracDelayPMF 1) Vstar ω pPaper Z =
      (∑ k ∈ Finset.range (Z + 1), (binaryEntropy (beliefEvol (7 / 10) (19 / 20) k ω) - pPaper)) +
        (beliefEvol (7 / 10) (19 / 20) (Z + 1) ω * Vstar (1 / 20) +
          (1 - beliefEvol (7 / 10) (19 / 20) (Z + 1) ω) * Vstar (7 / 10)) := by
  rw [paperBellmanActionObj_def, stageCost_def, paperExpectedRelFutureVal_def,
    diracDelayPMF_one_tsum, diracDelayPMF_one_tsum, pStep_one (by norm_num)]
  have hq1 : 1 - qStep (7 / 10) (19 / 20) 1 = 1 / 20 := by
    rw [qStep_one (by norm_num)]; norm_num
  rw [hq1]

private lemma beliefEvol_fig3_values :
    beliefEvol (7 / 10) (19 / 20) 0 (7 / 10) = 7 / 10 ∧
    beliefEvol (7 / 10) (19 / 20) 1 (7 / 10) = 49 / 200 ∧
    beliefEvol (7 / 10) (19 / 20) 2 (7 / 10) = 4326 / 8000 ∧
    beliefEvol (7 / 10) (19 / 20) 0 (1 / 20) = 1 / 20 ∧
    beliefEvol (7 / 10) (19 / 20) 1 (1 / 20) = 267 / 400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [beliefEvol_def]; norm_num

/-- Every solution `(pPaper, Vstar)` to the literal-paper SMDP Bellman equation
`SatisfiesPaperSMDPBellman` on the Fig. 3 Markov source ($p = 7/10$, $q = 19/20$) under unit delay
$\nu = \delta_1$ satisfies `pPaper ≤ 61 / 100 < 62 / 100 ≤ pOpt_fig3_unit`, hence strictly
underestimates the true optimal average UoI `pOpt_fig3_unit`. -/
theorem theorem1_paperBellman_lt_opt :
    ∀ (pPaper : ℝ) (Vstar : ℝ → ℝ),
      SatisfiesPaperSMDPBellman (7 / 10) (19 / 20) (diracDelayPMF 1) pPaper Vstar →
        pPaper < pOpt_fig3_unit := by
  intro pPaper Vstar hBell
  rw [satisfiesPaperSMDPBellman_iff] at hBell
  have hp_mem : (7 / 10 : ℝ) ∈ reachableBeliefs (7 / 10) (19 / 20) :=
    p_mem_reachableBeliefs (by norm_num)
  have h1q_mem : (1 / 20 : ℝ) ∈ reachableBeliefs (7 / 10) (19 / 20) := by
    have : (1 / 20 : ℝ) = 1 - 19 / 20 := by norm_num
    rw [this]
    exact one_sub_q_mem_reachableBeliefs (by norm_num)
  obtain ⟨hb0_p, hb1_p, hb2_p, hb0_q, hb1_q⟩ := beliefEvol_fig3_values
  have hle_p0 := (hBell (7 / 10) hp_mem).1 ⟨0, rfl⟩
  have hle_p1 := (hBell (7 / 10) hp_mem).1 ⟨1, rfl⟩
  have hle_q0 := (hBell (1 / 20) h1q_mem).1 ⟨0, rfl⟩
  rw [paperBellmanActionObj_fig3_unit, Finset.sum_range_one, hb0_p, hb1_p] at hle_p0
  rw [paperBellmanActionObj_fig3_unit, Finset.sum_range_succ, Finset.sum_range_one,
    hb0_p, hb1_p, hb2_p] at hle_p1
  rw [paperBellmanActionObj_fig3_unit, Finset.sum_range_one, hb0_q, hb1_q] at hle_q0
  set Δ : ℝ := Vstar (1 / 20) - Vstar (7 / 10)
  have ineq2 : 2 * pPaper - binaryEntropy (7 / 10) - binaryEntropy (49 / 200) ≤
      (4326 / 8000) * Δ := by dsimp [Δ]; linarith
  have ineq3 : (133 / 400) * Δ ≤ binaryEntropy (1 / 20) - pPaper := by dsimp [Δ]; linarith
  have h7_10_hi := binaryEntropy_seven_tenths_bounds.2
  have h7_10_lo := binaryEntropy_seven_tenths_bounds.1
  have h1_20_hi := binaryEntropy_one_twentieth_bounds.2
  have h1_20_lo := binaryEntropy_one_twentieth_bounds.1
  have h49_hi := binaryEntropy_forty_nine_two_hundredths_le
  have hpPaper_le : pPaper ≤ 61 / 100 := by linarith
  have hpOpt_ge : 62 / 100 ≤ pOpt_fig3_unit := by
    rw [pOpt_fig3_unit_def, show (1 - 19 / 20 : ℝ) = 1 / 20 by norm_num, le_div_iff₀ (by norm_num)]
    linarith
  linarith

/-- The literal-paper SMDP Bellman equation `SatisfiesPaperSMDPBellman` admits no solution `Vstar`
at the true optimal average UoI `pOpt_fig3_unit` on the Fig. 3 Markov source ($p = 7/10$,
$q = 19/20$) under unit delay $\nu = \delta_1$. -/
theorem theorem1_paperBellman_not_exists_at_opt :
    ¬ ∃ Vstar : ℝ → ℝ,
      SatisfiesPaperSMDPBellman (7 / 10) (19 / 20) (diracDelayPMF 1) pOpt_fig3_unit Vstar := by
  rintro ⟨Vstar, hV⟩
  exact (theorem1_paperBellman_lt_opt pOpt_fig3_unit Vstar hV).false

/-! ### 3. Source Erratum 2: Appendix C Proof Slips -/

/-- Starting the $y$-slot belief evolution from $\omega = 1 - q$ and $\omega = p$ shifts the
step index to $y + 1$ ($1 - q^{(y+1)}$ and $p^{(y+1)}$), whereas $1 - q^{(y)}$ and $p^{(y)}$
arise from $\omega = 1$ and $\omega = 0$; on $p = 7/10, q = 19/20, y = 1$, $\tau^1(p) = 49/200$
does not belong to $\{p^{(1)}, 1 - q^{(1)}\}$. -/
theorem appendixC_initial_belief_shift_erratum {p q : ℝ} (hpq : p + q ≠ 0) (y : ℕ) :
    beliefEvol p q y (1 - q) = 1 - qStep p q (y + 1) ∧
    beliefEvol p q y p = pStep p q (y + 1) ∧
    beliefEvol p q y 1 = 1 - qStep p q y ∧
    beliefEvol p q y 0 = pStep p q y ∧
    beliefEvol (7 / 10) (19 / 20) 1 (7 / 10) ∉
      ({pStep (7 / 10) (19 / 20) 1, 1 - qStep (7 / 10) (19 / 20) 1} : Set ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => arg 4; rw [← qStep_one hpq]
    rw [beliefEvol_one_sub_qStep hpq y 1, Nat.add_comm 1 y]
  · conv_lhs => arg 4; rw [← pStep_one hpq]
    rw [beliefEvol_pStep hpq y 1, Nat.add_comm 1 y]
  · have h1 : (1 : ℝ) = 1 - qStep p q 0 := by simp
    conv_lhs => arg 4; rw [h1]
    rw [beliefEvol_one_sub_qStep hpq y 0, Nat.zero_add]
  · conv_lhs => arg 4; rw [← pStep_zero p q]
    rw [beliefEvol_pStep hpq y 0, Nat.zero_add]
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff, beliefEvol_def, pStep_one (by norm_num),
      qStep_one (by norm_num)]
    norm_num

private lemma stationaryPostDelayExpect_fig3_unit (F : ℝ → ℝ) :
    stationaryPostDelayExpect (7 / 10) (19 / 20) (diracDelayPMF 1) F =
      (14 / 33) * F (1 / 20) + (19 / 33) * F (7 / 10) := by
  rw [stationaryPostDelayExpect_def, diracDelayPMF_one_tsum]
  have heq : equilibriumBelief (7 / 10) (19 / 20) = 14 / 33 := by
    rw [equilibriumBelief_def]; norm_num
  have hp1 : pStep (7 / 10) (19 / 20) 1 = 7 / 10 := pStep_one (by norm_num)
  have hq1 : 1 - qStep (7 / 10) (19 / 20) 1 = 1 / 20 := by
    rw [qStep_one (by norm_num)]; norm_num
  rw [heq, hp1, hq1]
  ring

private lemma stageCost_fig3_unit_zero (ω β : ℝ) :
    stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω 0 β = binaryEntropy ω - β := by
  rw [stageCost_def, diracDelayPMF_one_tsum, Finset.sum_range_one, beliefEvol_zero (by norm_num)]

private lemma stageCost_fig3_unit_succ (ω β : ℝ) (μ : ℕ) :
    stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω (μ + 1) β =
      stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω μ β +
        (binaryEntropy (beliefEvol (7 / 10) (19 / 20) (μ + 1) ω) - β) := by
  rw [stageCost_def, diracDelayPMF_one_tsum, stageCost_def, diracDelayPMF_one_tsum,
    Finset.sum_range_succ]

private lemma beliefEvol_fig3_sub_bound {ω : ℝ} {m k : ℕ} (hk : m ≤ k) :
    |beliefEvol (7 / 10) (19 / 20) k ω - 14 / 33| ≤ |ω - 14 / 33| * (13 / 20) ^ m := by
  have hsub := beliefEvol_sub_equilibriumBelief (p := 7 / 10) (q :=
    19 / 20) (by norm_num) k ω
  rw [show equilibriumBelief (7 / 10) (19 / 20) = 14 / 33 by rw [equilibriumBelief_def]; norm_num,
    show (1 - (7 / 10 : ℝ) - 19 / 20) = -13 / 20 by norm_num] at hsub
  calc |beliefEvol (7 / 10) (19 / 20) k ω - 14 / 33|
      = |ω - 14 / 33| * (13 / 20 : ℝ) ^ k := by
          rw [hsub, abs_mul, abs_pow, abs_div, abs_neg]; norm_num
    _ ≤ |ω - 14 / 33| * (13 / 20 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (abs_nonneg _)

private lemma beliefEvol_fig3_one_twentieth_bounds :
    beliefEvol (7 / 10) (19 / 20) 2 (1 / 20) ∈ Set.Icc (266 / 1000) (734 / 1000) ∧
    ∀ k : ℕ, 3 ≤ k →
      beliefEvol (7 / 10) (19 / 20) k (1 / 20) ∈ Set.Icc (3 / 10) (7 / 10) := by
  refine ⟨by rw [beliefEvol_def]; constructor <;> norm_num, fun k hk ↦ ?_⟩
  have hb := beliefEvol_fig3_sub_bound (ω := 1 / 20) hk
  norm_num at hb; rw [abs_le] at hb
  constructor <;> linarith

private lemma beliefEvol_fig3_seven_tenths_ge2 {k : ℕ} (hk : 2 ≤ k) :
    beliefEvol (7 / 10) (19 / 20) k (7 / 10) ∈ Set.Icc (3 / 10) (7 / 10) := by
  have hb := beliefEvol_fig3_sub_bound (ω := 7 / 10) hk
  norm_num at hb; rw [abs_le] at hb
  constructor <;> linarith

private lemma stageCost_fig3_one_twentieth_lower (μ : ℕ) :
    stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) 0 (17 / 20) +
      (if μ = 0 then 0 else 1 / 100) ≤
      stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) μ (17 / 20) := by
  obtain ⟨_, _, _, _, hb1_q⟩ := beliefEvol_fig3_values
  obtain ⟨hb2_q, hbk_q⟩ := beliefEvol_fig3_one_twentieth_bounds
  have hH267 : 88 / 100 ≤ binaryEntropy (267 / 400) :=
    binaryEntropy_ge_eighty_eight_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have hHb2 : 83 / 100 ≤ binaryEntropy (beliefEvol (7 / 10) (19 / 20) 2 (1 / 20)) :=
    binaryEntropy_ge_eighty_three_of_mem_Icc hb2_q
  match μ with
  | 0 => simp
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [stageCost_fig3_unit_succ, hb1_q]; linarith
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [stageCost_fig3_unit_succ (μ := 1), stageCost_fig3_unit_succ (μ := 0), hb1_q]; linarith
  | m + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have h2 := stageCost_fig3_one_twentieth_lower 2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h2
    suffices hmono : ∀ n : ℕ,
        stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) 2 (17 / 20) ≤
          stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) (n + 2) (17 / 20) by
      exact le_trans h2 (by simpa [Nat.add_assoc] using hmono (m + 1))
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, stageCost_fig3_unit_succ (μ := n + 2)]
      have hH := binaryEntropy_ge_eighty_eight_of_mem_Icc (hbk_q (n + 3) (by omega))
      linarith

private lemma stageCost_fig3_seven_tenths_lower (μ : ℕ) :
    stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (7 / 10) 1 (17 / 20) +
      (if μ = 0 then 3 / 100 else 0) ≤
      stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (7 / 10) μ (17 / 20) := by
  obtain ⟨_, hb1_p, _, _, _⟩ := beliefEvol_fig3_values
  have h49 := binaryEntropy_forty_nine_two_hundredths_le
  match μ with
  | 0 =>
    simp only [↓reduceIte]
    rw [stageCost_fig3_unit_succ, hb1_p]; linarith
  | m + 1 =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, stageCost_fig3_unit_succ (μ := m + 1)]
      have hH := binaryEntropy_ge_eighty_eight_of_mem_Icc
        (beliefEvol_fig3_seven_tenths_ge2 (k := m + 2) (by omega))
      linarith

/-- On the Fig. 3 Markov source ($p = 7/10$, $q = 19/20$), unit delay $\nu = \delta_1$, and
penalty parameter $\beta = 17/20$, exchanging $\inf_{\mu \in \mathbb{N}}$ with the stationary
post-delay expectation (`\label{c-20}`, line 789 of `document.tex`) fails strictly:
$\mathbb{E}[\inf_\mu \dots] < \inf_\mu \mathbb{E}[\dots]$. -/
theorem appendixC_inf_expect_swap_erratum :
    stationaryPostDelayExpect (7 / 10) (19 / 20) (diracDelayPMF 1)
      (fun ω ↦ ⨅ μ : ℕ, stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω μ (17 / 20)) <
    ⨅ μ : ℕ, stationaryPostDelayExpect (7 / 10) (19 / 20) (diracDelayPMF 1)
      (fun ω ↦ stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω μ (17 / 20)) := by
  have hbdd_q : BddBelow (Set.range (fun μ : ℕ ↦
      stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) μ (17 / 20))) := by
    refine ⟨stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) 0 (17 / 20), ?_⟩
    rintro _ ⟨μ, rfl⟩
    have h := stageCost_fig3_one_twentieth_lower μ
    split_ifs at h <;> linarith
  have hbdd_p : BddBelow (Set.range (fun μ : ℕ ↦
      stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (7 / 10) μ (17 / 20))) := by
    refine ⟨stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (7 / 10) 1 (17 / 20), ?_⟩
    rintro _ ⟨μ, rfl⟩
    have h := stageCost_fig3_seven_tenths_lower μ
    split_ifs at h <;> linarith
  have hLHS : stationaryPostDelayExpect (7 / 10) (19 / 20) (diracDelayPMF 1)
      (fun ω ↦ ⨅ μ : ℕ, stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω μ (17 / 20)) ≤
      (14 / 33) * stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) 0 (17 / 20) +
      (19 / 33) * stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (7 / 10) 1 (17 / 20) := by
    rw [stationaryPostDelayExpect_fig3_unit]
    have hq0 := ciInf_le hbdd_q 0
    have hp1 := ciInf_le hbdd_p 1
    linarith
  have hRHS :
      (14 / 33) * stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (1 / 20) 0 (17 / 20) +
      (19 / 33) * stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) (7 / 10) 1 (17 / 20) +
      1 / 300 ≤
      ⨅ μ : ℕ, stationaryPostDelayExpect (7 / 10) (19 / 20) (diracDelayPMF 1)
        (fun ω ↦ stageCost (7 / 10) (19 / 20) (diracDelayPMF 1) ω μ (17 / 20)) := by
    refine le_ciInf fun μ ↦ ?_
    rw [stationaryPostDelayExpect_fig3_unit]
    have hq := stageCost_fig3_one_twentieth_lower μ
    have hp := stageCost_fig3_seven_tenths_lower μ
    by_cases hμ : μ = 0
    · subst hμ; simp only [↓reduceIte, add_zero] at hq hp; linarith
    · simp only [hμ, ↓reduceIte, add_zero] at hq hp; linarith
  linarith

/-- For every valid Markov source `(p, q)`, every valid delay distribution `ν`, and every
$\beta \le 0$, the infimum over $\mu \in \mathbb{N}$ in `\label{c-20}` (line 795 of `document.tex`)
is identically $0$ (attained at $\mu = 0$), so its limit as $\beta \to -\infty$ (`Filter.atBot`) is
$0$ rather than $+\infty$. -/
theorem appendixC_neg_infty_limit_erratum
    {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ} (hν : IsValidDelayPMF ν) :
    (∀ β : ℝ, β ≤ 0 →
      (⨅ μ : ℕ, stationaryPostDelayExpect p q ν (fun ω ↦
        ∑ k ∈ Finset.range μ,
          ((∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)) - β))) = 0) ∧
    Tendsto
      (fun β : ℝ ↦ ⨅ μ : ℕ, stationaryPostDelayExpect p q ν (fun ω ↦
        ∑ k ∈ Finset.range μ,
          ((∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)) - β)))
      atBot (𝓝 0) := by
  have hzero : ∀ β : ℝ, β ≤ 0 →
      (⨅ μ : ℕ, stationaryPostDelayExpect p q ν (fun ω ↦
        ∑ k ∈ Finset.range μ,
          ((∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)) - β))) = 0 := by
    intro β hβ
    have h0 : stationaryPostDelayExpect p q ν (fun ω ↦
        ∑ k ∈ Finset.range 0,
          ((∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)) - β)) = 0 := by
      rw [stationaryPostDelayExpect_def]
      have hfun : (fun y : ℕ ↦ (ν y).toReal *
          (equilibriumBelief p q * 0 + (1 - equilibriumBelief p q) * 0)) =
          fun y : ℕ ↦ (ν y).toReal * 0 := by ext y; ring
      simp only [Finset.range_zero, Finset.sum_empty]
      rw [hfun, tsum_mul_right, hν.tsum_toReal_eq_one, mul_zero]
    have hnonneg : ∀ μ : ℕ, 0 ≤ stationaryPostDelayExpect p q ν (fun ω ↦
        ∑ k ∈ Finset.range μ,
          ((∑' y : ℕ, (ν y).toReal * binaryEntropy (beliefEvol p q (k + y) ω)) - β)) := by
      intro μ
      rw [stationaryPostDelayExpect_def]
      refine tsum_nonneg fun y ↦ ?_
      have hterm : ∀ {ω : ℝ}, ω ∈ Set.Icc 0 1 →
          0 ≤ ∑ k ∈ Finset.range μ,
            ((∑' z : ℕ, (ν z).toReal * binaryEntropy (beliefEvol p q (k + z) ω)) - β) := by
        intro ω hω
        refine Finset.sum_nonneg fun k _ ↦ ?_
        have htsum_nonneg : 0 ≤ ∑' z : ℕ,
            (ν z).toReal * binaryEntropy (beliefEvol p q (k + z) ω) := by
          refine tsum_nonneg fun z ↦ mul_nonneg ENNReal.toReal_nonneg ?_
          have hb := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω (k + z)
          exact binaryEntropy_nonneg hb.1 hb.2
        linarith
      have h1q : 1 - qStep p q y ∈ Set.Icc 0 1 :=
        ⟨sub_nonneg.mpr (qStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one y),
         sub_le_self 1 (qStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one y)⟩
      have hp : pStep p q y ∈ Set.Icc 0 1 :=
        ⟨pStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one y,
         pStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one y⟩
      exact mul_nonneg ENNReal.toReal_nonneg
        (add_nonneg
          (mul_nonneg h.equilibriumBelief_pos.le (hterm h1q))
          (mul_nonneg (sub_nonneg.mpr h.equilibriumBelief_lt_one.le) (hterm hp)))
    have hbdd : BddBelow (Set.range _) := ⟨(0 : ℝ), by rintro _ ⟨μ, rfl⟩; exact hnonneg μ⟩
    exact le_antisymm ((ciInf_le hbdd 0).trans_eq h0) (le_ciInf hnonneg)
  exact ⟨hzero, tendsto_const_nhds.congr'
    (by filter_upwards [Iic_mem_atBot (0 : ℝ)] with β hβ; exact (hzero β hβ).symm)⟩

end Papers.arxiv_2405_02924
