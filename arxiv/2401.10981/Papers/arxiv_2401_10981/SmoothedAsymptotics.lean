module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2401_10981.Defs
public import Papers.arxiv_2401_10981.SeriesAndEulerMaclaurin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Smoothed Asymptotics and Enhanced Regulators

This module formalizes Section 2 divergence, linearity, zeta functional equation, and odd Bernoulli
vanishing statements together with Section 2.2 of Padilla and Smith (`arXiv:2401.10981v1`),
covering sharp step-cutoff truncation, absolute convergence preservation, Grandi's series under
exponential smoothing, half-line Euler–Maclaurin summation, remainder scaling, smoothed
monomial/polynomial asymptotics, Ramanujan's cancellation limit, and enhanced regulators.

## Main declarations

- `not_summable_pnat_cpow`, `not_tendsto_sum_Icc_cpow_of_re_nonneg`, `not_tendsto_sum_Icc_rpow`,
  `not_tendsto_sum_Icc_cpow`: divergence of $\sum_{n=1}^\infty n^z$ for $\mathrm{Re}(z) \ge -1$.
- `riemannZeta_functional_eq`, `bernoulli'_odd_eq_zero`: zeta functional equation and odd
  Bernoulli vanishing $B_{2n+1} = 0$ ($n \ge 1$).
- `stepCutoff`, `tsum_mul_stepCutoff_div_eq`: sharp step cutoff and partial sum identity.
- `tendsto_tsum_mul_regulator_of_summable`, `tendsto_tsum_mul_isRegulator_of_summable`,
  `tsum_pnat_add_mul_regulator`, `tsum_pnat_smul_mul_regulator`,
  `tendsto_tsum_pnat_linear_comb_mul_regulator`: preservation of convergent series and linearity
  under smoothed cutoffs.
- `grandi_tsum_exp`, `tendsto_grandi_exp`, `exists_isRegulator_eqOn_exp_neg`: Grandi's series
  with $e^{-x}$ and construction of a smooth regulator agreeing with $e^{-x}$ on $[0, \infty)$.
- `tsum_pnat_euler_maclaurin`: half-line Euler–Maclaurin formula for `IsHalfLineSchwartz`.
- `eulerMaclaurin_monomial_remainder_eq`, `eulerMaclaurin_monomial_remainder_isBigO`:
  remainder rescaling and $\mathcal{O}(1/N)$ bound for $m \ge z + 2$.
- `smoothed_monomial_asymptotics`, `smoothed_linear_asymptotics`, `smoothed_poly_asymptotics`:
  smoothed asymptotics `\eqref{EM2}` for monomials, $n$, and polynomials.
- `ramanujan_cancellation_tendsto`: cancellation limit
  $\lim_{N \to \infty} (\sum_{n=1}^\infty n^z \eta(n/N) - \int_0^\infty x^z \eta(x/N)\,dx)
  = \mathrm{Re}\,\zeta(-z)$.
- `tendsto_smoothed_monomial_of_isEnhancedOrder`, `tendsto_smoothed_poly_of_isEnhancedRange`,
  `tendsto_smoothed_two_pows_of_isEnhancedRange`: divergence-free enhanced convergence.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 2 (lines 154, 162, 177) and Section 2.2 (`\label{SectTaosmoothasymptotics}`,
  lines 223–285, 319–324).

## Formalization Notes

- At line 284 of `QFT1PRDv1revised.tex`, the monomial sum starts at $n = 0$; this agrees with
  the sum from $n = 1$ for $z \ge 1$ (`tendsto_smoothed_monomial_nat_of_isEnhancedOrder`) but
  differs by $1$ at $z = 0$.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology ContDiff SchwartzMap

private lemma sum_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (a : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.range N, a (k + 1) = ∑ n ∈ Finset.Icc 1 N, a n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]

/-! ### 1. Section 2 Divergence, Functional Equation, and Odd Bernoulli Numbers -/

private lemma norm_pnat_cpow_ge_one {z : ℂ} (hz : 0 ≤ z.re) (n : ℕ+) :
    1 ≤ ‖((n : ℕ) : ℂ) ^ z‖ := by
  rw [Complex.norm_natCast_cpow_of_pos n.pos]
  exact Real.one_le_rpow (Nat.one_le_cast.mpr n.pos) hz

/-- For $\mathrm{Re}(z) \ge 0$, the sequence $n \mapsto n^z$ ($n \ge 1$) has norm at least $1$
and hence does not tend to $0$. -/
theorem not_tendsto_zero_pnat_cpow_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    ¬ Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) ^ z) atTop (𝓝 0) := by
  intro ht
  have hnorm : Tendsto (fun n : ℕ+ ↦ ‖((n : ℕ) : ℂ) ^ z‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using ht.norm
  rcases ((tendsto_order.mp hnorm).2 1 one_pos).exists with ⟨n, hn⟩
  linarith [norm_pnat_cpow_ge_one hz n]

/-- Cauchy divergence of partial sums $\sum_{n=1}^N n^z$ when $\mathrm{Re}(z) \ge 0$. -/
theorem not_tendsto_sum_Icc_cpow_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ z) atTop (𝓝 L) := by
  intro ht
  have hdiff : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ z) atTop (𝓝 0) := by
    refine ((sub_self L ▸ (ht.comp (tendsto_add_atTop_nat 1)).sub ht)).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hnorm : Tendsto (fun N : ℕ ↦ ‖((N + 1 : ℕ) : ℂ) ^ z‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hdiff.norm
  rcases ((tendsto_order.mp hnorm).2 1 one_pos).exists with ⟨N, hN⟩
  exact absurd hN (not_lt.mpr (norm_pnat_cpow_ge_one hz ⟨N + 1, Nat.succ_pos N⟩))

/-- Divergence of $\sum_{n=1}^\infty n^z$ for all $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ge -1$
(Section 2, line 154). -/
theorem not_summable_pnat_cpow {z : ℂ} (hz : -1 ≤ z.re) :
    ¬ Summable (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) ^ z) := by
  intro hsum
  by_cases hz0 : 0 ≤ z.re
  · have hnorm := ((Equiv.pnatEquivNat.symm.summable_iff
      (f := fun n : ℕ+ ↦ ((n : ℕ) : ℂ) ^ z)).mpr hsum).tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    rcases ((tendsto_order.mp hnorm).2 1 one_pos).exists with ⟨k, hk⟩
    exact absurd hk (not_lt.mpr (norm_pnat_cpow_ge_one hz0 ⟨k + 1, Nat.succ_pos k⟩))
  · have hharm : Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum.norm
      rw [Complex.norm_natCast_cpow_of_pos n.pos, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr n.pos) hz
    have hsucc : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
      ((Equiv.pnatEquivNat.symm.summable_iff (f := fun n : ℕ+ ↦ (1 : ℝ) / n)).mpr hharm).congr
        fun _ ↦ rfl
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hsucc))

/-- Divergence of $\sum_{n=1}^\infty n^z$ for real $z \ge -1$. -/
theorem not_summable_pnat_rpow {z : ℝ} (hz : -1 ≤ z) :
    ¬ Summable (fun n : ℕ+ ↦ (n : ℝ) ^ z) := by
  intro hsum
  have heq : (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) ^ (z : ℂ)) =
      fun n : ℕ+ ↦ (((n : ℝ) ^ z : ℝ) : ℂ) := by
    funext n; exact (Complex.ofReal_cpow (by positivity) z).symm
  exact not_summable_pnat_cpow (by simpa using hz) (heq ▸ Complex.summable_ofReal.mpr hsum)

/-- Cauchy divergence of partial sums $\sum_{n=1}^N n^z$ for every real $z \ge -1$. -/
theorem not_tendsto_sum_Icc_rpow {z : ℝ} (hz : -1 ≤ z) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ z) atTop (𝓝 L) := by
  intro ht
  have hsum_nat : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ z) := by
    rcases ((tendsto_order.mp ht).2 (L + 1) (by linarith)).exists_forall_of_atTop with
      ⟨N₀, hN₀⟩
    refine summable_of_sum_range_le
      (c := max (L + 1) (∑ n ∈ Finset.Icc 1 N₀, (n : ℝ) ^ z))
      (fun _ ↦ by positivity) fun N ↦ ?_
    rw [sum_range_succ_eq_sum_Icc (fun n ↦ (n : ℝ) ^ z) N]
    by_cases hN : N₀ ≤ N
    · exact (hN₀ N hN).le.trans (le_max_left _ _)
    · push Not at hN
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN.le)
        fun _ _ _ ↦ by positivity).trans (le_max_right _ _)
  exact not_summable_pnat_rpow hz
    ((Equiv.pnatEquivNat.symm.summable_iff (f := fun n : ℕ+ ↦ (n : ℝ) ^ z)).mp hsum_nat)

private lemma not_tendsto_cos_mul_log_nat {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ Real.cos (b * Real.log ((N + 1 : ℕ) : ℝ))) atTop (𝓝 c) := by
  intro hc
  have hlog_step : ∀ N : ℕ, 1 ≤ N →
      b * Real.log ((N + 1 : ℕ) : ℝ) - b * Real.log (N : ℝ) ≤ b / (N : ℝ) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog : Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
        ((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hN0.ne'] at hlog
    have hsub : ((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1 = 1 / (N : ℝ) := by push_cast; field_simp; ring
    rw [hsub] at hlog
    calc b * Real.log ((N + 1 : ℕ) : ℝ) - b * Real.log (N : ℝ)
        = b * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) := by ring
      _ ≤ b * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hlog hb.le
      _ = b / (N : ℝ) := by ring
  have hlog_tend : Tendsto (fun N : ℕ ↦ b * Real.log ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.const_mul_atTop hb).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hc (1 / 2) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (3 * b / Real.pi)
  let M₀ : ℕ := max M₁ M₂
  have hstep_bd : ∀ N : ℕ, M₀ < N → b / (N : ℝ) < Real.pi / 3 := fun N hMN ↦ by
    have hN2 : (M₂ : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt (le_max_right M₁ M₂) hMN
    have hN0 : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg M₂ : (0 : ℝ) ≤ M₂)]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ hN0 (by norm_num : (0 : ℝ) < 3)]
    have hlt := (div_lt_iff₀ hpi).mp (hM₂.trans hN2)
    linarith
  have hfind : ∀ T : ℝ, b * Real.log ((M₀ + 1 : ℕ) : ℝ) < T →
      ∃ N : ℕ, M₀ ≤ N ∧ T ≤ b * Real.log ((N + 1 : ℕ) : ℝ) ∧
        b * Real.log ((N + 1 : ℕ) : ℝ) ≤ T + Real.pi / 3 := by
    intro T hT
    classical
    have hex : ∃ N : ℕ, M₀ ≤ N ∧ T ≤ b * Real.log ((N + 1 : ℕ) : ℝ) := by
      rcases ((hlog_tend.eventually_ge_atTop T).and (eventually_ge_atTop M₀)).exists with
        ⟨N, hNT, hNM⟩
      exact ⟨N, hNM, hNT⟩
    let N := Nat.find hex
    have hN : M₀ ≤ N ∧ T ≤ b * Real.log ((N + 1 : ℕ) : ℝ) := Nat.find_spec hex
    have hNM_lt : M₀ < N := by
      rcases eq_or_lt_of_le hN.1 with hEq | hLt
      · rw [← hEq] at hN; linarith [hN.2]
      · exact hLt
    have hprev : ¬ (M₀ ≤ N - 1 ∧ T ≤ b * Real.log (((N - 1) + 1 : ℕ) : ℝ)) :=
      Nat.find_min hex (by omega)
    have hprev_lt : b * Real.log (N : ℝ) < T := by
      rw [show (N : ℕ) = (N - 1) + 1 by omega]
      exact lt_of_not_ge fun hle ↦ hprev ⟨by omega, hle⟩
    have hstep := hlog_step N (by omega)
    have hdiv := hstep_bd N hNM_lt
    exact ⟨N, hN.1, hN.2, by linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (b * Real.log ((M₀ + 1 : ℕ) : ℝ) / (2 * Real.pi))
  have hk_lt : b * Real.log ((M₀ + 1 : ℕ) : ℝ) < (k : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mp hk
  obtain ⟨N₁, hN₁M, hT₁_lo, hT₁_hi⟩ := hfind ((k : ℝ) * (2 * Real.pi)) hk_lt
  obtain ⟨N₂, hN₂M, hT₂_lo, hT₂_hi⟩ :=
    hfind (Real.pi + (k : ℝ) * (2 * Real.pi)) (by linarith [Real.pi_pos])
  let θ₁ : ℝ := b * Real.log ((N₁ + 1 : ℕ) : ℝ) - (k : ℝ) * (2 * Real.pi)
  let θ₂ : ℝ := b * Real.log ((N₂ + 1 : ℕ) : ℝ) - Real.pi - (k : ℝ) * (2 * Real.pi)
  have hcos₁_ge : (1 / 2 : ℝ) ≤ Real.cos (b * Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
    rw [show b * Real.log ((N₁ + 1 : ℕ) : ℝ) = θ₁ + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (x := θ₁) (y := Real.pi / 3)
      (by dsimp [θ₁]; linarith) (by linarith [Real.pi_pos]) (by dsimp [θ₁]; linarith)
  have hcos₂_le : Real.cos (b * Real.log ((N₂ + 1 : ℕ) : ℝ)) ≤ -(1 / 2 : ℝ) := by
    rw [show b * Real.log ((N₂ + 1 : ℕ) : ℝ) = (θ₂ + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, ← Real.cos_pi_div_three]
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (x := θ₂) (y := Real.pi / 3)
      (by dsimp [θ₂]; linarith) (by linarith [Real.pi_pos]) (by dsimp [θ₂]; linarith)
    linarith
  have hd₁ : |Real.cos (b * Real.log ((N₁ + 1 : ℕ) : ℝ)) - c| < 1 / 2 := by
    simpa [Real.dist_eq] using hM₁ N₁ ((le_max_left M₁ M₂).trans hN₁M)
  have hd₂ : |Real.cos (b * Real.log ((N₂ + 1 : ℕ) : ℝ)) - c| < 1 / 2 := by
    simpa [Real.dist_eq] using hM₁ N₂ ((le_max_left M₁ M₂).trans hN₂M)
  linarith [(abs_lt.mp hd₁).2, (abs_lt.mp hd₂).1]

private lemma not_tendsto_cpow_re_neg_one {z : ℂ} (hz_re : z.re = -1) (hz_im : z.im ≠ 0)
    (w : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (z + 1)) atTop (𝓝 w) := by
  intro hw
  have hre : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) ^ (z + 1)).re) atTop (𝓝 w.re) :=
    (Complex.continuous_re.tendsto w).comp hw
  have hz1 : z + 1 = Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [hz_re]
  have hcos : ∀ N : ℕ, (((N + 1 : ℕ) : ℂ) ^ (z + 1)).re =
      Real.cos (|z.im| * Real.log ((N + 1 : ℕ) : ℝ)) := fun N ↦ by
    have hx_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [hz1, show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le,
      show ((Real.log ((N + 1 : ℕ) : ℝ) : ℂ) * (Complex.I * (z.im : ℂ))) =
        ((Real.log ((N + 1 : ℕ) : ℝ) * z.im : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp only [mul_zero, zero_mul, sub_self, add_zero]
    rcases abs_cases z.im with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_comm]
    · rw [h, neg_mul, Real.cos_neg, mul_comm]
  exact not_tendsto_cos_mul_log_nat (abs_pos.mpr hz_im) w.re (hre.congr hcos)

/-- Cauchy divergence of partial sums $\sum_{n=1}^N n^z$ for every complex $z$ with
$\mathrm{Re}(z) \ge -1$ (Section 2, line 154). -/
theorem not_tendsto_sum_Icc_cpow {z : ℂ} (hz : -1 ≤ z.re) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ z) atTop (𝓝 L) := by
  by_cases hz0 : 0 ≤ z.re
  · exact not_tendsto_sum_Icc_cpow_of_re_nonneg hz0 L
  push Not at hz0
  by_cases hz_neg1 : z = -1
  · subst hz_neg1
    intro ht
    have hre := (Complex.continuous_re.tendsto L).comp ht
    have heq : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-1 : ℂ)).re =
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-1 : ℝ) := fun N ↦ by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hcast : (n : ℂ) ^ (-1 : ℂ) = (((n : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_cpow (Nat.cast_nonneg n) (-1 : ℝ)).symm
      rw [hcast, Complex.ofReal_re]
    exact not_tendsto_sum_Icc_rpow (le_refl (-1)) L.re (hre.congr heq)
  intro ht
  have hz_ne0 : z ≠ 0 := fun h ↦ by simp [h] at hz0
  let d : ℕ → ℂ := fun k ↦
    ((k + 1 : ℕ) : ℂ) ^ z - ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (x : ℂ) ^ z
  have hhint : ∀ k : ℕ,
      IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ z) volume
        ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := fun k ↦ by
    refine intervalIntegral.intervalIntegrable_cpow (Or.inr fun h0 ↦ ?_)
    rw [uIcc_of_le (by push_cast; linarith)] at h0
    linarith [h0.1, (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
  have hd_norm : ∀ k : ℕ, ‖d k‖ ≤ ‖z‖ * ((k + 1 : ℕ) : ℝ) ^ (z.re - 1) := fun k ↦ by
    let a : ℝ := ((k + 1 : ℕ) : ℝ)
    let b : ℝ := ((k + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := by simp only [a]; positivity
    have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
    have hderiv_bd : ∀ y ∈ Icc a b, ‖z * (y : ℂ) ^ (z - 1)‖ ≤ ‖z‖ * a ^ (z.re - 1) := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha_pos hy.1 (by linarith)) (norm_nonneg z)
    have hdiff_bd : ∀ x ∈ uIoc a b,
        ‖((k + 1 : ℕ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ ‖z‖ * a ^ (z.re - 1) := fun x hx ↦ by
      rw [uIoc_of_le hab] at hx
      have hx_mem : x ∈ Icc a b := Ioc_subset_Icc_self hx
      have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
      have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc a b) (f := fun t : ℝ ↦ (t : ℂ) ^ z)
        (f' := fun t : ℝ ↦ z * (t : ℂ) ^ (z - 1))
        (fun y hy ↦ (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le ha_pos hy.1).ne'
          hz_ne0).hasDerivWithinAt)
        hderiv_bd ha_mem hx_mem
      have hx_dist : ‖x - a‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx_mem.1)]
        have hba : b - a = 1 := by simp only [a, b]; push_cast; ring
        linarith [hx_mem.2]
      calc ‖((k + 1 : ℕ) : ℂ) ^ z - (x : ℂ) ^ z‖
          = ‖(x : ℂ) ^ z - (a : ℂ) ^ z‖ := by
            rw [norm_sub_rev]; congr 1
        _ ≤ (‖z‖ * a ^ (z.re - 1)) * ‖x - a‖ := hmv
        _ ≤ (‖z‖ * a ^ (z.re - 1)) * 1 :=
            mul_le_mul_of_nonneg_left hx_dist (by positivity)
        _ = ‖z‖ * a ^ (z.re - 1) := mul_one _
    have hd_eq : d k = ∫ x in a..b, (((k + 1 : ℕ) : ℂ) ^ z - (x : ℂ) ^ z) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hhint k),
        intervalIntegral.integral_const,
        show b - a = 1 by simp only [a, b]; push_cast; ring, one_smul]
    rw [hd_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hdiff_bd
    have hba : |b - a| = 1 := by simp only [a, b]; push_cast; norm_num
    rwa [hba, mul_one] at hle
  have hbound_sum : Summable (fun k : ℕ ↦ ‖z‖ * ((k + 1 : ℕ) : ℝ) ^ (z.re - 1)) := by
    have h1 : 1 < 1 - z.re := by linarith
    have hs : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (1 - z.re))⁻¹) := by
      have h0 := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr h1)
      simpa only [Nat.cast_add, Nat.cast_one] using h0
    refine (hs.mul_left ‖z‖).congr fun k ↦ ?_
    rw [← Real.rpow_neg (by positivity), show -(1 - z.re) = z.re - 1 by ring]
  have hd_sum : Summable d := Summable.of_norm_bounded hbound_sum hd_norm
  let C : ℂ := ∑' k : ℕ, d k
  have hd_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, d k) atTop (𝓝 C) :=
    hd_sum.hasSum.tendsto_sum_nat
  have htel : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (x : ℂ) ^ z) =
        (((N + 1 : ℕ) : ℂ) ^ (z + 1) - 1) / (z + 1) := fun N ↦ by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := N)
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (f := fun x : ℝ ↦ (x : ℂ) ^ z)
      fun k _ ↦ hhint k
    rw [hadj, zero_add, Nat.cast_one]
    have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      rw [uIcc_of_le (by push_cast; linarith)]
      intro hmem; linarith [hmem.1]
    rw [integral_cpow (Or.inr ⟨hz_neg1, h0⟩), Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.one_cpow]
  have hdiff_eq : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ z) - ∑ k ∈ Finset.range N, d k =
        (((N + 1 : ℕ) : ℂ) ^ (z + 1) - 1) / (z + 1) := fun N ↦ by
    simp only [d, Finset.sum_sub_distrib, sum_range_succ_eq_sum_Icc (fun n ↦ (n : ℂ) ^ z) N,
      htel N]
    ring
  have hquot_tend :
      Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) ^ (z + 1) - 1) / (z + 1)) atTop (𝓝 (L - C)) :=
    (ht.sub hd_tend).congr hdiff_eq
  have hpow_tend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (z + 1))
      atTop (𝓝 ((L - C) * (z + 1) + 1)) := by
    have hz1_ne : z + 1 ≠ 0 := fun h ↦ hz_neg1 (eq_neg_of_add_eq_zero_left h)
    refine ((hquot_tend.mul_const (z + 1)).add_const 1).congr fun N ↦ ?_
    rw [div_mul_cancel₀ _ hz1_ne, sub_add_cancel]
  rcases lt_or_eq_of_le hz with hgt | heq
  · have hnorm_tend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (z.re + 1))
        atTop (𝓝 ‖(L - C) * (z + 1) + 1‖) := by
      refine hpow_tend.norm.congr fun N ↦ ?_
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.add_re, Complex.one_re]
    have hinf : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (z.re + 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_tend hinf
  · have hz_im : z.im ≠ 0 := fun h ↦ hz_neg1 (Complex.ext (by simp [heq]) (by simp [h]))
    exact not_tendsto_cpow_re_neg_one heq.symm hz_im _ hpow_tend

/-- Functional equation for the Riemann zeta function (Section 2, line 162):
$\zeta(z) = 2^z \pi^{z-1} \sin(\pi z / 2) \Gamma(1 - z) \zeta(1 - z)$ for
$z \notin \mathbb{N}$. -/
theorem riemannZeta_functional_eq {z : ℂ} (hz0 : z ≠ 0) (hz_pos : ∀ n : ℕ, z ≠ (n : ℂ) + 1) :
    riemannZeta z =
      (2 : ℂ) ^ z * (Real.pi : ℂ) ^ (z - 1) * Complex.sin (Real.pi * z / 2) *
        Complex.Gamma (1 - z) * riemannZeta (1 - z) := by
  have hfe := riemannZeta_one_sub (s := 1 - z) (fun n h ↦ hz_pos n (by linear_combination -h))
    (fun h ↦ hz0 (by linear_combination -h))
  rw [sub_sub_cancel] at hfe
  have hpi2 : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-(1 - z)) =
      (2 : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ (z - 1) := by
    rw [show -(1 - z) = z - 1 by ring]
    exact Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_nonneg (z - 1)
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (z - 1) = (2 : ℂ) ^ z := by
    rw [Complex.cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]; field_simp
  have hcos : Complex.cos (↑Real.pi * (1 - z) / 2) = Complex.sin (↑Real.pi * z / 2) := by
    rw [show (↑Real.pi * (1 - z) / 2 : ℂ) = ↑Real.pi / 2 - ↑Real.pi * z / 2 by ring,
      Complex.cos_pi_div_two_sub]
  rw [hfe, hpi2, hcos, ← h2pow]; ring

/-- Functional equation for $\zeta(z)$ on the half-plane $\mathrm{Re}(z) < 1$ ($z \ne 0$). -/
theorem riemannZeta_functional_eq_of_re_lt_one {z : ℂ} (hz : z.re < 1) (hz0 : z ≠ 0) :
    riemannZeta z =
      (2 : ℂ) ^ z * (Real.pi : ℂ) ^ (z - 1) * Complex.sin (Real.pi * z / 2) *
        Complex.Gamma (1 - z) * riemannZeta (1 - z) := by
  refine riemannZeta_functional_eq hz0 fun n h ↦ ?_
  have hre : z.re = (n : ℝ) + 1 := by simpa using congrArg Complex.re h
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Vanishing of odd Bernoulli numbers $B_{2n+1} = 0$ for $n \ge 1$ (Section 2.1, line 177). -/
theorem bernoulli'_odd_eq_zero {n : ℕ} (hn : 1 ≤ n) : bernoulli' (2 * n + 1) = 0 :=
  bernoulli'_eq_zero_of_odd ⟨n, rfl⟩ (by omega)

/-- Vanishing of odd Bernoulli numbers `_root_.bernoulli (2 * n + 1) = 0` for $n \ge 1$. -/
theorem bernoulli_odd_eq_zero {n : ℕ} (hn : 1 ≤ n) : _root_.bernoulli (2 * n + 1) = 0 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  exact bernoulli'_odd_eq_zero hn

/-! ### 2. Step Cutoff and Preservation of Convergent Series -/

/-- Sharp step cutoff $\theta(x) = 1$ for $x \le 1$ and $\theta(x) = 0$ for $x > 1$. -/
@[expose] noncomputable def stepCutoff (x : ℝ) : ℝ :=
  if x ≤ 1 then 1 else 0

/-- Unapplied definitional unfolding of `stepCutoff`. -/
theorem stepCutoff_def : stepCutoff = fun x : ℝ ↦ if x ≤ 1 then 1 else 0 := rfl

/-- Evaluation formula for `stepCutoff x`. -/
@[simp] theorem stepCutoff_apply (x : ℝ) : stepCutoff x = if x ≤ 1 then 1 else 0 := rfl

/-- `stepCutoff x = 1` when `x ≤ 1`. -/
theorem stepCutoff_of_le_one {x : ℝ} (hx : x ≤ 1) : stepCutoff x = 1 := by simp [hx]

/-- `stepCutoff x = 0` when `1 < x`. -/
theorem stepCutoff_of_one_lt {x : ℝ} (hx : 1 < x) : stepCutoff x = 0 := by simp [not_le.mpr hx]

/-- Partial sum identity `\eqref{233}`:
$\sum_{n=1}^\infty a_n \theta(n/N) = \sum_{n=1}^N a_n$ for $N \ge 1$. -/
theorem tsum_mul_stepCutoff_div_eq (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ+, a n * stepCutoff ((n : ℝ) / N) = ∑ n ∈ Finset.Icc 1 N, a n := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let emb : ℕ ↪ ℕ+ := ⟨fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, fun _ _ h ↦
    Nat.succ.inj (congrArg Subtype.val h)⟩
  let s : Finset ℕ+ := (Finset.range N).map emb
  have hmem : ∀ n : ℕ+, n ∈ s ↔ (n : ℕ) ≤ N := by
    intro n; simp only [s, Finset.mem_map, Finset.mem_range, emb]
    refine ⟨fun ⟨k, hk, h⟩ ↦ h ▸ hk, fun hn ↦ ⟨(n : ℕ) - 1, by omega, ?_⟩⟩
    exact Subtype.ext (by change (n : ℕ) - 1 + 1 = n; have := n.pos; omega)
  have hsupp : ∀ n : ℕ+, n ∉ s → a n * stepCutoff ((n : ℝ) / N) = 0 := fun n hn ↦ by
    have hgt : 1 < (n : ℝ) / N :=
      (one_lt_div hN_pos).mpr (by exact_mod_cast not_le.mp ((hmem n).not.mp hn))
    rw [stepCutoff_of_one_lt hgt, mul_zero]
  rw [tsum_eq_sum hsupp]
  have hs_eq : ∑ n ∈ s, a n * stepCutoff ((n : ℝ) / N) = ∑ n ∈ s, a n :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [stepCutoff_of_le_one ((div_le_one hN_pos).mpr (by exact_mod_cast (hmem n).mp hn)),
        mul_one]
  rw [hs_eq, Finset.sum_map]
  exact sum_range_succ_eq_sum_Icc a N

/-- Preservation of absolute convergence under bounded regulators continuous at $0$ with
$\eta(0) = 1$: $\lim_{N \to \infty} \sum_{n=1}^\infty a_n \eta(n/N) = \sum_{n=1}^\infty a_n$. -/
theorem tendsto_tsum_mul_regulator_of_summable {a : ℕ+ → ℝ} (ha : Summable a) {η : ℝ → ℝ}
    (hbd : ∃ C : ℝ, ∀ x ≥ 0, |η x| ≤ C) (hcont : ContinuousAt η 0) (h0 : η 0 = 1) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, a n * η ((n : ℝ) / N)) atTop (𝓝 (∑' n : ℕ+, a n)) := by
  rcases hbd with ⟨C, hC⟩
  refine tendsto_tsum_of_dominated_convergence (ha.norm.mul_left (max C 0)) ?_ ?_
  · intro n
    have hη_lim : Tendsto (fun N : ℝ ↦ η ((n : ℝ) / N)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, id_eq, h0] using
        hcont.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)
    simpa only [mul_one] using tendsto_const_nhds.mul hη_lim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N _ n
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left ((hC _ (by positivity)).trans (le_max_left _ _))
      (abs_nonneg _)

/-- Preservation of absolute convergence for any `IsRegulator η`. -/
theorem tendsto_tsum_mul_isRegulator_of_summable {a : ℕ+ → ℝ} (ha : Summable a) {η : ℝ → ℝ}
    (hη : IsRegulator η) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, a n * η ((n : ℝ) / N)) atTop (𝓝 (∑' n : ℕ+, a n)) := by
  rcases hη.isHalfLineSchwartz.decay_val 0 with ⟨C, _, hbd⟩
  exact tendsto_tsum_mul_regulator_of_summable ha ⟨C, fun x hx ↦ by simpa using hbd x hx⟩
    hη.isHalfLineSchwartz.continuous.continuousAt hη.eval_zero

/-- Additivity of smoothed infinite sums (Section 2, line 156):
$\sum_{n=1}^\infty (a_n + b_n) \eta(n/N) = \sum_{n=1}^\infty a_n \eta(n/N) +
\sum_{n=1}^\infty b_n \eta(n/N)$ whenever both smoothed series converge. -/
theorem tsum_pnat_add_mul_regulator {a b : ℕ+ → ℝ} {η : ℝ → ℝ} {N : ℝ}
    (ha : Summable (fun n : ℕ+ ↦ a n * η ((n : ℝ) / N)))
    (hb : Summable (fun n : ℕ+ ↦ b n * η ((n : ℝ) / N))) :
    ∑' n : ℕ+, (a n + b n) * η ((n : ℝ) / N) =
      (∑' n : ℕ+, a n * η ((n : ℝ) / N)) + ∑' n : ℕ+, b n * η ((n : ℝ) / N) := by
  simp_rw [add_mul]
  exact ha.tsum_add hb

/-- Scalar homogeneity of smoothed infinite sums (Section 2, line 156):
$\sum_{n=1}^\infty (c a_n) \eta(n/N) = c \sum_{n=1}^\infty a_n \eta(n/N)$. -/
theorem tsum_pnat_smul_mul_regulator (c : ℝ) (a : ℕ+ → ℝ) (η : ℝ → ℝ) (N : ℝ) :
    ∑' n : ℕ+, (c * a n) * η ((n : ℝ) / N) = c * ∑' n : ℕ+, a n * η ((n : ℝ) / N) := by
  simp_rw [mul_assoc]
  exact tsum_mul_left

/-- Hardy linearity of the smoothed summation limit (Section 2, line 156): if the smoothed sums
of $a$ and $b$ converge as $N \to \infty$ to $L_a$ and $L_b$ and both smoothed series are
eventually summable, then the smoothed sum of $\lambda a + \mu b$ converges to
$\lambda L_a + \mu L_b$. -/
theorem tendsto_tsum_pnat_linear_comb_mul_regulator {a b : ℕ+ → ℝ} {η : ℝ → ℝ}
    {lam mu L_a L_b : ℝ}
    (ha_sum : ∀ᶠ N : ℝ in atTop, Summable (fun n : ℕ+ ↦ a n * η ((n : ℝ) / N)))
    (hb_sum : ∀ᶠ N : ℝ in atTop, Summable (fun n : ℕ+ ↦ b n * η ((n : ℝ) / N)))
    (ha_lim : Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, a n * η ((n : ℝ) / N)) atTop (𝓝 L_a))
    (hb_lim : Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, b n * η ((n : ℝ) / N)) atTop (𝓝 L_b)) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (lam * a n + mu * b n) * η ((n : ℝ) / N))
      atTop (𝓝 (lam * L_a + mu * L_b)) := by
  refine ((ha_lim.const_mul lam).add (hb_lim.const_mul mu)).congr' ?_
  filter_upwards [ha_sum, hb_sum] with N ha hb
  rw [tsum_pnat_add_mul_regulator ((ha.mul_left lam).congr fun _ ↦ (mul_assoc _ _ _).symm)
      ((hb.mul_left mu).congr fun _ ↦ (mul_assoc _ _ _).symm),
    tsum_pnat_smul_mul_regulator, tsum_pnat_smul_mul_regulator]

/-! ### 3. Grandi's Series and Smooth Exponential Regulator -/

private lemma grandi_term_eq (N : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ (k + 1 - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) / N) =
      Real.exp (-1 / N) * (-Real.exp (-1 / N)) ^ k := by
  rw [Nat.add_sub_cancel, neg_eq_neg_one_mul (Real.exp (-1 / N)), mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp (-1 / N) * Real.exp ((k : ℝ) * (-1 / N)) =
      Real.exp (-((k + 1 : ℕ) : ℝ) / N) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

private lemma abs_neg_exp_neg_div_lt_one {N : ℝ} (hN : 0 < N) : |-Real.exp (-1 / N)| < 1 := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hN

/-- Summability of the exponentially smoothed Grandi series for $N > 0$. -/
theorem summable_grandi_exp {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ+ ↦ (-1 : ℝ) ^ ((n : ℕ) - 1) * Real.exp (-(n : ℝ) / N)) :=
  (Equiv.pnatEquivNat.symm.summable_iff
    (f := fun n : ℕ+ ↦ (-1 : ℝ) ^ ((n : ℕ) - 1) * Real.exp (-(n : ℝ) / N))).mp
    (((summable_geometric_of_abs_lt_one (abs_neg_exp_neg_div_lt_one hN)).mul_left
      (Real.exp (-1 / N))).congr fun k ↦ (grandi_term_eq N k).symm)

/-- Closed-form evaluation of Grandi's series under $e^{-x}$ regularization (Section 2.2,
line 248): $\sum_{n=1}^\infty (-1)^{n-1} e^{-n/N} = \frac{1}{e^{1/N} + 1}$ for $N > 0$. -/
theorem grandi_tsum_exp {N : ℝ} (hN : 0 < N) :
    ∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) - 1) * Real.exp (-(n : ℝ) / N) =
      1 / (Real.exp (1 / N) + 1) := by
  have htsum_eq :
      (∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) - 1) * Real.exp (-(n : ℝ) / N)) =
        ∑' k : ℕ, Real.exp (-1 / N) * (-Real.exp (-1 / N)) ^ k := by
    rw [← (Equiv.pnatEquivNat.symm.tsum_eq
      (f := fun n : ℕ+ ↦ (-1 : ℝ) ^ ((n : ℕ) - 1) * Real.exp (-(n : ℝ) / N)))]
    exact tsum_congr fun k ↦ grandi_term_eq N k
  rw [htsum_eq, tsum_mul_left, tsum_geometric_of_abs_lt_one (abs_neg_exp_neg_div_lt_one hN)]
  have hexp_pos : 0 < Real.exp (1 / N) := Real.exp_pos _
  rw [show Real.exp (-1 / N) = (Real.exp (1 / N))⁻¹ by rw [← Real.exp_neg, neg_div],
    sub_neg_eq_add]
  field_simp

/-- Limiting value of smoothed Grandi's series:
$\lim_{N \to \infty} \sum_{n=1}^\infty (-1)^{n-1} e^{-n/N} = \frac{1}{2}$. -/
theorem tendsto_grandi_exp :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) - 1) * Real.exp (-(n : ℝ) / N))
      atTop (𝓝 (1 / 2)) := by
  have hexp : Tendsto (fun N : ℝ ↦ Real.exp (1 / N)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hden : Tendsto (fun N : ℝ ↦ Real.exp (1 / N) + 1) atTop (𝓝 2) := by
    simpa only [one_add_one_eq_two] using hexp.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine (tendsto_const_nhds.div hden (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  exact (grandi_tsum_exp hN).symm

/-- `fun x ↦ Real.exp (-x)` belongs to `IsHalfLineSchwartz`. -/
theorem isHalfLineSchwartz_exp_neg : IsHalfLineSchwartz (fun x : ℝ ↦ Real.exp (-x)) := by
  refine (isHalfLineSchwartz_def _).mpr ⟨contDiff_id.neg.exp, fun k n ↦ ?_⟩
  have hderiv : ∀ x : ℝ, iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y)) x =
      (-1 : ℝ) ^ n * Real.exp (-x) := by
    induction n with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y)) =
        fun y : ℝ ↦ (-1 : ℝ) ^ m * Real.exp (-y) from funext ih]
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      exact (by convert h1.const_mul ((-1 : ℝ) ^ m) using 1; rw [pow_succ']; ring :
        HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ m * Real.exp (-y))
          ((-1 : ℝ) ^ (m + 1) * Real.exp (-x)) x).deriv
  rcases ((tendsto_order.mp (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)).2 1
    one_pos).exists_forall_of_atTop with ⟨R, hR⟩
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * Real.exp (-x)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_right R 0)) hcont.continuousOn
  refine ⟨max 1 (x₀ ^ k * Real.exp (-x₀)), fun x hx ↦ ?_⟩
  rw [hderiv x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos (-x))]
  by_cases hxR : max R 0 ≤ x
  · exact ((hR x ((le_max_left R 0).trans hxR)).le).trans (le_max_left _ _)
  · push Not at hxR; exact (hx₀ ⟨hx, hxR.le⟩).trans (le_max_right _ _)

/-- `fun x ↦ Real.exp (-x)` satisfies `IsRegulator`. -/
theorem isRegulator_exp_neg : IsRegulator (fun x : ℝ ↦ Real.exp (-x)) :=
  (isRegulator_iff _).mpr ⟨isHalfLineSchwartz_exp_neg, by simp⟩

/-- Existence of a Schwartz-class `IsRegulator` agreeing with $e^{-x}$ on $[0, \infty)$,
constructed via `Real.smoothTransition`. -/
theorem exists_isRegulator_eqOn_exp_neg :
    ∃ η : ℝ → ℝ, IsRegulator η ∧ Set.EqOn η (fun x ↦ Real.exp (-x)) (Ici (0 : ℝ)) := by
  let η : ℝ → ℝ := fun x ↦ Real.smoothTransition (x + 1) * Real.exp (-x)
  have hη_cd : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      contDiff_id.neg.exp
  have heq : Set.EqOn η (fun x ↦ Real.exp (-x)) (Ici (0 : ℝ)) := fun x hx ↦ by
    have h1 := Real.smoothTransition.one_of_one_le (by linarith [mem_Ici.mp hx] : (1 : ℝ) ≤ x + 1)
    simp [η, h1]
  have hhs : IsHalfLineSchwartz η := by
    refine (isHalfLineSchwartz_def _).mpr ⟨hη_cd, fun k n ↦ ?_⟩
    rcases isHalfLineSchwartz_exp_neg.decay k n with ⟨C, _, hbd⟩
    refine ⟨C, fun x hx ↦ ?_⟩
    have hderiv := iteratedDerivWithin_congr (n := n) heq hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        ((hη_cd.of_le (mod_cast le_top)).contDiffAt) hx,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        ((isHalfLineSchwartz_exp_neg.contDiff n).contDiffAt) hx] at hderiv
    rw [hderiv]; exact hbd x hx
  have h0 : η 0 = 1 := by simpa using heq (by norm_num : (0 : ℝ) ∈ Ici 0)
  exact ⟨η, (isRegulator_iff _).mpr ⟨hhs, h0⟩, heq⟩

/-- Existence of a global Schwartz map `ψ : 𝓢(ℝ, ℝ)` that is an `IsRegulator` and agrees with
$e^{-x}$ on $[0, \infty)$. -/
theorem exists_schwartzMap_isRegulator_eqOn_exp_neg :
    ∃ ψ : 𝓢(ℝ, ℝ), IsRegulator ψ ∧ Set.EqOn ψ (fun x ↦ Real.exp (-x)) (Ici (0 : ℝ)) := by
  obtain ⟨ψ, hψ⟩ := isHalfLineSchwartz_exp_neg.exists_schwartzMap
  have h0 : ψ 0 = 1 := by simpa using (hψ (by norm_num : (0 : ℝ) ∈ Ici 0)).symm
  exact ⟨ψ, isRegulator_of_schwartzMap ψ h0, fun x hx ↦ (hψ hx).symm⟩

/-! ### 4. Half-Line Euler–Maclaurin Summation Formula -/

/-- Any `IsHalfLineSchwartz` function is summable over `ℕ+`. -/
theorem summable_pnat_of_isHalfLineSchwartz {g : ℝ → ℝ} (hg : IsHalfLineSchwartz g) :
    Summable (fun n : ℕ+ ↦ g n) := by
  rcases hg.decay_val 2 with ⟨C, _, hbd⟩
  have hsq_pnat : Summable (fun n : ℕ+ ↦ C / (n : ℝ) ^ 2) :=
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C).congr
      fun n ↦ mul_one_div C _).comp_injective PNat.coe_injective
  refine Summable.of_norm_bounded hsq_pnat fun n ↦ ?_
  rw [Real.norm_eq_abs, le_div_iff₀ (by positivity), mul_comm]
  exact hbd n (by positivity)

/-- Integrability on `(0, ∞)` of the Euler–Maclaurin remainder integrand
$\tilde{B}_m(x) g^{(m)}(x)$ for any `IsHalfLineSchwartz g`. -/
theorem integrableOn_periodicBernoulli_mul_iteratedDeriv {g : ℝ → ℝ} (hg : IsHalfLineSchwartz g)
    (m : ℕ) :
    IntegrableOn (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m g x)
      (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Asymptotics.periodicBernoulli m x * iteratedDeriv m g x)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Asymptotics.measurable_periodicBernoulli m).mul
      ((hg.contDiff m).continuous_iteratedDeriv m le_rfl).measurable).aestronglyMeasurable
  have hint : IntegrableOn (iteratedDeriv m g) (Ioi (0 : ℝ)) := by
    simpa using hg.integrableOn_pow_mul_iteratedDeriv 0 m
  refine (hint.norm.const_mul (Asymptotics.bernoulliPolyBound m)).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m x)
    (abs_nonneg _)

/-- Half-line Euler–Maclaurin summation formula `\eqref{EM}` (equations `(252)` and `(256)` of
`QFT1PRDv1revised.tex`) for any `IsHalfLineSchwartz g` and `m ≥ 2`:
$$\sum_{n=1}^\infty g(n) = \int_0^\infty g(x)\,dx - \frac{g(0)}{2}
- \sum_{k=2}^m \frac{B_k}{k!} g^{(k-1)}(0)
+ \frac{(-1)^{m+1}}{m!} \int_0^\infty \tilde{B}_m(x) g^{(m)}(x)\,dx.$$ -/
theorem tsum_pnat_euler_maclaurin {g : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) (hg : IsHalfLineSchwartz g) :
    ∑' n : ℕ+, g n =
      (∫ x in Ioi (0 : ℝ), g x) - g 0 / 2 -
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) g 0) +
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m g x := by
  have hhasSum : HasSum (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℝ)) (∑' n : ℕ+, g n) :=
    ((Equiv.pnatEquivNat.symm.hasSum_iff (f := fun n : ℕ+ ↦ g n)).mpr
      (summable_pnat_of_isHalfLineSchwartz hg).hasSum).congr_fun fun _ ↦ rfl
  have hlhs : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), g n) atTop
      (𝓝 (∑' n : ℕ+, g n)) := by
    refine hhasSum.tendsto_sum_nat.congr fun M ↦ ?_
    rw [sum_range_succ_eq_sum_Icc (fun n ↦ g n)]
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ))
      (fun _ hn ↦ by simpa using hn) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun n hn ↦ ⟨n.toNat, ?_, Int.toNat_of_nonneg (by linarith [(Finset.mem_Icc.mp hn).1])⟩)
      (fun _ _ ↦ by push_cast; rfl)
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega
  have hint_g := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hg.integrableOn_Ioi
    tendsto_natCast_atTop_atTop).congr' (by filter_upwards with M; rfl)
  have hint_rem := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_periodicBernoulli_mul_iteratedDeriv hg m)
    tendsto_natCast_atTop_atTop).congr' (by filter_upwards with M; rfl)
  have hgM : Tendsto (fun M : ℕ ↦ g M / 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div] using
      (hg.tendsto_atTop.comp tendsto_natCast_atTop_atTop).div_const 2
  have hderivM : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) g M)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.Icc 2 m, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := (bernoulli' k : ℝ) / (k.factorial : ℝ))).mul
        ((hg.tendsto_iteratedDeriv_atTop (k - 1)).comp tendsto_natCast_atTop_atTop)
  let c0 : ℝ := g 0 / 2
  let s0 : ℝ := ∑ k ∈ Finset.Icc 2 m,
    ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) g 0
  let cm : ℝ := (-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)
  have hrhs_tend := ((((hint_g.add hgM).sub (tendsto_const_nhds (x := c0))).add hderivM).sub
    (tendsto_const_nhds (x := s0))).add ((tendsto_const_nhds (x := cm)).mul hint_rem)
  have hrel : ∀ M : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), g n =
      (∫ x in (0 : ℝ)..(M : ℝ), g x) + g M / 2 - c0 +
      (∑ k ∈ Finset.Icc 2 m,
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) g M) - s0 +
      cm * ∫ x in (0 : ℝ)..(M : ℝ), Asymptotics.periodicBernoulli m x * iteratedDeriv m g x := by
    intro M
    have hEM := sum_Icc_euler_maclaurin hm (by positivity : (0 : ℤ) ≤ M) (hg.contDiff m)
    have hIcc0 : Finset.Icc (0 : ℤ) (M : ℤ) = insert 0 (Finset.Icc (1 : ℤ) (M : ℤ)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc0, Finset.sum_insert (by simp)] at hEM
    simp only [Int.cast_zero, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib] at hEM
    dsimp only [c0, s0, cm]; linarith
  simpa only [add_zero] using tendsto_nhds_unique (hlhs.congr hrel) hrhs_tend

/-! ### 5. Remainder Scaling and Monomial / Polynomial Smoothed Asymptotics -/

private lemma iteratedDeriv_scaled_monomial (z m : ℕ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {N : ℝ} (hN : N ≠ 0) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ z * η (t / N)) x =
      N ^ ((z : ℤ) - m) * iteratedDeriv m (fun t : ℝ ↦ t ^ z * η t) (x / N) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ z * η t
  have hscale : (fun t : ℝ ↦ t ^ z * η (t / N)) = fun t : ℝ ↦ N ^ z * φ (N⁻¹ * t) := by
    funext t; simp only [φ, mul_pow, inv_pow, ← mul_assoc,
      mul_inv_cancel_left₀ (pow_ne_zero z hN), div_eq_inv_mul]
  rw [hscale, iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_mul ((hη.mul_pow z).contDiff m) N⁻¹) x, div_eq_inv_mul,
    ← mul_assoc, zpow_sub₀ hN, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- Remainder rescaling identity (equations `(264)`–`(265)` of `QFT1PRDv1revised.tex`)
for $N > 0$:
$$(-1)^{m+1} \int_0^\infty \frac{\tilde{B}_m(x)}{m!} \frac{d^m}{dx^m}[x^z \eta(x/N)]\,dx
= (-1)^{m+1} N^{z+1-m}
\int_0^\infty \frac{\tilde{B}_m(Ny)}{m!} \frac{d^m}{dy^m}[y^z \eta(y)]\,dy.$$ -/
theorem eulerMaclaurin_monomial_remainder_eq (z m : ℕ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {N : ℝ} (hN : 0 < N) :
    ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
      ∫ x in Ioi (0 : ℝ),
        Asymptotics.periodicBernoulli m x * iteratedDeriv m (fun t : ℝ ↦ t ^ z * η (t / N)) x =
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * N ^ ((z : ℤ) + 1 - m) *
        ∫ y in Ioi (0 : ℝ),
          Asymptotics.periodicBernoulli m (N * y) *
            iteratedDeriv m (fun t : ℝ ↦ t ^ z * η t) y := by
  let φ : ℝ → ℝ := fun t ↦ t ^ z * η t
  have hcongr :
      (∫ x in Ioi (0 : ℝ),
        Asymptotics.periodicBernoulli m x * iteratedDeriv m (fun t : ℝ ↦ t ^ z * η (t / N)) x) =
      N ^ ((z : ℤ) - m) *
        ∫ x in Ioi (0 : ℝ),
          Asymptotics.periodicBernoulli m (N * (N⁻¹ * x)) * iteratedDeriv m φ (N⁻¹ * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [iteratedDeriv_scaled_monomial z m hη hN.ne' x, div_eq_inv_mul,
      mul_inv_cancel_left₀ hN.ne']; ring
  have hsub := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y) 0 (inv_pos.mpr hN)
  rw [mul_zero, inv_inv, smul_eq_mul] at hsub
  rw [hcongr, hsub, ← mul_assoc, mul_assoc ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)),
    ← mul_assoc (N ^ ((z : ℤ) - m)),
    show N ^ ((z : ℤ) - m) * N = N ^ ((z : ℤ) + 1 - m) by
      rw [show (z : ℤ) + 1 - m = (z : ℤ) - m + 1 by ring, zpow_add_one₀ hN.ne'], mul_assoc]

/-- Asymptotic remainder estimate $R_m = \mathcal{O}(1/N)$ for $m \ge z + 2$ (Section 2.2,
footnote at line 267). -/
theorem eulerMaclaurin_monomial_remainder_isBigO (z : ℕ) {m : ℕ} (hm : z + 2 ≤ m)
    {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    (fun N : ℝ ↦ ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
      ∫ x in Ioi (0 : ℝ),
        Asymptotics.periodicBernoulli m x * iteratedDeriv m (fun t : ℝ ↦ t ^ z * η (t / N)) x)
      =O[atTop] (fun N ↦ N⁻¹) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ z * η t
  have hφ : IsHalfLineSchwartz φ := hη.mul_pow z
  have hint_φ : IntegrableOn (iteratedDeriv m φ) (Ioi (0 : ℝ)) := by
    simpa using hφ.integrableOn_pow_mul_iteratedDeriv 0 m
  let B : ℝ := (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ)) *
    ∫ y in Ioi (0 : ℝ), |iteratedDeriv m φ y|
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hN_pos : 0 < N := by linarith
  rw [eulerMaclaurin_monomial_remainder_eq z m hη hN_pos]
  have hmeas : AEStronglyMeasurable
      (fun y ↦ Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((Asymptotics.measurable_periodicBernoulli m).comp (measurable_const.mul measurable_id)).mul
      ((hφ.contDiff m).continuous_iteratedDeriv m le_rfl).measurable).aestronglyMeasurable
  have hint_N : IntegrableOn
      (fun y ↦ Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y) (Ioi (0 : ℝ)) := by
    refine (hint_φ.norm.const_mul (Asymptotics.bernoulliPolyBound m)).mono' hmeas ?_
    filter_upwards with y; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m (N * y)) (abs_nonneg _)
  have hint_bound :
      |∫ y in Ioi (0 : ℝ), Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y| ≤
        Asymptotics.bernoulliPolyBound m * ∫ y in Ioi (0 : ℝ), |iteratedDeriv m φ y| := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun y ↦ Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y)
    have h2 : (∫ y in Ioi (0 : ℝ),
        |Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y|) ≤
        ∫ y in Ioi (0 : ℝ), Asymptotics.bernoulliPolyBound m * |iteratedDeriv m φ y| :=
      setIntegral_mono_on hint_N.norm (hint_φ.norm.const_mul _) measurableSet_Ioi fun y _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right
          (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m (N * y)) (abs_nonneg _)
    rw [integral_const_mul] at h2
    exact le_trans (by simpa only [Real.norm_eq_abs] using h1) h2
  have hpow_le : N ^ ((z : ℤ) + 1 - m) ≤ N⁻¹ := by
    rw [← zpow_neg_one N]; exact zpow_le_zpow_right₀ hN (by omega)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_pos hfact_pos, abs_of_pos (zpow_pos hN_pos _),
    abs_of_pos (inv_pos.mpr hN_pos)]
  calc (1 / (m.factorial : ℝ)) * N ^ ((z : ℤ) + 1 - m) *
        |∫ y in Ioi (0 : ℝ), Asymptotics.periodicBernoulli m (N * y) * iteratedDeriv m φ y|
      ≤ (1 / (m.factorial : ℝ)) * N⁻¹ *
          (Asymptotics.bernoulliPolyBound m * ∫ y in Ioi (0 : ℝ), |iteratedDeriv m φ y|) := by
        gcongr
    _ = B * N⁻¹ := by simp only [B]; ring

private lemma iteratedDeriv_pow_at_zero (z i : ℕ) :
    iteratedDeriv i (fun y : ℝ ↦ y ^ z) 0 =
      (Nat.descFactorial z i : ℝ) * (0 : ℝ) ^ (z - i) := by
  have hfun : ∀ x : ℝ, iteratedDeriv i (fun y : ℝ ↦ y ^ z) x =
      (Nat.descFactorial z i : ℝ) * x ^ (z - i) := by
    induction i with
    | zero => intro x; simp
    | succ r ihr =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv r (fun y : ℝ ↦ y ^ z) =
        fun y : ℝ ↦ (Nat.descFactorial z r : ℝ) * y ^ (z - r) from funext ihr]
      have hd : HasDerivAt (fun y : ℝ ↦ (Nat.descFactorial z r : ℝ) * y ^ (z - r))
          ((Nat.descFactorial z r : ℝ) * ((z - r : ℕ) : ℝ) * x ^ (z - r - 1)) x := by
        convert ((hasDerivAt_pow (z - r) x).const_mul (Nat.descFactorial z r : ℝ)) using 1; ring
      rw [hd.deriv, Nat.descFactorial_succ]
      push_cast; rw [show z - (r + 1) = z - r - 1 by omega]; ring
  exact hfun 0

private lemma iteratedDeriv_pow_mul_zero (z j : ℕ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    iteratedDeriv j (fun y : ℝ ↦ y ^ z * η y) 0 =
      if j < z then 0 else
        (j.choose z : ℝ) * (z.factorial : ℝ) * iteratedDeriv (j - z) η 0 := by
  have hpow_cd : ContDiffAt ℝ j (fun y : ℝ ↦ y ^ z) 0 := by
    simpa only [id_eq] using (contDiff_id.pow z).contDiffAt
  change iteratedDeriv j ((fun y : ℝ ↦ y ^ z) * η) 0 = _
  rw [iteratedDeriv_mul hpow_cd (hη.contDiff j).contDiffAt]
  have hterm : ∀ i : ℕ,
      (j.choose i : ℝ) * iteratedDeriv i (fun y : ℝ ↦ y ^ z) 0 * iteratedDeriv (j - i) η 0 =
        if i = z then (j.choose z : ℝ) * (z.factorial : ℝ) * iteratedDeriv (j - z) η 0
        else 0 := by
    intro i; rw [iteratedDeriv_pow_at_zero]
    split_ifs with hiz
    · subst hiz; simp [Nat.descFactorial_self]
    · by_cases hi_lt : i < z
      · simp [zero_pow (by omega : z - i ≠ 0)]
      · simp [Nat.descFactorial_of_lt (by omega : z < i)]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hjz : j < z
  · simp [hjz, show ¬ z < j + 1 by omega]
  · simp [hjz, show z < j + 1 by omega]

private lemma riemannZeta_neg_nat_re_eq (z : ℕ) :
    (riemannZeta (-(z : ℂ))).re = -(bernoulli' (z + 1) : ℝ) / ((z : ℝ) + 1) := by
  rw [riemannZeta_neg_nat_eq_bernoulli' z]
  have hcast :
      (-(bernoulli' (z + 1) : ℂ) / ((z : ℂ) + 1)) =
        ((-(bernoulli' (z + 1) : ℝ) / ((z : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

private lemma mellinMoment_scaled_div (z : ℕ) (η : ℝ → ℝ) {N : ℝ} (hN : 0 < N) :
    (∫ x in Ioi (0 : ℝ), x ^ z * η (x / N)) = mellinMoment z η * N ^ (z + 1) := by
  rw [show (fun x : ℝ ↦ x ^ z * η (x / N)) = fun x : ℝ ↦ x ^ z * η (N⁻¹ * x) from by
    ext x; rw [div_eq_inv_mul]]
  change mellinMoment z (fun x ↦ η (N⁻¹ * x)) = mellinMoment z η * N ^ (z + 1)
  rw [mellinMoment_scale' z η (inv_pos.mpr hN), inv_pow, div_inv_eq_mul]

private lemma smoothed_monomial_bdry_sum (z : ℕ) {η : ℝ → ℝ} (hη : IsRegulator η)
    {N : ℝ} (hN : 0 < N) :
    0 ^ z * η (0 / N) / 2 +
        ∑ k ∈ Finset.Icc 2 (z + 2),
          ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
            iteratedDeriv (k - 1) (fun t : ℝ ↦ t ^ z * η (t / N)) 0 =
      -(riemannZeta (-(z : ℂ))).re +
        ((bernoulli' (z + 2) : ℝ) / ((z + 2 : ℕ) : ℝ)) * deriv η 0 * N⁻¹ := by
  have hderiv : ∀ k ∈ Finset.Icc 2 (z + 2),
      iteratedDeriv (k - 1) (fun t : ℝ ↦ t ^ z * η (t / N)) 0 =
        if k < z + 1 then 0 else
          if k = z + 1 then (z.factorial : ℝ)
          else ((z + 1).factorial : ℝ) * deriv η 0 * N⁻¹ := by
    intro k hk; have hk_mem := Finset.mem_Icc.mp hk
    rw [iteratedDeriv_scaled_monomial z (k - 1) hη.isHalfLineSchwartz hN.ne' 0, zero_div,
      iteratedDeriv_pow_mul_zero z (k - 1) hη.isHalfLineSchwartz]
    by_cases hkz1 : k < z + 1
    · simp [hkz1, show k - 1 < z by omega]
    · by_cases hkeq : k = z + 1
      · subst hkeq; simp [hη.eval_zero]
      · have hkz2 : k = z + 2 := by omega
        subst hkz2
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), show z + 2 - 1 - z = 1 by omega,
          show z + 2 - 1 = z + 1 by omega, Nat.choose_succ_self_right, iteratedDeriv_one,
          show (z : ℤ) - ↑(z + 1) = (-1 : ℤ) by push_cast; ring, zpow_neg_one,
          Nat.factorial_succ z]
        push_cast; ring
  rw [Finset.sum_congr rfl fun k hk ↦ congrArg _ (hderiv k hk)]
  rcases z with _ | z
  · have hz0_re : (riemannZeta (0 : ℂ)).re = -1 / 2 := by
      have h := riemannZeta_neg_nat_re_eq 0
      rw [Nat.cast_zero, neg_zero, bernoulli'_one] at h; linarith
    rw [Nat.cast_zero, neg_zero, hz0_re, zero_div, hη.eval_zero]; simp; ring
  · rw [zero_pow (Nat.succ_ne_zero z), zero_mul, zero_div, zero_add]
    have hIcc_ins : Finset.Icc 2 (z + 3) =
        insert (z + 3) (insert (z + 2) (Finset.Icc 2 (z + 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show z + 1 + 2 = z + 3 by omega, hIcc_ins, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    have hzero_sum : (∑ k ∈ Finset.Icc 2 (z + 1),
        ((bernoulli' k : ℝ) / (k.factorial : ℝ)) *
          (if k < z + 2 then (0 : ℝ) else
            if k = z + 2 then ((z + 1).factorial : ℝ)
            else ((z + 2).factorial : ℝ) * deriv η 0 * N⁻¹)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((Finset.mem_Icc.mp hk).2) (by omega)), mul_zero]
    rw [show z + 1 + 1 = z + 2 by omega, hzero_sum, add_zero,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      riemannZeta_neg_nat_re_eq (z + 1),
      show ((z + 1 : ℕ) : ℝ) + 1 = ((z + 2 : ℕ) : ℝ) by push_cast; ring,
      Nat.factorial_succ (z + 2), Nat.cast_mul, Nat.factorial_succ (z + 1), Nat.cast_mul]
    have hnz1 : ((z + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnz2 : ((z + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnz3 : ((z + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp; ring

/-- Smoothed monomial asymptotics `\eqref{EM2}` (equation `(260)` for $f(n) = n^z$):
$$\sum_{n=1}^\infty n^z \eta(n/N) =
C_z[\eta] N^{z+1} + \mathrm{Re}\,\zeta(-z) + \mathcal{O}(1/N).$$ -/
theorem smoothed_monomial_asymptotics (z : ℕ) {η : ℝ → ℝ} (hη : IsRegulator η) :
    (fun N : ℝ ↦ (∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N)) -
      (mellinMoment z η * N ^ (z + 1) + (riemannZeta (-(z : ℂ))).re)) =O[atTop]
      (fun N ↦ N⁻¹) := by
  have hrem := eulerMaclaurin_monomial_remainder_isBigO z (le_refl (z + 2)) hη.isHalfLineSchwartz
  have hconst_bd :
      (fun N : ℝ ↦ -((bernoulli' (z + 2) : ℝ) / ((z + 2 : ℕ) : ℝ)) * deriv η 0 * N⁻¹) =O[atTop]
        (fun N ↦ N⁻¹) :=
    (isBigO_refl _ _).const_mul_left _
  refine (hconst_bd.add hrem).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hg_hs : IsHalfLineSchwartz (fun x : ℝ ↦ x ^ z * η (x / N)) := by
    rw [show (fun x : ℝ ↦ x ^ z * η (x / N)) = fun x : ℝ ↦ x ^ z * η (N⁻¹ * x) from by
      ext x; rw [div_eq_inv_mul]]
    exact (hη.isHalfLineSchwartz.scale (inv_pos.mpr hN)).mul_pow z
  have hEM := tsum_pnat_euler_maclaurin (by omega : 2 ≤ z + 2) hg_hs
  rw [show (∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N)) =
      ∑' n : ℕ+, (fun x : ℝ ↦ x ^ z * η (x / N)) (n : ℝ) from rfl,
    hEM, mellinMoment_scaled_div z η hN]
  linarith [smoothed_monomial_bdry_sum z hη hN]

/-- Smoothed linear asymptotics for $f(n) = n$ ($z = 1$):
$\sum_{n=1}^\infty n \eta(n/N) = C_1[\eta] N^2 - \frac{1}{12} + \mathcal{O}(1/N)$. -/
theorem smoothed_linear_asymptotics {η : ℝ → ℝ} (hη : IsRegulator η) :
    (fun N : ℝ ↦ (∑' n : ℕ+, (n : ℝ) * η ((n : ℝ) / N)) -
      (mellinMoment 1 η * N ^ 2 - 1 / 12)) =O[atTop] (fun N ↦ N⁻¹) := by
  have h1 := smoothed_monomial_asymptotics 1 hη
  have hz1 : (riemannZeta (-(1 : ℕ) : ℂ)).re = -1 / 12 := by
    rw [Nat.cast_one, riemannZeta_neg_one_eq]; norm_num
  rw [hz1] at h1
  simpa only [pow_one, Nat.reduceAdd, neg_div, ← sub_eq_add_neg] using h1

/-- Smoothed polynomial asymptotics `\eqref{EM2}` (equation `(260)` of `QFT1PRDv1revised.tex`)
for any polynomial $f(n) = \sum_{z=0}^s c_z n^z$:
$$\sum_{n=1}^\infty f(n) \eta(n/N) =
\sum_{z=0}^s c_z \left[ C_z[\eta] N^{z+1} + \mathrm{Re}\,\zeta(-z) \right] +
\mathcal{O}(1/N).$$ -/
theorem smoothed_poly_asymptotics (s : ℕ) (c : ℕ → ℝ) {η : ℝ → ℝ} (hη : IsRegulator η) :
    (fun N : ℝ ↦
      (∑' n : ℕ+, (∑ z ∈ Finset.range (s + 1), c z * (n : ℝ) ^ z) * η ((n : ℝ) / N)) -
        ∑ z ∈ Finset.range (s + 1),
          c z * (mellinMoment z η * N ^ (z + 1) + (riemannZeta (-(z : ℂ))).re)) =O[atTop]
      (fun N ↦ N⁻¹) := by
  have hsum :
      (∑ z ∈ Finset.range (s + 1), fun N : ℝ ↦ c z *
        ((∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N)) -
          (mellinMoment z η * N ^ (z + 1) + (riemannZeta (-(z : ℂ))).re))) =O[atTop]
        (fun N ↦ N⁻¹) :=
    IsBigO.sum fun z _ ↦ (smoothed_monomial_asymptotics z hη).const_mul_left (c z)
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hs : ∀ z ∈ Finset.range (s + 1),
      Summable (fun n : ℕ+ ↦ c z * ((n : ℝ) ^ z * η ((n : ℝ) / N))) := fun z _ ↦
    ((summable_pnat_of_isHalfLineSchwartz
      ((hη.isHalfLineSchwartz.scale (inv_pos.mpr hN)).mul_pow z)).mul_left (c z)).congr
      fun n ↦ by rw [div_eq_inv_mul]
  have heq : (fun n : ℕ+ ↦ (∑ z ∈ Finset.range (s + 1), c z * (n : ℝ) ^ z) * η ((n : ℝ) / N)) =
      fun n : ℕ+ ↦ ∑ z ∈ Finset.range (s + 1), c z * ((n : ℝ) ^ z * η ((n : ℝ) / N)) := by
    funext n; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [Finset.sum_apply, heq, Summable.tsum_finsetSum hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [tsum_mul_left]; ring

/-! ### 6. Ramanujan Cancellation and Enhanced Regulator Convergence -/

/-- Ramanujan cancellation identity (equation `(271)` of `QFT1PRDv1revised.tex`):
$$\lim_{N \to \infty} \left[ \sum_{n=1}^\infty n^z \eta(n/N) -
\int_0^\infty x^z \eta(x/N)\,dx \right] = \mathrm{Re}\,\zeta(-z).$$ -/
theorem ramanujan_cancellation_tendsto (z : ℕ) {η : ℝ → ℝ} (hη : IsRegulator η) :
    Tendsto (fun N : ℝ ↦
      (∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N)) - ∫ x in Ioi (0 : ℝ), x ^ z * η (x / N))
      atTop (𝓝 (riemannZeta (-(z : ℂ))).re) := by
  have hzero : Tendsto (fun N : ℝ ↦
      ((∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N)) -
        ∫ x in Ioi (0 : ℝ), x ^ z * η (x / N)) - (riemannZeta (-(z : ℂ))).re)
      atTop (𝓝 0) := by
    refine ((smoothed_monomial_asymptotics z hη).trans_tendsto tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [mellinMoment_scaled_div z η hN]; ring
  simpa only [sub_add_cancel, zero_add] using hzero.add_const (riemannZeta (-(z : ℂ))).re

/-- $\mathcal{O}(1/N)$ convergence rate for monomial sums under an enhanced regulator of
order $z$. -/
theorem smoothed_monomial_isBigO_of_isEnhancedOrder (z : ℕ) {η : ℝ → ℝ}
    (hη : IsEnhancedOrder z η) :
    (fun N : ℝ ↦
      (∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N)) - (riemannZeta (-(z : ℂ))).re) =O[atTop]
      (fun N ↦ N⁻¹) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedOrder_iff z η).mp hη
  simpa only [hm, zero_mul, zero_add] using smoothed_monomial_asymptotics z hreg

/-- Divergence-free convergence for an enhanced regulator of order $z$ (Section 2.2, line 284):
$\lim_{N \to \infty} \sum_{n=1}^\infty n^z \eta_{[z]}(n/N) = \mathrm{Re}\,\zeta(-z)$. -/
theorem tendsto_smoothed_monomial_of_isEnhancedOrder (z : ℕ) {η : ℝ → ℝ}
    (hη : IsEnhancedOrder z η) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (n : ℝ) ^ z * η ((n : ℝ) / N))
      atTop (𝓝 (riemannZeta (-(z : ℂ))).re) := by
  have hzero := (smoothed_monomial_isBigO_of_isEnhancedOrder z hη).trans_tendsto
    tendsto_inv_atTop_zero
  simpa only [sub_add_cancel, zero_add] using hzero.add_const (riemannZeta (-(z : ℂ))).re

/-- Divergence-free linear convergence for any enhanced regulator of order $1$:
$\lim_{N \to \infty} \sum_{n=1}^\infty n \eta_{[1]}(n/N) = -1/12$. -/
theorem tendsto_smoothed_linear_of_isEnhancedOrder {η : ℝ → ℝ} (hη : IsEnhancedOrder 1 η) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ+, (n : ℝ) * η ((n : ℝ) / N)) atTop (𝓝 (-1 / 12)) := by
  have hz1 : (riemannZeta (-(1 : ℕ) : ℂ)).re = -1 / 12 := by
    rw [Nat.cast_one, riemannZeta_neg_one_eq]; norm_num
  simpa only [pow_one, hz1] using tendsto_smoothed_monomial_of_isEnhancedOrder 1 hη

/-- Divergence-free convergence from $n = 0$ for an enhanced regulator of order $z$ when $z \ge 1$
(Section 2.2, line 284). -/
theorem tendsto_smoothed_monomial_nat_of_isEnhancedOrder {z : ℕ} (hz : 1 ≤ z) {η : ℝ → ℝ}
    (hη : IsEnhancedOrder z η) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ z * η ((n : ℝ) / N))
      atTop (𝓝 (riemannZeta (-(z : ℂ))).re) := by
  obtain ⟨hreg, _⟩ := (isEnhancedOrder_iff z η).mp hη
  refine (tendsto_smoothed_monomial_of_isEnhancedOrder z hη).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hpnat : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ z * η ((n : ℝ) / N)) :=
    (summable_pnat_of_isHalfLineSchwartz
      ((hreg.isHalfLineSchwartz.scale (inv_pos.mpr hN)).mul_pow z)).congr
      fun n ↦ by simp [div_eq_inv_mul]
  have hnat_succ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ z * η (((k + 1 : ℕ) : ℝ) / N)) :=
    (Equiv.pnatEquivNat.symm.summable_iff
      (f := fun n : ℕ+ ↦ (n : ℝ) ^ z * η ((n : ℝ) / N))).mpr hpnat
  rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hnat_succ)]
  simp only [Nat.cast_zero, zero_pow (by omega : z ≠ 0), zero_mul, zero_add]
  exact (Equiv.pnatEquivNat.symm.tsum_eq
    (f := fun n : ℕ+ ↦ (n : ℝ) ^ z * η ((n : ℝ) / N))).symm

/-- Divergence-free polynomial convergence for an enhanced regulator of order $[0, s]$
(Section 2.2, line 323):
$\lim_{N \to \infty} \sum_{n=1}^\infty \left(\sum_{z=0}^s c_z n^z\right) \eta_{[0, s]}(n/N)
= \sum_{z=0}^s c_z \mathrm{Re}\,\zeta(-z)$. -/
theorem tendsto_smoothed_poly_of_isEnhancedRange (s : ℕ) (c : ℕ → ℝ) {η : ℝ → ℝ}
    (hη : IsEnhancedRange 0 s η) :
    Tendsto (fun N : ℝ ↦
      ∑' n : ℕ+, (∑ z ∈ Finset.range (s + 1), c z * (n : ℝ) ^ z) * η ((n : ℝ) / N))
      atTop (𝓝 (∑ z ∈ Finset.range (s + 1), c z * (riemannZeta (-(z : ℂ))).re)) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedRange_iff 0 s η).mp hη
  have hzero : Tendsto (fun N : ℝ ↦
      (∑' n : ℕ+, (∑ z ∈ Finset.range (s + 1), c z * (n : ℝ) ^ z) * η ((n : ℝ) / N)) -
        ∑ z ∈ Finset.range (s + 1), c z * (riemannZeta (-(z : ℂ))).re)
      atTop (𝓝 0) := by
    refine ((smoothed_poly_asymptotics s c hreg).trans_tendsto tendsto_inv_atTop_zero).congr
      fun N ↦ ?_
    rw [show (∑ z ∈ Finset.range (s + 1),
        c z * (mellinMoment z η * N ^ (z + 1) + (riemannZeta (-(z : ℂ))).re)) =
        ∑ z ∈ Finset.range (s + 1), c z * (riemannZeta (-(z : ℂ))).re from
      Finset.sum_congr rfl fun z hz ↦ by
        rw [hm z (Finset.mem_Icc.mpr ⟨Nat.zero_le z,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)⟩), zero_mul, zero_add]]
  simpa only [sub_add_cancel, zero_add] using
    hzero.add_const (∑ z ∈ Finset.range (s + 1), c z * (riemannZeta (-(z : ℂ))).re)

/-- Divergence-free convergence of $\sum_{n=1}^\infty (n^{z-1} + n^z) \eta_{[0, z]}(n/N)$ to
$\mathrm{Re}\,\zeta(1-z) + \mathrm{Re}\,\zeta(-z)$ for $z \ge 1$ (Section 2.2, line 323). -/
theorem tendsto_smoothed_two_pows_of_isEnhancedRange {z : ℕ} (hz : 1 ≤ z) {η : ℝ → ℝ}
    (hη : IsEnhancedRange 0 z η) :
    Tendsto (fun N : ℝ ↦
      ∑' n : ℕ+, ((n : ℝ) ^ (z - 1) + (n : ℝ) ^ z) * η ((n : ℝ) / N))
      atTop (𝓝 ((riemannZeta (1 - (z : ℂ))).re + (riemannZeta (-(z : ℂ))).re)) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedRange_iff 0 z η).mp hη
  have h1 : IsEnhancedOrder (z - 1) η := (isEnhancedOrder_iff (z - 1) η).mpr
    ⟨hreg, hm (z - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  have h2 : IsEnhancedOrder z η :=
    (isEnhancedOrder_iff z η).mpr ⟨hreg, hm z (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
  have hcast : (1 - (z : ℂ)) = -((z - 1 : ℕ) : ℂ) := by
    rcases z with _ | z
    · omega
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  rw [hcast]
  refine ((tendsto_smoothed_monomial_of_isEnhancedOrder (z - 1) h1).add
    (tendsto_smoothed_monomial_of_isEnhancedOrder z h2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hs : ∀ k : ℕ, Summable (fun n : ℕ+ ↦ (n : ℝ) ^ k * η ((n : ℝ) / N)) := fun k ↦
    (summable_pnat_of_isHalfLineSchwartz
      ((hreg.isHalfLineSchwartz.scale (inv_pos.mpr hN)).mul_pow k)).congr
      fun n ↦ by simp [div_eq_inv_mul]
  rw [← (hs (z - 1)).tsum_add (hs z)]; exact tsum_congr fun n ↦ by ring

end Papers.arxiv_2401_10981
