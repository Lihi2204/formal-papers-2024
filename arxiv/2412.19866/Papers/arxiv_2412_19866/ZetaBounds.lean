module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Dirichlet

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Compactness.Compact

/-!
# Analytic Bounds for the Riemann Zeta Function on the Critical Line

This auxiliary module provides the self-contained complex-analytic estimates on the Riemann zeta
function needed to establish the super-logarithmic Prime Number Theorem error bound
$\psi(x) - x = O(x / (\log x)^M)$ (and hence Proposition 1.2 of Glenn Bruda, `arXiv:2412.19866`)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Euler–Maclaurin continuation** (`norm_riemannZeta_le_em`): an explicit bound on
  $\|\zeta(s)\|$ for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0, s \ne 1$, obtained via
  analytic continuation of the entire remainder terms
  $h_n(s) = n^{1-s} - (n+1)^{1-s} - (s-1)(n+1)^{-s}$.
- **Cauchy derivative estimates** on $\mathrm{Re}(s) = 1$:
  $\|\zeta^{(m)}(1 + it)\| \le m!\, 21 \cdot 2^m (\log(|t| + 3))^{m+1}$ for $|t| \ge 3$.
- **Mertens–Titchmarsh lower bound** (`norm_riemannZeta_line_ge`): combining the
  $3\text{--}4\text{--}1$ trigonometric inequality (`norm_LFunction_product_ge_one`) with the mean
  value theorem yields $\|\zeta(1 + it)\| \ge c\, (\log(|t| + 3))^{-7}$ for $|t| \ge 3$.
- **Regularized logarithmic derivative**
  `zetaLogDerivReg s = -deriv riemannZeta₁ s / riemannZeta₁ s`:
  equals $L(\Lambda, s) - (s - 1)^{-1}$ for $\mathrm{Re}(s) > 1$, is holomorphic on a neighborhood
  of $\{\mathrm{Re}(s) \ge 1\}$, is $C^\infty$ along the vertical line $1 + it$, and satisfies
  polylogarithmic bounds on all its derivatives (`exists_bound_iteratedDeriv_zetaLogDerivReg_line`).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2412_19866

/-! ### Elementary Numerical Helpers -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma one_lt_log_abs_add_three (t : ℝ) : (1 : ℝ) < Real.log (|t| + 3) := by
  refine lt_of_lt_of_le one_lt_log_three ?_
  exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])

private lemma exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

/-! ### Euler–Maclaurin Continuation of `riemannZeta₁` on `0 < s.re` -/

private noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  (n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s) - (s - 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)

private lemma differentiable_const_nat_cpow {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) := by
  intro s
  have hre : 0 < ((n : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact Nat.cast_pos.mpr (by omega)
  exact (differentiableAt_const (n : ℂ)).cpow differentiableAt_id (Or.inl hre)

private lemma differentiable_emTerm {n : ℕ} (hn : 1 ≤ n) : Differentiable ℂ (emTerm n) := by
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) ^ (1 - s)) :=
    (differentiable_const_nat_cpow hn).comp ((differentiable_const 1).sub differentiable_id)
  have h2 : Differentiable ℂ (fun s : ℂ ↦ ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
    (differentiable_const_nat_cpow (by omega)).comp ((differentiable_const 1).sub differentiable_id)
  have h3 : Differentiable ℂ (fun s : ℂ ↦ (s - 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_id.sub (differentiable_const 1)).mul
      ((differentiable_const_nat_cpow (by omega)).comp differentiable_id.neg)
  exact (h1.sub h2).sub h3

private lemma emTerm_eq_mul_integral {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    emTerm n s = (s - 1) * s *
      ∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp [emTerm]
  by_cases hs1 : s = 1
  · subst hs1
    simp [emTerm]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le hle, Set.mem_Icc]
    intro h
    linarith
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (fun t : ℝ ↦ (t : ℂ) ^ (-s) - (n : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      have h1 : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ ht_ne]
      congr 1
      ring
    push_cast
    rw [sub_mul, hpow]
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (n : ℝ)
      ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
    exact ((Complex.continuousAt_ofReal_cpow_const t (-s)
      (Or.inr ht_pos.ne')).continuousWithinAt)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (n : ℂ) * (t : ℂ) ^ (-(s + 1))) volume (n : ℝ)
      ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
    exact continuousWithinAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
        (Or.inr ht_pos.ne')).continuousWithinAt)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have hI1 : (∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ (-s)) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by
    have hne : -s ≠ (-1 : ℂ) := by
      intro h
      apply hs1
      linear_combination -h
    have h := integral_cpow (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (r := -s)
      (Or.inr ⟨hne, h0_notin⟩)
    rw [h]
    have hexp : -s + 1 = 1 - s := by ring
    rw [hexp]
    norm_cast
  have hI2 : (∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1))) =
      (((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s)) / (-s) := by
    have hne : -(s + 1) ≠ (-1 : ℂ) := by
      intro h
      apply hs0
      linear_combination -h
    have h := integral_cpow (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (r := -(s + 1))
      (Or.inr ⟨hne, h0_notin⟩)
    rw [h]
    have hexp : -(s + 1) + 1 = -s := by ring
    rw [hexp]
    norm_cast
  rw [hI1, hI2]
  have hpow_n : (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 - s) := by
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 : ℂ) * (n : ℂ) ^ (-s) := by
      rw [Complex.cpow_one]
    rw [h1, ← Complex.cpow_add _ _ hne, sub_eq_add_neg]
  have hpow_n1 : ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) = ((n + 1 : ℕ) : ℂ) ^ (1 - s) := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) =
        ((n + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [Complex.cpow_one]
    rw [h1, ← Complex.cpow_add _ _ hne, sub_eq_add_neg]
  have hs1_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hneg_s_ne : -s ≠ 0 := neg_ne_zero.mpr hs0
  unfold emTerm
  have hnat : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  field_simp [hs1_ne, hneg_s_ne]
  rw [← hpow_n, ← hpow_n1, hnat]
  ring

private lemma norm_emTerm_le_of_le_re {n : ℕ} (hn : 1 ≤ n) {s : ℂ} {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hs : σ₀ ≤ s.re) :
    ‖emTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ *
      (((n : ℝ) ^ (-σ₀) - ((n + 1 : ℕ) : ℝ) ^ (-σ₀)) / σ₀) := by
  rw [emTerm_eq_mul_integral hn s, norm_mul, norm_mul]
  gcongr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le hle, Set.mem_Icc]
    intro h
    linarith
  have hstep1 : ‖∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ‖((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have hstep2 : (∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ‖((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖) ≤
      ∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(σ₀ + 1)) := by
    refine intervalIntegral.integral_mono_on hle ?_ ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.norm ?_
      intro t ht
      rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
      have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
      have h1 : ContinuousWithinAt (fun x : ℝ ↦ ((x - n : ℝ) : ℂ))
          (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t :=
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousWithinAt
      exact h1.mul ((Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
        (Or.inr ht_pos.ne')).continuousWithinAt)
    · refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hle, Set.mem_Icc] at ht
      have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hn_pos ht.1
      exact (Real.continuousAt_rpow_const t (-(σ₀ + 1)) (Or.inl ht_pos.ne')).continuousWithinAt
    · intro t ht
      have ht1 : (1 : ℝ) ≤ t := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [ht.1]
      have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
      have htn0 : 0 ≤ t - n := by linarith [ht.1]
      have htn1 : t - n ≤ 1 := by
        have h2 : t ≤ (n : ℝ) + 1 := by exact_mod_cast ht.2
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htn0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-(s + 1)).re = -(s.re + 1) := by simp
      rw [hre]
      calc (t - n) * t ^ (-(s.re + 1))
          ≤ 1 * t ^ (-(s.re + 1)) := by
            gcongr
        _ = t ^ (-(s.re + 1)) := one_mul _
        _ ≤ t ^ (-(σ₀ + 1)) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hstep3 : (∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(σ₀ + 1))) =
      ((n : ℝ) ^ (-σ₀) - ((n + 1 : ℕ) : ℝ) ^ (-σ₀)) / σ₀ := by
    have hne : -(σ₀ + 1) ≠ (-1 : ℝ) := by linarith
    rw [integral_rpow (Or.inr ⟨hne, h0_notin⟩)]
    have h1 : -(σ₀ + 1) + 1 = -σ₀ := by ring
    rw [h1]
    field_simp [hσ₀.ne']
    ring
  linarith

private lemma hasSum_telescoping_rpow (N : ℕ) (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun k : ℕ ↦
        (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + k + 1 : ℕ) : ℝ) ^ (-σ)) / σ)
      ((N : ℝ) ^ (-σ) / σ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ,
        ∑ k ∈ Finset.range M,
          (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + k + 1 : ℕ) : ℝ) ^ (-σ)) / σ =
        ((N : ℝ) ^ (-σ) - ((N + M : ℕ) : ℝ) ^ (-σ)) / σ := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : ((N + (M + 1) : ℕ) : ℝ) = ((N + M + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        ring
    simp_rw [hsum]
    have htend : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun M ↦ Nat.le_add_left M N) tendsto_id)
      exact (tendsto_rpow_neg_atTop hσ).comp hcast
    have hlim := ((tendsto_const_nhds (x := (N : ℝ) ^ (-σ))).sub htend).div_const σ
    simpa only [sub_zero] using hlim
  · intro k
    refine div_nonneg (sub_nonneg.mpr ?_) hσ.le
    have hpos : (0 : ℝ) < (N + k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + k)
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)

private lemma summable_emTerm (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦ emTerm (N + k) s) := by
  have htel := (hasSum_telescoping_rpow N hN hs).summable.mul_left (‖s - 1‖ * ‖s‖)
  refine Summable.of_norm_bounded htel fun k ↦ ?_
  exact norm_emTerm_le_of_le_re (by omega) hs le_rfl

private lemma norm_tsum_emTerm_le (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∑' k : ℕ, emTerm (N + k) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
  have htel := (hasSum_telescoping_rpow N hN hs).mul_left (‖s - 1‖ * ‖s‖)
  have hbd : ∀ k : ℕ, ‖emTerm (N + k) s‖ ≤
      ‖s - 1‖ * ‖s‖ * ((((N + k : ℕ) : ℝ) ^ (-s.re) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
    fun k ↦ norm_emTerm_le_of_le_re (by omega) hs le_rfl
  calc ‖∑' k : ℕ, emTerm (N + k) s‖
      ≤ ∑' k : ℕ, ‖emTerm (N + k) s‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd htel.summable)
    _ ≤ ∑' k : ℕ, ‖s - 1‖ * ‖s‖ *
          ((((N + k : ℕ) : ℝ) ^ (-s.re) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
        Summable.tsum_le_tsum hbd
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd htel.summable) htel.summable
    _ = ‖s - 1‖ * ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := htel.tsum_eq

private lemma differentiableOn_emTail (N : ℕ) (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : ℕ, emTerm (N + k) s) {s : ℂ | 0 < s.re} := by
  intro z hz
  have hzr : 0 < z.re := hz
  set r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hzr
  have hzr_eq : z.re = 2 * r := by dsimp only [r]; ring
  set M : ℝ := (‖z‖ + r + 1) * (‖z‖ + r)
  have htel : Summable (fun k : ℕ ↦
      M * ((((N + k : ℕ) : ℝ) ^ (-r) - ((N + k + 1 : ℕ) : ℝ) ^ (-r)) / r)) :=
    (hasSum_telescoping_rpow N hN hr).summable.mul_left M
  have hdiff_ball : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : ℕ, emTerm (N + k) s) (ball z r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm htel
      (fun k ↦ (differentiable_emTerm (by omega)).differentiableOn) isOpen_ball ?_
    intro k w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : r ≤ w.re := by
      have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      have h2 := (abs_le.mp (le_trans h1 hw.le)).1
      linarith
    have hw_norm : ‖w‖ ≤ ‖z‖ + r := by
      calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + r := by linarith
    have hw1_norm : ‖w - 1‖ ≤ ‖z‖ + r + 1 := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ + 1 := by simp
        _ ≤ ‖z‖ + r + 1 := by linarith
    have hmul : ‖w - 1‖ * ‖w‖ ≤ M := by
      refine mul_le_mul hw1_norm hw_norm (norm_nonneg _) ?_
      positivity
    have hterm_nonneg :
        0 ≤ (((N + k : ℕ) : ℝ) ^ (-r) - ((N + k + 1 : ℕ) : ℝ) ^ (-r)) / r := by
      refine div_nonneg (sub_nonneg.mpr ?_) hr.le
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.le_succ (N + k)) (by linarith)
    exact (norm_emTerm_le_of_le_re (by omega) hr hw_re).trans
      (mul_le_mul_of_nonneg_right hmul hterm_nonneg)
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    |>.differentiableWithinAt

private lemma riemannZeta₁_eq_em_of_one_lt_re (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₁ s = (s - 1) * (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) - ∑' k : ℕ, emTerm (N + k) s := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hpart : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, emTerm (N + k) s =
        (N : ℂ) ^ (1 - s) - ((N + M : ℕ) : ℂ) ^ (1 - s) -
          (s - 1) * ∑ k ∈ Finset.range M, ((N + k + 1 : ℕ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      unfold emTerm
      have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hcast]
      ring
  have hsum_em : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, emTerm (N + k) s) atTop
      (𝓝 (∑' k : ℕ, emTerm (N + k) s)) :=
    (summable_emTerm N hN hs0).hasSum.tendsto_sum_nat
  have hpow_zero : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ, ‖((N + M : ℕ) : ℂ) ^ (1 - s)‖ =
        ((N + M : ℕ) : ℝ) ^ (-(s.re - 1)) := by
      intro M
      have hpos : (0 : ℝ) < (N + M : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      congr 1
      simp
    simp_rw [hnorm]
    have hcast : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun M ↦ Nat.le_add_left M N) tendsto_id)
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp hcast
  have hzeta_sum : HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hfun : (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) ^ (-s)) =
        (fun j : ℕ ↦ 1 / ((j : ℂ) + 1) ^ s) := by
      ext j
      rw [Complex.cpow_neg, one_div]
      push_cast
      rfl
    rw [hfun]
    have hsumm : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + 1) ^ s) := by
      have h1 := Complex.summable_one_div_nat_cpow.mpr hs
      have h2 := (summable_nat_add_iff 1).mpr h1
      simpa only [Nat.cast_add, Nat.cast_one] using h2
    exact hsumm.hasSum
  have htail_tend : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ((N + k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s - ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s))) := by
    have hfull : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (N + M), ((j + 1 : ℕ) : ℂ) ^ (-s))
        atTop (𝓝 (riemannZeta s)) :=
      hzeta_sum.tendsto_sum_nat.comp
        (tendsto_atTop_mono (fun M ↦ Nat.le_add_left M N) tendsto_id)
    have hprefix : ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℂ) ^ (-s) =
        ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rfl
    have hsplit : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, ((N + k + 1 : ℕ) : ℂ) ^ (-s) =
          (∑ j ∈ Finset.range (N + M), ((j + 1 : ℕ) : ℂ) ^ (-s)) -
            ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s) := by
      intro M
      rw [Finset.sum_range_add, hprefix]
      ring
    simp_rw [hsplit]
    exact hfull.sub tendsto_const_nhds
  have hlim_rhs : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, emTerm (N + k) s) atTop
      (𝓝 ((N : ℂ) ^ (1 - s) - 0 -
        (s - 1) * (riemannZeta s - ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)))) := by
    simp_rw [hpart]
    exact (tendsto_const_nhds.sub hpow_zero).sub (tendsto_const_nhds.mul htail_tend)
  have heq_tsum := tendsto_nhds_unique hsum_em hlim_rhs
  have hzeta1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]
  rw [hzeta1]
  linear_combination heq_tsum

private lemma riemannZeta₁_eq_em (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = (s - 1) * (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) - ∑' k : ℕ, emTerm (N + k) s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy'
      · nlinarith [hx', hy']
    exact hconv.isPreconnected
  let rhs : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-z)) +
      (N : ℂ) ^ (1 - z) - ∑' k : ℕ, emTerm (N + k) z
  have hdiff_lhs : DifferentiableOn ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn
  have hdiff_rhs : DifferentiableOn ℂ rhs U := by
    have hsum : Differentiable ℂ (fun z : ℂ ↦ ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-z)) := by
      intro z
      refine DifferentiableAt.fun_sum fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact ((differentiable_const_nat_cpow hm1) (-z)).comp z differentiableAt_id.neg
    have h1 : Differentiable ℂ (fun z : ℂ ↦
        (z - 1) * (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z)) :=
      ((differentiable_id.sub (differentiable_const 1)).mul hsum).add
        ((differentiable_const_nat_cpow hN).comp ((differentiable_const 1).sub differentiable_id))
    exact h1.differentiableOn.sub (differentiableOn_emTail N hN)
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] rhs := by
    have hV_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2V : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hV_open.mem_nhds h2V] with z hz
    exact riemannZeta₁_eq_em_of_one_lt_re N hN hz
  have h2U : (2 : ℂ) ∈ U := by simp [U]
  exact (hdiff_lhs.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_rhs.analyticOnNhd hU_open) hU_preconn h2U hev hs

/-- **Euler–Maclaurin upper bound** on `‖riemannZeta s‖` for `0 < s.re`, `s ≠ 1`, and any
truncation parameter `N ≥ 1`. -/
theorem norm_riemannZeta_le_em (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤
      (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s.re)) +
      (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ +
      ‖s‖ * (N : ℝ) ^ (-s.re) / s.re := by
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hzeta_eq : riemannZeta s =
      (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) / (s - 1) -
      (∑' k : ℕ, emTerm (N + k) s) / (s - 1) := by
    have h1 := riemannZeta₁_eq_em N hN hs
    rw [riemannZeta_eq_inv_sub_mul hs1, h1]
    field_simp [hs1_ne]
  rw [hzeta_eq]
  have htri : ‖(∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)) +
        (N : ℂ) ^ (1 - s) / (s - 1) -
        (∑' k : ℕ, emTerm (N + k) s) / (s - 1)‖ ≤
      ‖∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)‖ +
      ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ +
      ‖(∑' k : ℕ, emTerm (N + k) s) / (s - 1)‖ := by
    calc ‖_‖ ≤ ‖(∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖ +
            ‖(∑' k : ℕ, emTerm (N + k) s) / (s - 1)‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hb1 : ‖∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)‖ ≤
      ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s.re) := by
    calc ‖∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-s)‖
        ≤ ∑ m ∈ Finset.Icc 1 N, ‖(m : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s.re) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
          simp
  have hb2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ = (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hb3 : ‖(∑' k : ℕ, emTerm (N + k) s) / (s - 1)‖ ≤ ‖s‖ * (N : ℝ) ^ (-s.re) / s.re := by
    rw [norm_div]
    have hnorm_pos : 0 < ‖s - 1‖ := norm_pos_iff.mpr hs1_ne
    have hbd := norm_tsum_emTerm_le N hN hs
    rw [div_le_iff₀ hnorm_pos]
    calc ‖∑' k : ℕ, emTerm (N + k) s‖
        ≤ ‖s - 1‖ * ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := hbd
      _ = ‖s‖ * (N : ℝ) ^ (-s.re) / s.re * ‖s - 1‖ := by ring
  linarith

/-! ### Upper Bounds on `riemannZeta` and Its Derivatives Near `Re(s) = 1` -/

private lemma norm_riemannZeta_le_on_ball {t : ℝ} (ht : 3 ≤ |t|) {z : ℂ}
    (hz : z ∈ closedBall (1 + (t : ℂ) * I) (1 / (2 * Real.log (|t| + 3)))) :
    ‖riemannZeta z‖ ≤ 21 * Real.log (|t| + 3) := by
  set L : ℝ := Real.log (|t| + 3)
  have hL : 1 < L := one_lt_log_abs_add_three t
  have hL_pos : 0 < L := lt_trans zero_lt_one hL
  set r : ℝ := 1 / (2 * L)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre_diff : |z.re - 1| ≤ r := by
    have h1 : |(z - (1 + (t : ℂ) * I)).re| ≤ ‖z - (1 + (t : ℂ) * I)‖ :=
      Complex.abs_re_le_norm _
    simpa using le_trans h1 hz
  have him_diff : |z.im - t| ≤ r := by
    have h1 : |(z - (1 + (t : ℂ) * I)).im| ≤ ‖z - (1 + (t : ℂ) * I)‖ :=
      Complex.abs_im_le_norm _
    simpa using le_trans h1 hz
  have hre_ge : 1 - r ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
  have hre_half : (1 : ℝ) / 2 ≤ z.re := by linarith
  have hre_pos : 0 < z.re := by linarith
  have him_ge : 2 ≤ |z.im| := by
    have h1 : |t| - |z.im| ≤ |z.im - t| := by
      have := abs_sub_abs_le_abs_sub t z.im
      rwa [abs_sub_comm] at this
    linarith
  have hz1_norm : 2 ≤ ‖z - 1‖ := by
    have h1 : |z.im| ≤ ‖z - 1‖ := by
      simpa using Complex.abs_im_le_norm (z - 1)
    linarith
  have hz1_ne : z ≠ 1 := by
    intro h
    rw [h] at hz1_norm
    simp at hz1_norm
    linarith
  have hz_norm : ‖z‖ ≤ 2 * |t| := by
    have h1 : ‖1 + (t : ℂ) * I‖ ≤ 1 + |t| := by
      calc ‖1 + (t : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 1 + |t| := by simp
    calc ‖z‖ = ‖(1 + (t : ℂ) * I) + (z - (1 + (t : ℂ) * I))‖ := by ring_nf
      _ ≤ ‖1 + (t : ℂ) * I‖ + ‖z - (1 + (t : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ (1 + |t|) + r := add_le_add h1 hz
      _ ≤ 2 * |t| := by linarith
  set N : ℕ := ⌊|t|⌋₊
  have hN_ge3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN_ge1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
  have hN_gt : |t| - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one |t|
    linarith
  have hN_half : |t| / 2 ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_rpow : (N : ℝ) ^ (1 - z.re) ≤ 2 := by
    by_cases h1 : 1 - z.re ≤ 0
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN_ge1) h1).trans
        (by norm_num)
    · have h1 := lt_of_not_ge h1
      rw [Real.rpow_def_of_pos hN_pos]
      have hlog_le : Real.log (N : ℝ) ≤ L :=
        Real.log_le_log hN_pos (by linarith)
      have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_ge1)
      have hexp_le : Real.log (N : ℝ) * (1 - z.re) ≤ 1 / 2 := by
        calc Real.log (N : ℝ) * (1 - z.re)
            ≤ L * r := mul_le_mul hlog_le (by linarith) h1.le hL_pos.le
          _ = 1 / 2 := by
              dsimp only [r]
              field_simp [hL_pos.ne']
      exact (Real.exp_le_exp.mpr hexp_le).trans exp_half_le_two
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-z.re) ≤ 4 * L := by
    have hterm : ∀ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-z.re) ≤ 2 * (m : ℝ)⁻¹ := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm_rpow : (m : ℝ) ^ (1 - z.re) ≤ 2 := by
        by_cases h1 : 1 - z.re ≤ 0
        · exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) h1).trans
            (by norm_num)
        · have h1 := lt_of_not_ge h1
          exact (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmN) h1.le).trans hN_rpow
      have hsplit : (m : ℝ) ^ (-z.re) = (m : ℝ) ^ (1 - z.re) * (m : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm_pos]
        congr 1
        ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hm_rpow (inv_nonneg.mpr hm_pos.le)
    have hharm : (∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
      have h1 := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at h1
      simpa [Rat.cast_sum] using h1
    have hlogN_le : Real.log (N : ℝ) ≤ L := Real.log_le_log hN_pos (by linarith)
    calc ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-z.re)
        ≤ ∑ m ∈ Finset.Icc 1 N, 2 * (m : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = 2 * ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 + Real.log (N : ℝ)) := by linarith
      _ ≤ 4 * L := by linarith
  have hmid_le : (N : ℝ) ^ (1 - z.re) / ‖z - 1‖ ≤ L := by
    have h1 : (N : ℝ) ^ (1 - z.re) / ‖z - 1‖ ≤ 2 / 2 :=
      div_le_div₀ (by norm_num) hN_rpow (by norm_num) hz1_norm
    linarith
  have htail_le : ‖z‖ * (N : ℝ) ^ (-z.re) / z.re ≤ 16 * L := by
    have hN_neg : (N : ℝ) ^ (-z.re) ≤ 4 / |t| := by
      have hsplit : (N : ℝ) ^ (-z.re) = (N : ℝ) ^ (1 - z.re) * (N : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
        congr 1
        ring
      rw [hsplit]
      have hinv : (N : ℝ)⁻¹ ≤ 2 / |t| := by
        rw [inv_eq_one_div, div_le_div_iff₀ hN_pos (by linarith)]
        linarith
      calc (N : ℝ) ^ (1 - z.re) * (N : ℝ)⁻¹
          ≤ 2 * (2 / |t|) := mul_le_mul hN_rpow hinv (inv_nonneg.mpr hN_pos.le) (by norm_num)
        _ = 4 / |t| := by ring
    have hnum : ‖z‖ * (N : ℝ) ^ (-z.re) ≤ 8 := by
      calc ‖z‖ * (N : ℝ) ^ (-z.re)
          ≤ (2 * |t|) * (4 / |t|) :=
            mul_le_mul hz_norm hN_neg (Real.rpow_nonneg hN_pos.le _) (by linarith)
        _ = 8 := by
            have ht_ne : |t| ≠ 0 := by linarith
            field_simp [ht_ne]
            ring
    have hdiv : ‖z‖ * (N : ℝ) ^ (-z.re) / z.re ≤ 16 := by
      rw [div_le_iff₀ hre_pos]
      linarith
    linarith
  have hem := norm_riemannZeta_le_em N hN_ge1 hre_pos hz1_ne
  linarith

private lemma diffContOnCl_riemannZeta_ball {t : ℝ} (ht : 3 ≤ |t|) {c : ℂ} {R : ℝ}
    (hsub : closedBall c R ⊆ closedBall (1 + (t : ℂ) * I) (1 / (2 * Real.log (|t| + 3)))) :
    DiffContOnCl ℂ riemannZeta (ball c R) := by
  have h1_notin : (1 : ℂ) ∉ closedBall (1 + (t : ℂ) * I) (1 / (2 * Real.log (|t| + 3))) := by
    intro hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hL : 1 < Real.log (|t| + 3) := one_lt_log_abs_add_three t
    have hnorm : ‖(1 : ℂ) - (1 + (t : ℂ) * I)‖ = |t| := by
      simp
    rw [hnorm] at hmem
    have hlt : 1 / (2 * Real.log (|t| + 3)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hdiff_cl : DifferentiableOn ℂ riemannZeta (closedBall c R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      exact h1_notin (hsub hz)
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  exact (hdiff_cl.mono closure_ball_subset_closedBall).diffContOnCl

private lemma norm_iteratedDeriv_riemannZeta_le (m : ℕ) {t : ℝ} (ht : 3 ≤ |t|) :
    ‖iteratedDeriv m riemannZeta (1 + (t : ℂ) * I)‖ ≤
      (m.factorial : ℝ) * 21 * (2 : ℝ) ^ m * (Real.log (|t| + 3)) ^ (m + 1) := by
  set L : ℝ := Real.log (|t| + 3)
  have hL_pos : 0 < L := lt_trans zero_lt_one (one_lt_log_abs_add_three t)
  set r : ℝ := 1 / (2 * L)
  have hr_pos : 0 < r := by positivity
  have hdiff := diffContOnCl_riemannZeta_ball ht (subset_refl _)
  have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr_pos hdiff
    (fun z hz ↦ norm_riemannZeta_le_on_ball ht (Metric.sphere_subset_closedBall hz))
  calc ‖iteratedDeriv m riemannZeta (1 + (t : ℂ) * I)‖
      ≤ (m.factorial : ℝ) * (21 * L) / r ^ m := hbd
    _ = (m.factorial : ℝ) * 21 * (2 : ℝ) ^ m * L ^ (m + 1) := by
        dsimp only [r]
        rw [one_div, inv_pow, div_inv_eq_mul, mul_pow, pow_succ]
        ring

private lemma norm_deriv_riemannZeta_le_on_small_ball {t : ℝ} (ht : 3 ≤ |t|) {z : ℂ}
    (hz : z ∈ closedBall (1 + (t : ℂ) * I) (1 / (4 * Real.log (|t| + 3)))) :
    ‖deriv riemannZeta z‖ ≤ 84 * (Real.log (|t| + 3)) ^ 2 := by
  set L : ℝ := Real.log (|t| + 3)
  have hL_pos : 0 < L := lt_trans zero_lt_one (one_lt_log_abs_add_three t)
  set r' : ℝ := 1 / (4 * L)
  have hr'_pos : 0 < r' := by positivity
  have hsub : closedBall z r' ⊆ closedBall (1 + (t : ℂ) * I) (1 / (2 * L)) := by
    intro w hw
    rw [Metric.mem_closedBall] at hz hw ⊢
    have htri := dist_triangle w z (1 + (t : ℂ) * I)
    have hsum : r' + r' = 1 / (2 * L) := by
      dsimp only [r']
      ring
    linarith
  have hdiff := diffContOnCl_riemannZeta_ball ht hsub
  have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'_pos hdiff
    (fun w hw ↦ norm_riemannZeta_le_on_ball ht (hsub (Metric.sphere_subset_closedBall hw)))
  calc ‖deriv riemannZeta z‖
      ≤ 21 * L / r' := hbd
    _ = 84 * L ^ 2 := by
        dsimp only [r']
        field_simp [hL_pos.ne']
        ring

/-! ### Mertens–Titchmarsh Lower Bound on `‖riemannZeta (1 + t * I)‖` -/

private lemma norm_riemannZeta_one_add_pos_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖riemannZeta (1 + (δ : ℂ))‖ ≤ 3 / δ := by
  have hre : 0 < (1 + (δ : ℂ)).re := by simp; linarith
  have hne : (1 : ℂ) + (δ : ℂ) ≠ 1 := by
    intro h
    have : (δ : ℂ) = 0 := by linear_combination h
    exact hδ0.ne' (Complex.ofReal_eq_zero.mp this)
  have hem := norm_riemannZeta_le_em 1 le_rfl hre hne
  have hsum : (∑ m ∈ Finset.Icc (1 : ℕ) 1, (m : ℝ) ^ (-(1 + (δ : ℂ)).re)) = 1 := by simp
  have hre_val : (1 + (δ : ℂ)).re = 1 + δ := by simp
  have hnorm_sub : ‖(1 : ℂ) + (δ : ℂ) - 1‖ = δ := by
    simp [abs_of_pos hδ0]
  have hnorm_self : ‖(1 : ℂ) + (δ : ℂ)‖ = 1 + δ := by
    have : (1 : ℂ) + (δ : ℂ) = ((1 + δ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hsum, hre_val, hnorm_sub, hnorm_self, Nat.cast_one, Real.one_rpow, Real.one_rpow,
    mul_one, div_self (by linarith : (1 : ℝ) + δ ≠ 0)] at hem
  have h2 : (2 : ℝ) ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  linarith [show (1 : ℝ) / δ + 2 / δ = 3 / δ by ring]

private lemma norm_riemannZeta_one_add_two_mul_I_le {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht : 3 ≤ |t|) :
    ‖riemannZeta (1 + (δ : ℂ) + 2 * (t : ℂ) * I)‖ ≤ 6 * Real.log (|t| + 3) := by
  set L : ℝ := Real.log (|t| + 3)
  have hL : 1 < L := one_lt_log_abs_add_three t
  set s : ℂ := 1 + (δ : ℂ) + 2 * (t : ℂ) * I
  have hs_re : s.re = 1 + δ := by simp [s]
  have hs_im : s.im = 2 * t := by simp [s]
  have hs_re_pos : 0 < s.re := by linarith
  have hs_sub_norm : 6 ≤ ‖s - 1‖ := by
    have h1 : |2 * t| ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simpa [s] using this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs_sub_norm
    simp at hs_sub_norm
    linarith
  set N : ℕ := ⌊2 * |t|⌋₊
  have hN_ge6 : 6 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_ge1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ 2 * |t| := Nat.floor_le (by positivity)
  have hN_gt : 2 * |t| - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * |t|)
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hem := norm_riemannZeta_le_em N hN_ge1 hs_re_pos hs1
  rw [hs_re] at hem
  have hb1 : (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 + δ))) ≤ 3 * L := by
    have hle_inv : ∀ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 + δ)) ≤ (m : ℝ)⁻¹ := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [← Real.rpow_neg_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hharm : (∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
      have h1 := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at h1
      simpa [Rat.cast_sum] using h1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hlogN : Real.log (N : ℝ) ≤ Real.log 2 + L := by
      calc Real.log (N : ℝ)
          ≤ Real.log (2 * (|t| + 3)) := Real.log_le_log hN_pos (by linarith)
        _ = Real.log 2 + Real.log (|t| + 3) :=
            Real.log_mul (by norm_num) (by linarith [abs_nonneg t])
    calc ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 + δ))
        ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := Finset.sum_le_sum hle_inv
      _ ≤ 1 + Real.log (N : ℝ) := hharm
      _ ≤ 1 + (Real.log 2 + L) := by linarith
      _ ≤ 3 * L := by linarith
  have hb2 : (N : ℝ) ^ (1 - (1 + δ)) / ‖s - 1‖ ≤ L := by
    have h1 : (N : ℝ) ^ (1 - (1 + δ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN_ge1) (by linarith)
    have h2 : (N : ℝ) ^ (1 - (1 + δ)) / ‖s - 1‖ ≤ 1 / 6 :=
      div_le_div₀ (by norm_num) h1 (by norm_num) hs_sub_norm
    linarith
  have hb3 : ‖s‖ * (N : ℝ) ^ (-(1 + δ)) / (1 + δ) ≤ 2 * L := by
    have hs_norm : ‖s‖ ≤ 2 + 2 * |t| := by
      calc ‖s‖ ≤ ‖(1 : ℂ) + (δ : ℂ)‖ + ‖2 * (t : ℂ) * I‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖(δ : ℂ)‖) + 2 * |t| := by
            have h1 := norm_add_le (1 : ℂ) (δ : ℂ)
            have h2 : ‖2 * (t : ℂ) * I‖ = 2 * |t| := by simp
            linarith
        _ = 1 + δ + 2 * |t| := by simp [abs_of_pos hδ0]
        _ ≤ 2 + 2 * |t| := by linarith
    have hN_pow : (N : ℝ) ^ (-(1 + δ)) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN_ge1) (by linarith)
    have hfrac : ‖s‖ * (N : ℝ) ^ (-(1 + δ)) ≤ 2 := by
      calc ‖s‖ * (N : ℝ) ^ (-(1 + δ))
          ≤ (2 + 2 * |t|) * (N : ℝ)⁻¹ :=
            mul_le_mul hs_norm hN_pow (Real.rpow_nonneg hN_pos.le _) (by positivity)
        _ = (2 + 2 * |t|) / (N : ℝ) := by rw [div_eq_mul_inv]
        _ ≤ 2 := by
            rw [div_le_iff₀ hN_pos]
            linarith
    have hdiv : ‖s‖ * (N : ℝ) ^ (-(1 + δ)) / (1 + δ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
      linarith
    linarith
  linarith

/-- **Mertens–Titchmarsh lower bound** on the vertical line `Re(s) = 1`:
`‖riemannZeta (1 + t * I)‖ ≥ 1 / (8 * 672^3 * (log (|t| + 3))^7)` for all `|t| ≥ 3`. -/
theorem norm_riemannZeta_line_ge {t : ℝ} (ht : 3 ≤ |t|) :
    1 / (8 * (672 : ℝ) ^ 3 * (Real.log (|t| + 3)) ^ 7) ≤ ‖riemannZeta (1 + (t : ℂ) * I)‖ := by
  set L : ℝ := Real.log (|t| + 3)
  have hL : 1 < L := one_lt_log_abs_add_three t
  have hL_pos : 0 < L := lt_trans zero_lt_one hL
  set δ : ℝ := 1 / ((672 : ℝ) ^ 4 * L ^ 9)
  have hδ0 : 0 < δ := by positivity
  have hL9 : 1 ≤ L ^ 9 := one_le_pow₀ hL.le
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hδ_le_ball : δ ≤ 1 / (4 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL.le
    have hL9_eq : L ^ 9 = L * L ^ 8 := by ring
    nlinarith
  -- Step 1: 3-4-1 trigonometric inequality from Mathlib
  have h341 : (1 : ℝ) ≤
      ‖riemannZeta (1 + (δ : ℂ)) ^ 3 *
        riemannZeta (1 + (δ : ℂ) + I * (t : ℂ)) ^ 4 *
        riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖ := by
    have h := DirichletCharacter.norm_LFunction_product_ge_one (χ := (1 : DirichletCharacter ℂ 1))
      hδ0 t
    have h1 : (1 : DirichletCharacter ℂ 1) ^ 2 = 1 := one_pow 2
    have htriv : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    have hmod : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    simpa [h1, htriv, hmod] using h
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at h341
  have h1_bd := norm_riemannZeta_one_add_pos_le hδ0 hδ1
  have h2_bd : ‖riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖ ≤ 6 * L := by
    have heq : (1 : ℂ) + (δ : ℂ) + 2 * I * (t : ℂ) = 1 + (δ : ℂ) + 2 * (t : ℂ) * I := by ring
    rw [heq]
    exact norm_riemannZeta_one_add_two_mul_I_le hδ0 hδ1 ht
  have hpow4 : (1 / (4 * (672 : ℝ) ^ 3 * L ^ 7)) ^ 4 ≤
      ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    have heq : (1 : ℂ) + (δ : ℂ) + I * (t : ℂ) = 1 + (δ : ℂ) + (t : ℂ) * I := by ring
    rw [heq] at h341
    have hprod_le :
        ‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 *
          ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
          ‖riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖ ≤
        (3 / δ) ^ 3 * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 * (6 * L) := by
      have h13 : ‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 ≤ (3 / δ) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) h1_bd 3
      gcongr
    have hge : 1 ≤ (3 / δ) ^ 3 * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 * (6 * L) :=
      le_trans h341 hprod_le
    have hcoeff_pos : 0 < (3 / δ) ^ 3 * (6 * L) := by positivity
    have hlower : δ ^ 3 / (162 * L) ≤ ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 162 * L)]
      have halg : (3 / δ) ^ 3 * (6 * L) = 162 * L / δ ^ 3 := by
        field_simp [hδ0.ne']
        ring
      have hge' : 1 ≤ (162 * L / δ ^ 3) * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
        calc 1 ≤ (3 / δ) ^ 3 * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 * (6 * L) := hge
          _ = ((3 / δ) ^ 3 * (6 * L)) * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by ring
          _ = (162 * L / δ ^ 3) * ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 := by rw [halg]
      have hmul := mul_le_mul_of_nonneg_left hge' (pow_nonneg hδ0.le 3)
      have hcancel : δ ^ 3 * ((162 * L / δ ^ 3) *
          ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4) =
          ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ ^ 4 * (162 * L) := by
        field_simp [hδ0.ne']
      linarith
    have hcmp : (1 / (4 * (672 : ℝ) ^ 3 * L ^ 7)) ^ 4 ≤ δ ^ 3 / (162 * L) := by
      dsimp only [δ]
      rw [div_pow, one_pow, div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have hpow_eq : ((672 : ℝ) ^ 4 * L ^ 9) ^ 3 * (162 * L) =
          162 * (672 : ℝ) ^ 12 * L ^ 28 := by ring
      have hpow_eq2 : (4 * (672 : ℝ) ^ 3 * L ^ 7) ^ 4 =
          256 * (672 : ℝ) ^ 12 * L ^ 28 := by ring
      rw [one_mul, one_mul, hpow_eq, hpow_eq2]
      have hpos : 0 < (672 : ℝ) ^ 12 * L ^ 28 := by positivity
      linarith
    exact le_trans hcmp hlower
  have hshift_ge : 1 / (4 * (672 : ℝ) ^ 3 * L ^ 7) ≤
      ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    have hlt4 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 4 ≠ 0)
    linarith
  -- Step 2: Mean Value Theorem on `closedBall (1 + t * I) (1 / (4 * L))`
  have hmvt : ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I) - riemannZeta (1 + (t : ℂ) * I)‖ ≤
      84 * L ^ 2 * δ := by
    set B : Set ℂ := closedBall (1 + (t : ℂ) * I) (1 / (4 * L))
    have hsub : B ⊆ closedBall (1 + (t : ℂ) * I) (1 / (2 * L)) := by
      refine Metric.closedBall_subset_closedBall ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h1_notin : (1 : ℂ) ∉ B := by
      intro hmem
      have hmem2 := hsub hmem
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem2
      have hnorm : ‖(1 : ℂ) - (1 + (t : ℂ) * I)‖ = |t| := by simp
      rw [hnorm] at hmem2
      have hlt : 1 / (2 * L) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hdiff : ∀ z ∈ B, DifferentiableAt ℂ riemannZeta z := fun z hz ↦
      differentiableAt_riemannZeta fun h ↦ h1_notin (h ▸ hz)
    have hderiv_bd : ∀ z ∈ B, ‖deriv riemannZeta z‖ ≤ 84 * L ^ 2 :=
      fun z hz ↦ norm_deriv_riemannZeta_le_on_small_ball ht hz
    have hmem1 : 1 + (t : ℂ) * I ∈ B := Metric.mem_closedBall_self (by positivity)
    have hmem2 : 1 + (δ : ℂ) + (t : ℂ) * I ∈ B := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub_eq : (1 : ℂ) + (δ : ℂ) + (t : ℂ) * I - (1 + (t : ℂ) * I) = (δ : ℂ) := by ring
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      exact hδ_le_ball
    have hconv : Convex ℝ B := convex_closedBall (1 + (t : ℂ) * I) (1 / (4 * L))
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv_bd hmem1 hmem2
    have hdist : ‖(1 : ℂ) + (δ : ℂ) + (t : ℂ) * I - (1 + (t : ℂ) * I)‖ = δ := by
      have hsub_eq : (1 : ℂ) + (δ : ℂ) + (t : ℂ) * I - (1 + (t : ℂ) * I) = (δ : ℂ) := by ring
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
    rwa [hdist] at hmv
  have hmvt_val : 84 * L ^ 2 * δ = 1 / (8 * (672 : ℝ) ^ 3 * L ^ 7) := by
    dsimp only [δ]
    field_simp [hL_pos.ne']
    ring
  have htri : ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I)‖ - ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤
      ‖riemannZeta (1 + (δ : ℂ) + (t : ℂ) * I) - riemannZeta (1 + (t : ℂ) * I)‖ :=
    norm_sub_norm_le _ _
  have hhalf : 1 / (4 * (672 : ℝ) ^ 3 * L ^ 7) - 1 / (8 * (672 : ℝ) ^ 3 * L ^ 7) =
      1 / (8 * (672 : ℝ) ^ 3 * L ^ 7) := by
    field_simp [hL_pos.ne']
    ring
  linarith

/-! ### Regularized Logarithmic Derivative `zetaLogDerivReg` -/

/-- The regularized negative logarithmic derivative of the Riemann zeta function:
$$G(s) = -\frac{\zeta_1'(s)}{\zeta_1(s)} = -\frac{\zeta'(s)}{\zeta(s)} - \frac{1}{s - 1},$$
defined globally without a removable-singularity case split at $s = 1$ using Mathlib's entire
completion `riemannZeta₁ s = (s - 1) * riemannZeta s`. -/
noncomputable def zetaLogDerivReg (s : ℂ) : ℂ :=
  -deriv riemannZeta₁ s / riemannZeta₁ s

/-- The entire completion `riemannZeta₁` does not vanish on `{s : ℂ | 1 ≤ s.re}`. -/
theorem riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, riemannZeta₁_one]
    exact one_ne_zero
  · intro hzero
    have h := riemannZeta_eq_inv_sub_mul hs1
    rw [hzero, mul_zero] at h
    exact riemannZeta_ne_zero_of_one_le_re hs h

/-- For `1 ≤ s.re` and `s ≠ 1`,
`zetaLogDerivReg s = -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹`. -/
theorem zetaLogDerivReg_eq_neg_logDeriv_sub {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    zetaLogDerivReg s = -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹ := by
  have hne_s1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hne_z1 : riemannZeta₁ s ≠ 0 := riemannZeta₁_ne_zero_of_one_le_re hs
  unfold zetaLogDerivReg
  rw [riemannZeta_eq_inv_sub_mul hs1, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1]
  field_simp [hne_s1, hne_z1]
  ring

/-- For `1 < s.re`, `zetaLogDerivReg s = LSeries (fun n ↦ (vonMangoldt n : ℂ)) s - (s - 1)⁻¹`. -/
theorem zetaLogDerivReg_eq_LSeries_sub {s : ℂ} (hs : 1 < s.re) :
    zetaLogDerivReg s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s - (s - 1)⁻¹ := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hvm := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [hvm, zetaLogDerivReg_eq_neg_logDeriv_sub hs.le hs1]

/-- `zetaLogDerivReg` is complex differentiable at every point with `1 ≤ s.re`. -/
theorem differentiableAt_zetaLogDerivReg {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ zetaLogDerivReg s := by
  have hderiv : Differentiable ℂ (deriv riemannZeta₁) := by
    have hd : DifferentiableOn ℂ (deriv riemannZeta₁) Set.univ :=
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd
        isOpen_univ).deriv.differentiableOn
    exact fun z ↦ hd.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
  exact (hderiv s).neg.div (differentiable_riemannZeta₁ s) (riemannZeta₁_ne_zero_of_one_le_re hs)

/-- `zetaLogDerivReg` is smooth (`ContDiff ℝ ∞`) along the vertical line `s = 1 + t * I`. -/
theorem contDiff_zetaLogDerivReg_line :
    ContDiff ℝ ∞ (fun t : ℝ ↦ zetaLogDerivReg (1 + (t : ℂ) * I)) := by
  let U : Set ℂ := {s : ℂ | riemannZeta₁ s ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage differentiable_riemannZeta₁.continuous
  have hdiffU : DifferentiableOn ℂ zetaLogDerivReg U := by
    have hderiv : Differentiable ℂ (deriv riemannZeta₁) := by
      have hd : DifferentiableOn ℂ (deriv riemannZeta₁) Set.univ :=
        (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd
          isOpen_univ).deriv.differentiableOn
      exact fun z ↦ hd.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
    intro s hs
    exact ((hderiv s).neg.div (differentiable_riemannZeta₁ s) hs).differentiableWithinAt
  have hcont_C : ContDiffOn ℂ ∞ zetaLogDerivReg U :=
    (hdiffU.analyticOnNhd hU_open).contDiffOn_of_completeSpace
  have hline : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro t
  have hmem : (1 : ℂ) + (t : ℂ) * I ∈ U :=
    riemannZeta₁_ne_zero_of_one_le_re (by simp)
  have hC_at : ContDiffAt ℂ ∞ zetaLogDerivReg (1 + (t : ℂ) * I) :=
    hcont_C.contDiffAt (hU_open.mem_nhds hmem)
  exact (hC_at.restrict_scalars ℝ).comp t hline.contDiffAt

/-! ### Polylogarithmic Bounds on All Derivatives of `zetaLogDerivReg (1 + t * I)` -/

private lemma hasDerivAt_comp_one_add_mul_I {f : ℂ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (1 + (t : ℂ) * I)) :
    HasDerivAt (fun u : ℝ ↦ f (1 + (u : ℂ) * I)) (I * f') t := by
  have hline : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I) I t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const I).const_add (1 : ℂ)
  have hcomp : HasDerivAt (fun u : ℝ ↦ f (1 + (u : ℂ) * I)) (f' * I) t := by
    have h := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hline.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, mul_comm] using h
  rwa [mul_comm] at hcomp

private lemma iteratedDeriv_comp_one_add_mul_I {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    ∀ t : ℝ, (1 : ℂ) + (t : ℂ) * I ∈ U →
      iteratedDeriv n (fun u : ℝ ↦ f (1 + (u : ℂ) * I)) t =
        I ^ n * iteratedDeriv n f (1 + (t : ℂ) * I) := by
  induction n with
  | zero =>
    intro t _
    simp
  | succ n ih =>
    intro t ht
    have hcont : Continuous (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hnhds : ∀ᶠ u : ℝ in 𝓝 t, (1 : ℂ) + (u : ℂ) * I ∈ U :=
      hcont.continuousAt (hU.mem_nhds ht)
    have hev : iteratedDeriv n (fun u : ℝ ↦ f (1 + (u : ℂ) * I)) =ᶠ[𝓝 t]
        fun u : ℝ ↦ I ^ n * iteratedDeriv n f (1 + (u : ℂ) * I) := by
      filter_upwards [hnhds] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff_n : DifferentiableOn ℂ (iteratedDeriv n f) U := by
      clear ih hev t ht hnhds
      induction n with
      | zero => simpa using hf
      | succ k ihk =>
        have h := (ihk.analyticOnNhd hU).deriv.differentiableOn
        simpa [iteratedDeriv_succ] using h
    have hderiv_f : HasDerivAt (iteratedDeriv n f)
        (iteratedDeriv (n + 1) f (1 + (t : ℂ) * I)) (1 + (t : ℂ) * I) := by
      rw [iteratedDeriv_succ]
      exact (hdiff_n.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    have hcomp := (hasDerivAt_comp_one_add_mul_I hderiv_f).const_mul (I ^ n)
    rw [hcomp.deriv, pow_succ]
    ring

private lemma iteratedDeriv_inv_ofReal (n : ℕ) :
    ∀ t : ℝ, t ≠ 0 →
      iteratedDeriv n (fun u : ℝ ↦ ((u : ℂ))⁻¹) t =
        (-1 : ℂ) ^ n * (n.factorial : ℂ) / (t : ℂ) ^ (n + 1) := by
  induction n with
  | zero =>
    intro t _
    simp [div_eq_mul_inv]
  | succ n ih =>
    intro t ht
    have hnhds : ∀ᶠ u : ℝ in 𝓝 t, u ≠ 0 := isOpen_ne.mem_nhds ht
    have hev : iteratedDeriv n (fun u : ℝ ↦ ((u : ℂ))⁻¹) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) / (u : ℂ) ^ (n + 1) := by
      filter_upwards [hnhds] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hofReal : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t := by
      simpa using hofReal.fun_pow (n + 1)
    have hinv : HasDerivAt (fun u : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((u : ℂ) ^ (n + 1))⁻¹)
        ((-1 : ℂ) ^ n * (n.factorial : ℂ) *
          (-(((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) / ((t : ℂ) ^ (n + 1)) ^ 2)) t :=
      (hpow.fun_inv (pow_ne_zero (n + 1) htC)).const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))
    have hfun : (fun u : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) / (u : ℂ) ^ (n + 1)) =
        fun u : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((u : ℂ) ^ (n + 1))⁻¹ := by
      ext u; rw [div_eq_mul_inv]
    rw [hfun, hinv.deriv, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp [htC]
    ring

private lemma exists_bound_iteratedDeriv_logDeriv_tail (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 ≤ |t| →
      ‖iteratedDeriv k (fun u : ℝ ↦
        -deriv riemannZeta (1 + (u : ℂ) * I) / riemannZeta (1 + (u : ℂ) * I)) t‖ ≤
        C * (Real.log (|t| + 3)) ^ (9 * k + 9) := by
  let F : ℝ → ℂ := fun u ↦ riemannZeta (1 + (u : ℂ) * I)
  let H : ℝ → ℂ := fun u ↦ -deriv riemannZeta (1 + (u : ℂ) * I)
  let q : ℝ → ℂ := fun u ↦ H u / F u
  have hF_bd : ∀ m : ℕ, ∀ t : ℝ, 3 ≤ |t| →
      ‖iteratedDeriv m F t‖ ≤
        (m.factorial : ℝ) * 21 * (2 : ℝ) ^ m * (Real.log (|t| + 3)) ^ (m + 1) := by
    intro m t ht
    have hU : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hmem : (1 : ℂ) + (t : ℂ) * I ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro h
      have him := congrArg Complex.im h
      have ht0 : t = 0 := by simpa using him
      rw [ht0] at ht
      norm_num at ht
    rw [iteratedDeriv_comp_one_add_mul_I hU hdiff m t hmem, norm_mul, norm_pow, Complex.norm_I,
      one_pow, one_mul]
    exact norm_iteratedDeriv_riemannZeta_le m ht
  have hH_bd : ∀ m : ℕ, ∀ t : ℝ, 3 ≤ |t| →
      ‖iteratedDeriv m H t‖ ≤
        ((m + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (m + 1) * (Real.log (|t| + 3)) ^ (m + 2) := by
    intro m t ht
    have hU : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff_z : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hdiff_dz : DifferentiableOn ℂ (fun z ↦ -deriv riemannZeta z) {(1 : ℂ)}ᶜ :=
      (hdiff_z.analyticOnNhd hU).deriv.differentiableOn.neg
    have hmem : (1 : ℂ) + (t : ℂ) * I ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro h
      have him := congrArg Complex.im h
      have ht0 : t = 0 := by simpa using him
      rw [ht0] at ht
      norm_num at ht
    rw [iteratedDeriv_comp_one_add_mul_I hU hdiff_dz m t hmem, norm_mul, norm_pow, Complex.norm_I,
      one_pow, one_mul]
    have hiter : iteratedDeriv m (fun z ↦ -deriv riemannZeta z) (1 + (t : ℂ) * I) =
        -iteratedDeriv (m + 1) riemannZeta (1 + (t : ℂ) * I) := by
      rw [iteratedDeriv_fun_neg, iteratedDeriv_succ']
    rw [hiter, norm_neg]
    exact norm_iteratedDeriv_riemannZeta_le (m + 1) ht
  have hF_smooth : ∀ t : ℝ, 3 ≤ |t| → ContDiffAt ℝ ∞ F t := by
    intro t ht
    have hU : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hmem : (1 : ℂ) + (t : ℂ) * I ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro h
      have him := congrArg Complex.im h
      have ht0 : t = 0 := by simpa using him
      rw [ht0] at ht
      norm_num at ht
    have hC : ContDiffAt ℂ ∞ riemannZeta (1 + (t : ℂ) * I) :=
      (hdiff.analyticOnNhd hU).contDiffOn_of_completeSpace.contDiffAt (hU.mem_nhds hmem)
    have hline : ContDiff ℝ ∞ (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I) :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
    exact (hC.restrict_scalars ℝ).comp t hline.contDiffAt
  have hH_smooth : ∀ t : ℝ, 3 ≤ |t| → ContDiffAt ℝ ∞ H t := by
    intro t ht
    have hU : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hdiff_H : DifferentiableOn ℂ (deriv riemannZeta) {(1 : ℂ)}ᶜ :=
      (hdiff.analyticOnNhd hU).deriv.differentiableOn
    have hmem : (1 : ℂ) + (t : ℂ) * I ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro h
      have him := congrArg Complex.im h
      have ht0 : t = 0 := by simpa using him
      rw [ht0] at ht
      norm_num at ht
    have hC : ContDiffAt ℂ ∞ (deriv riemannZeta) (1 + (t : ℂ) * I) :=
      (hdiff_H.analyticOnNhd hU).contDiffOn_of_completeSpace.contDiffAt (hU.mem_nhds hmem)
    have hline : ContDiff ℝ ∞ (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I) :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
    exact ((hC.restrict_scalars ℝ).comp t hline.contDiffAt).neg
  have hq_smooth : ∀ t : ℝ, 3 ≤ |t| → ContDiffAt ℝ ∞ q t := by
    intro t ht
    have hne : F t ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
    have hmul : ContDiffAt ℝ ∞ (fun u ↦ H u * (F u)⁻¹) t :=
      (hH_smooth t ht).mul ((hF_smooth t ht).inv hne)
    simpa only [q, div_eq_mul_inv] using hmul
  -- Strong induction on k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hchoice : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧
        (j < k → ∀ t : ℝ, 3 ≤ |t| →
          ‖iteratedDeriv j q t‖ ≤ B * (Real.log (|t| + 3)) ^ (9 * j + 9)) := by
      intro j
      by_cases hj : j < k
      · obtain ⟨B, hBpos, hB⟩ := ih j hj
        exact ⟨B, hBpos, fun _ ↦ hB⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hj⟩
    choose B hBpos hB using hchoice
    set cInv : ℝ := 8 * (672 : ℝ) ^ 3
    set Ck : ℝ := cInv * (((k + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (k + 1) +
      ∑ j ∈ Finset.range k,
        (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j)))
    have hCk_pos : 0 < Ck := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
          (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j)) :=
        Finset.sum_nonneg fun j _ ↦ by
          have hBj := (hBpos j).le
          positivity
      have hterm_pos : 0 < ((k + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (k + 1) := by positivity
      dsimp only [Ck]
      have hcInv_pos : 0 < cInv := by positivity
      positivity
    refine ⟨Ck, hCk_pos, fun t ht ↦ ?_⟩
    set L : ℝ := Real.log (|t| + 3)
    have hL : 1 < L := one_lt_log_abs_add_three t
    have hL_pos : 0 < L := lt_trans zero_lt_one hL
    have hqF_eq : (q * F) =ᶠ[𝓝 t] H := by
      filter_upwards with u
      simp only [Pi.mul_apply, q]
      exact div_mul_cancel₀ (H u) (riemannZeta_ne_zero_of_one_le_re (by simp))
    have hleib := iteratedDeriv_mul
      ((hq_smooth t ht).of_le (by simp)) ((hF_smooth t ht).of_le (by simp)) (n := k)
    rw [hqF_eq.iteratedDeriv_eq k, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      Nat.cast_one, one_mul, iteratedDeriv_zero] at hleib
    have hisol : iteratedDeriv k q t * F t =
        iteratedDeriv k H t -
          ∑ j ∈ Finset.range k,
            (k.choose j : ℂ) * iteratedDeriv j q t * iteratedDeriv (k - j) F t := by
      linear_combination -hleib
    have hF_low : 1 / (cInv * L ^ 7) ≤ ‖F t‖ := norm_riemannZeta_line_ge ht
    have hF_pos : 0 < ‖F t‖ := lt_of_lt_of_le (by positivity) hF_low
    have hnorm_prod : ‖iteratedDeriv k q t‖ * ‖F t‖ ≤
        ((k + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (k + 1) * L ^ (9 * k + 2) +
          (∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j))) *
            L ^ (9 * k + 2) := by
      have h1 : ‖iteratedDeriv k q t‖ * ‖F t‖ = ‖iteratedDeriv k q t * F t‖ :=
        (norm_mul _ _).symm
      rw [h1, hisol]
      have htri : ‖iteratedDeriv k H t -
            ∑ j ∈ Finset.range k,
              (k.choose j : ℂ) * iteratedDeriv j q t * iteratedDeriv (k - j) F t‖ ≤
          ‖iteratedDeriv k H t‖ +
            ∑ j ∈ Finset.range k,
              (k.choose j : ℝ) * ‖iteratedDeriv j q t‖ * ‖iteratedDeriv (k - j) F t‖ := by
        calc ‖_‖ ≤ ‖iteratedDeriv k H t‖ +
                ‖∑ j ∈ Finset.range k,
                  (k.choose j : ℂ) * iteratedDeriv j q t * iteratedDeriv (k - j) F t‖ :=
              norm_sub_le _ _
          _ ≤ ‖iteratedDeriv k H t‖ +
                ∑ j ∈ Finset.range k,
                  ‖(k.choose j : ℂ) * iteratedDeriv j q t * iteratedDeriv (k - j) F t‖ := by
              gcongr
              exact norm_sum_le _ _
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hH_le : ‖iteratedDeriv k H t‖ ≤
          ((k + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (k + 1) * L ^ (9 * k + 2) := by
        have hpow : L ^ (k + 2) ≤ L ^ (9 * k + 2) := pow_le_pow_right₀ hL.le (by omega)
        exact (hH_bd k t ht).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hsum_le : (∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * ‖iteratedDeriv j q t‖ * ‖iteratedDeriv (k - j) F t‖) ≤
          (∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j))) *
            L ^ (9 * k + 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hqj := hB j hjk t ht
        have hFkj := hF_bd (k - j) t ht
        have hexp : (9 * j + 9) + ((k - j) + 1) ≤ 9 * k + 2 := by omega
        have hpow : L ^ ((9 * j + 9) + ((k - j) + 1)) ≤ L ^ (9 * k + 2) :=
          pow_le_pow_right₀ hL.le hexp
        have hBj := (hBpos j).le
        calc (k.choose j : ℝ) * ‖iteratedDeriv j q t‖ * ‖iteratedDeriv (k - j) F t‖
            ≤ (k.choose j : ℝ) * (B j * L ^ (9 * j + 9)) *
                (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j) * L ^ ((k - j) + 1)) := by
              gcongr
          _ = (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j)) *
                L ^ ((9 * j + 9) + ((k - j) + 1)) := by
              rw [pow_add]; ring
          _ ≤ (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j)) *
                L ^ (9 * k + 2) := by
              gcongr
      linarith
    have hmul_low : ‖iteratedDeriv k q t‖ * (1 / (cInv * L ^ 7)) ≤
        ‖iteratedDeriv k q t‖ * ‖F t‖ :=
      mul_le_mul_of_nonneg_left hF_low (norm_nonneg _)
    have hcomb := le_trans hmul_low hnorm_prod
    have hmul_c := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ cInv * L ^ 7)
    have hLHS : cInv * L ^ 7 * (‖iteratedDeriv k q t‖ * (1 / (cInv * L ^ 7))) =
        ‖iteratedDeriv k q t‖ := by
      have hcInv_ne : cInv ≠ 0 := by positivity
      field_simp [hcInv_ne, hL_pos.ne']
    have hRHS : cInv * L ^ 7 *
        (((k + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (k + 1) * L ^ (9 * k + 2) +
          (∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j))) *
            L ^ (9 * k + 2)) =
        Ck * L ^ (9 * k + 9) := by
      dsimp only [Ck]
      have hpow : L ^ 7 * L ^ (9 * k + 2) = L ^ (9 * k + 9) := by
        rw [← pow_add]
        congr 1
        omega
      calc cInv * L ^ 7 * _
          = cInv * (((k + 1).factorial : ℝ) * 21 * (2 : ℝ) ^ (k + 1) +
              ∑ j ∈ Finset.range k,
                (k.choose j : ℝ) * B j * (((k - j).factorial : ℝ) * 21 * (2 : ℝ) ^ (k - j))) *
              (L ^ 7 * L ^ (9 * k + 2)) := by ring
        _ = _ := by rw [hpow]
    linarith

/-- **Polylogarithmic derivative bounds** for `zetaLogDerivReg` along the vertical line
`s = 1 + t * I`: for every order `k : ℕ`, there exists `C > 0` such that
`‖iteratedDeriv k (fun u : ℝ ↦ zetaLogDerivReg (1 + u * I)) t‖ ≤ C * (log (|t| + 3)) ^ (9*k+9)`
for all `t : ℝ`. -/
theorem exists_bound_iteratedDeriv_zetaLogDerivReg_line (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖iteratedDeriv k (fun u : ℝ ↦ zetaLogDerivReg (1 + (u : ℂ) * I)) t‖ ≤
        C * (Real.log (|t| + 3)) ^ (9 * k + 9) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_iteratedDeriv_logDeriv_tail k
  have hcont : Continuous (fun t : ℝ ↦
      ‖iteratedDeriv k (fun u : ℝ ↦ zetaLogDerivReg (1 + (u : ℂ) * I)) t‖) :=
    (contDiff_zetaLogDerivReg_line.continuous_iteratedDeriv k (by simp)).norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-3 : ℝ) 3) hcont.continuousOn
  set C : ℝ := max (max C₀ 1) (C₁ + (k.factorial : ℝ))
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  set L : ℝ := Real.log (|t| + 3)
  have hL : 1 < L := one_lt_log_abs_add_three t
  have hL_pow : 1 ≤ L ^ (9 * k + 9) := one_le_pow₀ hL.le
  by_cases ht : 3 ≤ |t|
  · have ht_ne : t ≠ 0 := by
      intro h
      rw [h] at ht
      norm_num at ht
    have hnhds : ∀ᶠ u : ℝ in 𝓝 t, u ≠ 0 := isOpen_ne.mem_nhds ht_ne
    have hev : (fun u : ℝ ↦ zetaLogDerivReg (1 + (u : ℂ) * I)) =ᶠ[𝓝 t]
        fun u : ℝ ↦
          (-deriv riemannZeta (1 + (u : ℂ) * I) / riemannZeta (1 + (u : ℂ) * I)) +
          I * ((u : ℂ))⁻¹ := by
      filter_upwards [hnhds] with u hu
      have hu_ne : (1 : ℂ) + (u : ℂ) * I ≠ 1 := by
        intro h
        have him := congrArg Complex.im h
        exact hu (by simpa using him)
      rw [zetaLogDerivReg_eq_neg_logDeriv_sub (by simp) hu_ne]
      have hsub : (1 : ℂ) + (u : ℂ) * I - 1 = (u : ℂ) * I := by ring
      rw [hsub]
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      field_simp [huC, Complex.I_ne_zero]
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      linear_combination -hI2
    rw [hev.iteratedDeriv_eq k]
    have hU : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff_z : DifferentiableOn ℂ riemannZeta {(1 : ℂ)}ᶜ :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hmem : (1 : ℂ) + (t : ℂ) * I ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro h
      have him := congrArg Complex.im h
      exact ht_ne (by simpa using him)
    have hline : ContDiff ℝ ∞ (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * I) :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
    have hFC : ContDiffAt ℂ ∞ riemannZeta (1 + (t : ℂ) * I) :=
      (hdiff_z.analyticOnNhd hU).contDiffOn_of_completeSpace.contDiffAt (hU.mem_nhds hmem)
    have hF_sm : ContDiffAt ℝ ∞ (fun u : ℝ ↦ riemannZeta (1 + (u : ℂ) * I)) t :=
      (hFC.restrict_scalars ℝ).comp t hline.contDiffAt
    have hHC : ContDiffAt ℂ ∞ (deriv riemannZeta) (1 + (t : ℂ) * I) :=
      ((hdiff_z.analyticOnNhd hU).deriv.differentiableOn.analyticOnNhd
        hU).contDiffOn_of_completeSpace.contDiffAt (hU.mem_nhds hmem)
    have hH_sm : ContDiffAt ℝ ∞ (fun u : ℝ ↦ -deriv riemannZeta (1 + (u : ℂ) * I)) t :=
      ((hHC.restrict_scalars ℝ).comp t hline.contDiffAt).neg
    have hq_sm : ContDiffAt ℝ k
        (fun u : ℝ ↦ -deriv riemannZeta (1 + (u : ℂ) * I) / riemannZeta (1 + (u : ℂ) * I)) t := by
      have hne : riemannZeta (1 + (t : ℂ) * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp)
      have hmul : ContDiffAt ℝ ∞
          (fun u : ℝ ↦ -deriv riemannZeta (1 + (u : ℂ) * I) *
            (riemannZeta (1 + (u : ℂ) * I))⁻¹) t :=
        hH_sm.mul (hF_sm.inv hne)
      have hdiv : ContDiffAt ℝ ∞
          (fun u : ℝ ↦ -deriv riemannZeta (1 + (u : ℂ) * I) /
            riemannZeta (1 + (u : ℂ) * I)) t := by
        simpa only [div_eq_mul_inv] using hmul
      exact hdiv.of_le (by simp)
    have hinv_sm : ContDiffAt ℝ k (fun u : ℝ ↦ I * ((u : ℂ))⁻¹) t :=
      contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.inv
        (Complex.ofReal_ne_zero.mpr ht_ne)).of_le le_top)
    rw [iteratedDeriv_fun_add hq_sm hinv_sm]
    have hinv_deriv : iteratedDeriv k (fun u : ℝ ↦ I * ((u : ℂ))⁻¹) t =
        I * ((-1 : ℂ) ^ k * (k.factorial : ℂ) / (t : ℂ) ^ (k + 1)) := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_ofReal k t ht_ne]
    have hinv_norm : ‖iteratedDeriv k (fun u : ℝ ↦ I * ((u : ℂ))⁻¹) t‖ ≤ (k.factorial : ℝ) := by
      rw [hinv_deriv, norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have hden : 1 ≤ |t| ^ (k + 1) := one_le_pow₀ (by linarith)
      exact div_le_self (Nat.cast_nonneg _) hden
    have htri := norm_add_le
      (iteratedDeriv k (fun u : ℝ ↦ -deriv riemannZeta (1 + (u : ℂ) * I) /
        riemannZeta (1 + (u : ℂ) * I)) t)
      (iteratedDeriv k (fun u : ℝ ↦ I * ((u : ℂ))⁻¹) t)
    have hq_le := hC₁ t ht
    have hC_ge : C₁ + (k.factorial : ℝ) ≤ C := le_max_right _ _
    calc ‖_‖ ≤ C₁ * L ^ (9 * k + 9) + (k.factorial : ℝ) := by linarith
      _ ≤ C₁ * L ^ (9 * k + 9) + (k.factorial : ℝ) * L ^ (9 * k + 9) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) k.factorial]
      _ = (C₁ + (k.factorial : ℝ)) * L ^ (9 * k + 9) := by ring
      _ ≤ C * L ^ (9 * k + 9) := by gcongr
  · have ht := lt_of_not_ge ht
    have hmem : t ∈ Set.Icc (-3 : ℝ) 3 := by
      rw [Set.mem_Icc]
      exact abs_le.mp ht.le
    have hbd := hC₀ t hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbd
    have hC_ge : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    have hC_pos : 0 ≤ C := by positivity
    calc ‖iteratedDeriv k (fun u : ℝ ↦ zetaLogDerivReg (1 + (u : ℂ) * I)) t‖
        ≤ C₀ := hbd
      _ ≤ C := hC_ge
      _ ≤ C * L ^ (9 * k + 9) := by nlinarith

end Papers.arxiv_2412_19866
