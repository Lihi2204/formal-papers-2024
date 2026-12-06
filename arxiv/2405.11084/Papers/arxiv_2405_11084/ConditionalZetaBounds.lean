module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne
import TauCeti.NumberTheory.LSeries.SmoothedSum

/-!
# Conditional and Local Analytic Bounds for the Riemann Zeta Function

This module formalizes the local partial-fraction representation of the logarithmic derivative
$\zeta'/\zeta$, von Koch's conditional Chebyshev bound under the Riemann Hypothesis, and the
truncated Perron and horizontal contour-avoidance estimates used in Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`, Section 2):

1. **Local partial fraction of $\zeta'/\zeta$ (`logDeriv_riemannZeta_local_partial_fraction`)**:
   uniform approximation of $(\zeta'/\zeta)(\sigma + i t)$ on $-1 \le \sigma \le 2$, $|t| \ge 10$
   by the sum of principal parts $m_\rho / (s - \rho)$ over zeros $\rho = \beta + i\gamma$ in the
   critical strip with $|\gamma - t| < 1$, up to an error of size $O(\log |t|)$.
2. **Von Koch's conditional Chebyshev bound (`vonKoch_psi_bound`)**:
   under `RiemannHypothesis`, $\lvert \sum_{1 \le n \le x} \Lambda(n) - x \rvert \le
   C \sqrt{x} (\log x)^2$ for all $x \ge 2$.
3. **Truncated Perron formula for twisted von Mangoldt sums
   (`exists_perron_twisted_vonMangoldt_error_le`)**:
   quantitative Perron truncation bound for $\sum_{1 \le n \le m} \Lambda(n) n^{i y}$
   at half-integer points $x = m + 1/2$.
4. **Twin horizontal-line zero avoidance (`exists_twin_good_height_and_logDeriv_bound`)**:
   pigeonhole selection of $T' \in [T, T+1]$ avoiding the zeros of $\zeta(s \pm i y)$ with
   uniform $O(\log^2(T + |y| + 7))$ bounds on $(\zeta'/\zeta)(\sigma \pm i T' - i y)$.

## Main declarations

- `Papers.arxiv_2405_11084.logDeriv_riemannZeta_local_partial_fraction`
- `Papers.arxiv_2405_11084.vonKoch_psi_bound`
- `Papers.arxiv_2405_11084.exists_perron_twisted_vonMangoldt_error_le`
- `Papers.arxiv_2405_11084.exists_twin_good_height_and_logDeriv_bound`

## Source correspondence

- `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 2):
  - `\label{lem:MV}`: `logDeriv_riemannZeta_local_partial_fraction`.
  - `\eqref{eq:vonKoch}`: `vonKoch_psi_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2405_11084

/-! ### Section 1: Conditional zero-location helpers and local partial fraction of `ζ'/ζ` -/

/-- Under `RiemannHypothesis`, `riemannZeta s ≠ 0` whenever `1 / 2 < s.re`. -/
private lemma riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : riemannZeta s ≠ 0 := by
  intro h0
  have hs1 : s ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) h0
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf := hRH s h0 htriv hs1
  linarith

/-- Under `RiemannHypothesis`, every zero `ρ ∈ RiemannZeta.zetaZerosInBox 0 T` satisfies
`ρ.re = 1 / 2`. -/
private lemma re_eq_half_of_mem_zetaZerosInBox (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 T) : ρ.re = 1 / 2 := by
  obtain ⟨hζ, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
  obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
  have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact hRH ρ hζ htriv hρ1

/-- Every zero of `riemannZeta₁` in `closedBall (2 + t * I) 4` for `|t| ≥ 10` lies in the
critical strip `0 < ρ.re < 1`. -/
private lemma re_mem_Ioo_of_mem_closedBall_ten {t : ℝ} (ht : 10 ≤ |t|) {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4) :
    0 < ρ.re ∧ ρ.re < 1 := by
  obtain ⟨hball, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
  rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | hstrip
  · exfalso
    have him : |ρ.im - t| ≤ 4 := by
      have h := Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (t : ℂ) * I))
      have hdist : ‖ρ - ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 4 := by
        simpa only [mem_closedBall, dist_eq_norm] using hball
      simpa only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
        I_im, mul_one, zero_add, add_zero] using h.trans hdist
    have him_ne : ρ.im ≠ 0 := by
      intro h0
      rw [h0, zero_sub, abs_neg] at him
      linarith
    set w : ℂ := 1 - ρ
    have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
    have hw_im : w.im ≠ 0 := by
      simp only [w, sub_im, one_im, zero_sub, neg_ne_zero]; exact him_ne
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this; linarith
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [one_re] at this; linarith
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, _root_.riemannZeta₁_one] at hζ₁; exact one_ne_zero hζ₁
    have hζ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [show 1 - w = ρ by simp [w]] at hfe
    rw [hfe] at hζ
    have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((π : ℂ) * w / 2) ≠ 0 := by
      intro h0
      rw [Complex.cos_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have him_k := congrArg Complex.im hk
      exact hw_im (by simpa [Complex.div_ofNat_im] using him_k)
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓw) hcos) hζw hζ
  · exact hstrip

/-- Local partial-fraction expansion of `logDeriv riemannZeta` uniformly for `-1 ≤ σ ≤ 2` and
`10 ≤ |t|` (`arXiv:2405.11084v2`, Lemma 2.5). -/
theorem logDeriv_riemannZeta_local_partial_fraction :
    ∃ C > 0, ∀ (σ t : ℝ), -1 ≤ σ → σ ≤ 2 → 10 ≤ |t| →
      riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) -
        ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)‖ ≤
        C * Real.log |t| := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨2 * C₁ + 2 * C₂ + 1, by positivity, fun σ t hσlo hσhi ht hζs ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  set S_ball : Finset ℂ := RiemannZeta.zetaZerosInClosedBall c 4
  set S_box : Finset ℂ :=
    (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1)
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsc : s - c = ((σ - 2 : ℝ) : ℂ) := by simp only [s, c]; push_cast; ring
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [s, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
      zero_add, add_zero, one_im] at this
    rw [this, abs_zero] at ht; linarith
  have h1 := hpf t s hs_ball hs1 hζs
  have hlog_ge2 : 2 ≤ Real.log |t| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hsq : Real.exp 2 < 10 := by
      have h1' : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1']
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith
  have hlog_shift : Real.log (|t| + 2) ≤ 2 * Real.log |t| := by
    have hsq : |t| + 2 ≤ |t| ^ 2 := by nlinarith
    calc Real.log (|t| + 2) ≤ Real.log (|t| ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log |t| := by rw [Real.log_pow]; norm_num
  have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have him : |(s - 1).im| = |t| := by
      simp only [s, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, add_zero, one_im, sub_zero]
    calc (1 : ℝ) ≤ |t| := by linarith
      _ = |(s - 1).im| := him.symm
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have hsub : S_box ⊆ S_ball := by
    intro ρ hρ
    obtain ⟨hmem_box, hlt1⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hζρ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hmem_box
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
    refine RiemannZeta.mem_zetaZerosInClosedBall.mpr
      ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζρ⟩
    rw [mem_closedBall, dist_eq_norm]
    have hre : |(ρ - c).re| ≤ 2 := by
      simp only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      rw [abs_le]; constructor <;> linarith
    have him : |(ρ - c).im| ≤ 1 := by
      simp only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero]
      exact hlt1.le
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hsdiff_bd :
      ‖∑ ρ ∈ S_ball \ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
        2 * C₂ * Real.log |t| := by
    calc ‖∑ ρ ∈ S_ball \ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ S_ball \ S_box, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S_ball \ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            rw [Finset.mem_sdiff] at hρ
            obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_mem_closedBall_ten ht hρ.1
            obtain ⟨_, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ.1
            have hρ1 : ρ ≠ 1 := fun h ↦ by
              rw [h, _root_.riemannZeta₁_one] at hζ₁; exact one_ne_zero hζ₁
            have hζρ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
            have hge1 : (1 : ℝ) ≤ |ρ.im - t| := by
              by_contra hlt
              push Not at hlt
              have him_le : |ρ.im| ≤ |t| + 1 := by
                have htri : |ρ.im| ≤ |ρ.im - t| + |t| := by
                  calc |ρ.im| = |(ρ.im - t) + t| := by ring_nf
                    _ ≤ |ρ.im - t| + |t| := abs_add_le _ _
                linarith
              exact hρ.2 (Finset.mem_filter.mpr
                ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζρ, hgt0.le, hlt1.le, him_le⟩, hlt⟩)
            have hnorm_ge : (1 : ℝ) ≤ ‖s - ρ‖ := by
              have him : |(s - ρ).im| = |ρ.im - t| := by
                simp only [s, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
                  mul_one, zero_add, add_zero]
                exact abs_sub_comm t ρ.im
              calc (1 : ℝ) ≤ |ρ.im - t| := hge1
                _ = |(s - ρ).im| := him.symm
                _ ≤ ‖s - ρ‖ := Complex.abs_im_le_norm _
            rw [norm_div, Complex.norm_natCast]
            exact div_le_self (Nat.cast_nonneg _) hnorm_ge
      _ ≤ ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = ((∑ ρ ∈ S_ball, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ C₂ * Real.log (|t| + 2) := hcnt t
      _ ≤ C₂ * (2 * Real.log |t|) := by gcongr
      _ = 2 * C₂ * Real.log |t| := by ring
  have hsplit_sum :
      ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) =
        (∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) +
        (∑ ρ ∈ S_ball \ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) := by
    rw [add_comm]
    exact (Finset.sum_sdiff hsub).symm
  have hid :
      logDeriv riemannZeta s - ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) =
        (logDeriv riemannZeta s + (s - 1)⁻¹ -
          ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) -
        (s - 1)⁻¹ + ∑ ρ ∈ S_ball \ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) := by
    rw [hsplit_sum]
    ring
  rw [hid]
  have htri1 := norm_add_le
    ((logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹)
    (∑ ρ ∈ S_ball \ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ))
  have htri2 := norm_sub_le
    (logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ))
    (s - 1)⁻¹
  have h1' : ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤ 2 * C₁ * Real.log |t| := by
    calc _ ≤ C₁ * Real.log (|t| + 2) := h1
      _ ≤ C₁ * (2 * Real.log |t|) := by gcongr
      _ = 2 * C₁ * Real.log |t| := by ring
  nlinarith

/-! ### Section 2: Von Koch's conditional Chebyshev bound -/

/-- Harmonic sum bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + Real.log N` for `1 ≤ N`. -/
private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hih := ih hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [inv_div] at h1
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Reciprocal zero-ordinate sum bound `∑ ρ ∈ zetaZerosInBox 0 T', m_ρ / ‖ρ‖ ≤ C * (log T')^2`
for `T' ≥ 2`. -/
private lemma exists_sum_zetaZeroOrder_div_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T' : ℝ, 2 ≤ T' →
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C * (Real.log T') ^ 2 := by
  obtain ⟨C_u, hC_u, hunit⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  set C₀ : ℝ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 1,
    (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / (Real.log 2) ^ 2 + 12 * C_u + 1, by positivity, fun T' hT' ↦ ?_⟩
  have hlogT'_ge : Real.log 2 ≤ Real.log T' := Real.log_le_log (by norm_num) hT'
  have hlogT'_pos : 0 < Real.log T' := hlog2.trans_le hlogT'_ge
  set S := RiemannZeta.zetaZerosInBox 0 T'
  set S_lo := S.filter (fun ρ ↦ |ρ.im| ≤ 1)
  set S_hi := S.filter (fun ρ ↦ ¬ (|ρ.im| ≤ 1))
  have hsplit : ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ =
      (∑ ρ ∈ S_lo, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
      (∑ ρ ∈ S_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ |ρ.im| ≤ 1) _).symm
  have hlo_sub : S_lo ⊆ RiemannZeta.zetaZerosInBox 0 1 := by
    intro ρ hρ
    obtain ⟨hmem, hle1⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hmem
    exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle1⟩
  have hlo_bd : ∑ ρ ∈ S_lo, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      (C₀ / (Real.log 2) ^ 2) * (Real.log T') ^ 2 := by
    have h1 : ∑ ρ ∈ S_lo, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg hlo_sub (fun _ _ _ ↦ by positivity)
    have h2 : (1 : ℝ) ≤ (Real.log T') ^ 2 / (Real.log 2) ^ 2 := by
      rw [one_le_div (by positivity)]
      gcongr
    calc ∑ ρ ∈ S_lo, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C₀ := h1
      _ = C₀ * 1 := (mul_one _).symm
      _ ≤ C₀ * ((Real.log T') ^ 2 / (Real.log 2) ^ 2) := by gcongr
      _ = (C₀ / (Real.log 2) ^ 2) * (Real.log T') ^ 2 := by ring
  set K : ℕ := ⌈T'⌉₊
  have hK_ge2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ (K : ℝ) := hT'.trans (Nat.le_ceil T')
    exact_mod_cast this
  have hK_lt : (K : ℝ) < T' + 1 := Nat.ceil_lt_add_one (by linarith)
  let shell : ℕ → Finset ℂ := fun k ↦
    RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ)
  have hhi_sub : S_hi ⊆ (Finset.Icc 1 K).biUnion shell := by
    intro ρ hρ
    obtain ⟨hmem, hnot1⟩ := Finset.mem_filter.mp hρ
    push Not at hnot1
    obtain ⟨hζ, hlo, hhi, himT'⟩ := RiemannZeta.mem_zetaZerosInBox.mp hmem
    set m := ⌈|ρ.im|⌉₊
    have hm_ge2 : 2 ≤ m := by
      have h1 : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hnot1 (Nat.le_ceil |ρ.im|)
      have h2 : 1 < m := by exact_mod_cast h1
      omega
    have hm_le_K : m ≤ K := Nat.ceil_mono himT'
    set k := m - 1
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hm_eq : ((k : ℝ) + 1) = (m : ℝ) := by
      have : k + 1 = m := by omega
      exact_mod_cast this
    have hgt_k : (k : ℝ) < |ρ.im| := by
      have h1 : (m : ℝ) < |ρ.im| + 1 := Nat.ceil_lt_add_one (abs_nonneg ρ.im)
      linarith
    have hle_k1 : |ρ.im| ≤ (k : ℝ) + 1 := by
      rw [hm_eq]; exact Nat.le_ceil |ρ.im|
    rw [Finset.mem_sdiff, RiemannZeta.mem_zetaZerosInBox, RiemannZeta.mem_zetaZerosInBox]
    refine ⟨⟨hζ, hlo, hhi, hle_k1⟩, fun hbad ↦ ?_⟩
    linarith [hbad.2.2.2]
  have hdisj_shell : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ hρi hρj
    rw [Finset.mem_sdiff, RiemannZeta.mem_zetaZerosInBox, RiemannZeta.mem_zetaZerosInBox] at hρi hρj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      exact hρj.2 ⟨hρj.1.1, hρj.1.2.1, hρj.1.2.2.1, hρi.1.2.2.2.trans hij1⟩
    · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      exact hρi.2 ⟨hρi.1.1, hρi.1.2.1, hρi.1.2.2.1, hρj.1.2.2.2.trans hji1⟩
  have hhi_bd : ∑ ρ ∈ S_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      12 * C_u * (Real.log T') ^ 2 := by
    have hstep1 : ∑ ρ ∈ S_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        ∑ k ∈ Finset.Icc 1 K, ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hhi_sub (fun _ _ _ ↦ by positivity)).trans_eq
        (Finset.sum_biUnion hdisj_shell)
    have hshell_bd : ∀ k ∈ Finset.Icc 1 K,
        ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
          (3 * C_u * Real.log T') * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
      have hsum1 : ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
          (1 / (k : ℝ)) * ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        rw [Finset.mem_sdiff, RiemannZeta.mem_zetaZerosInBox, RiemannZeta.mem_zetaZerosInBox] at hρ
        have hgt_k : (k : ℝ) < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hρ.2 ⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.1, hle⟩
        have hnorm_ge : (k : ℝ) ≤ ‖ρ‖ := hgt_k.le.trans (Complex.abs_im_le_norm ρ)
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos hnorm_ge
      have hsub_k : RiemannZeta.zetaZerosInBox 0 (k : ℝ) ⊆
          RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) := by
        intro ρ hρ
        obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
      have hshell_cnt : ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) =
          ((RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) -
            RiemannZeta.zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ) := by
        have hdiff : RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) -
            RiemannZeta.zetaZeroCount 0 (k : ℝ) =
            ∑ ρ ∈ shell k, RiemannZeta.zetaZeroOrder ρ := by
          have hadd := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub_k
          change ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \
              RiemannZeta.zetaZerosInBox 0 (k : ℝ), RiemannZeta.zetaZeroOrder ρ +
            RiemannZeta.zetaZeroCount 0 (k : ℝ) =
            RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) at hadd
          dsimp only [shell]
          omega
        rw [hdiff]; push_cast; rfl
      have hlog_k : Real.log ((k : ℝ) + 2) ≤ 3 * Real.log T' := by
        have hk_le : (k : ℝ) + 2 ≤ T' ^ (3 : ℕ) := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
          have hT2 : 4 ≤ T' * T' := by nlinarith
          rw [pow_three]; nlinarith
        calc Real.log ((k : ℝ) + 2)
            ≤ Real.log (T' ^ (3 : ℕ)) := Real.log_le_log (by positivity) hk_le
          _ = 3 * Real.log T' := by rw [Real.log_pow]; push_cast; rfl
      have hunit_k := hunit (k : ℝ) (Nat.cast_nonneg k)
      calc ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
          ≤ (1 / (k : ℝ)) * ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) := hsum1
        _ ≤ (1 / (k : ℝ)) * (C_u * Real.log ((k : ℝ) + 2)) := by
              rw [hshell_cnt]; gcongr
        _ ≤ (1 / (k : ℝ)) * (C_u * (3 * Real.log T')) := by gcongr
        _ = (3 * C_u * Real.log T') * ((1 : ℝ) / (k : ℝ)) := by ring
    have hharm_K : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 4 * Real.log T' := by
      have h1 := sum_inv_Icc_le K (by omega)
      have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log T' := by
        have hK_le : (K : ℝ) ≤ T' ^ (2 : ℕ) := by rw [sq]; nlinarith
        calc Real.log (K : ℝ) ≤ Real.log (T' ^ (2 : ℕ)) := Real.log_le_log (by positivity) hK_le
          _ = 2 * Real.log T' := by rw [Real.log_pow]; push_cast; rfl
      have h1_le : (1 : ℝ) ≤ 2 * Real.log T' := by
        have h2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
          rw [show 2 * Real.log 2 = Real.log 4 by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring]
          rw [Real.le_log_iff_exp_le (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        linarith
      linarith
    calc ∑ ρ ∈ S_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖
        ≤ ∑ k ∈ Finset.Icc 1 K, ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ := hstep1
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (3 * C_u * Real.log T') * ((1 : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum hshell_bd
      _ = (3 * C_u * Real.log T') * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * C_u * Real.log T') * (4 * Real.log T') := by gcongr
      _ = 12 * C_u * (Real.log T') ^ 2 := by ring
  rw [hsplit]
  have hpos_sq : 0 ≤ (Real.log T') ^ 2 := sq_nonneg _
  nlinarith

/-- Von Koch's conditional Chebyshev bound: under `RiemannHypothesis`,
`|∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2` for all `2 ≤ x`
(`arXiv:2405.11084v2`, `\eqref{eq:vonKoch}`). -/
theorem vonKoch_psi_bound :
    RiemannHypothesis → ∃ C > 0, ∀ (x : ℝ), 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n - x| ≤
        C * Real.sqrt x * (Real.log x) ^ 2 := by
  intro hRH
  obtain ⟨C_ef, hC_ef, hef⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_z, hC_z, hzero⟩ := exists_sum_zetaZeroOrder_div_norm_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  set C_small : ℝ := (∑ n ∈ Finset.Icc (1 : ℕ) 15, Real.log (n : ℝ)) + 16
  set C_big : ℝ := max (C_small / (Real.sqrt 2 * (Real.log 2) ^ 2) + 1)
    (8 * C_ef + 2 * C_ef / Real.log 2 + 4 * C_z + 1)
  refine ⟨C_big, by positivity, fun x hx2 ↦ ?_⟩
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n = Chebyshev.psi x := by
    rw [Chebyshev.psi]
    congr 1
  rw [hsum_eq]
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  by_cases hx16 : x < 16
  · have hm_le15 : ⌊x⌋₊ ≤ 15 :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt hx_pos.le).mpr (by push_cast; linarith))
    have hpsi_nn : 0 ≤ Chebyshev.psi x :=
      Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_le : Chebyshev.psi x ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 15, Real.log (n : ℝ) := by
      rw [← hsum_eq]
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ ArithmeticFunction.vonMangoldt_le_log
        _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 15, Real.log (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm_le15)
              (fun n hn _ ↦ Real.log_nonneg (by
                have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                exact_mod_cast h1))
    have habs_le : |Chebyshev.psi x - x| ≤ C_small := by
      dsimp only [C_small]
      rw [abs_le]; constructor <;> linarith
    have hbase : Real.sqrt 2 * (Real.log 2) ^ 2 ≤ Real.sqrt x * (Real.log x) ^ 2 := by
      gcongr
    have hC_small_nn : 0 ≤ C_small := by
      dsimp only [C_small]
      have : 0 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) 15, Real.log (n : ℝ) :=
        Finset.sum_nonneg fun n hn ↦ Real.log_nonneg (by
          have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1; exact_mod_cast h1)
      linarith
    have h1_le : C_small ≤
        (C_small / (Real.sqrt 2 * (Real.log 2) ^ 2) + 1) * (Real.sqrt x * (Real.log x) ^ 2) := by
      calc C_small
          = (C_small / (Real.sqrt 2 * (Real.log 2) ^ 2)) * (Real.sqrt 2 * (Real.log 2) ^ 2) := by
              field_simp [hsqrt2.ne', hlog2.ne']
        _ ≤ (C_small / (Real.sqrt 2 * (Real.log 2) ^ 2) + 1) *
              (Real.sqrt x * (Real.log x) ^ 2) := by gcongr; linarith
    have hmax_l := le_max_left (C_small / (Real.sqrt 2 * (Real.log 2) ^ 2) + 1)
      (8 * C_ef + 2 * C_ef / Real.log 2 + 4 * C_z + 1)
    have hpos_rhs : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
    nlinarith
  · push Not at hx16
    set m : ℕ := ⌊x⌋₊
    set x₀ : ℝ := (m : ℝ) + 1 / 2
    have hm_ge16 : 16 ≤ m := Nat.le_floor hx16
    have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hx₀_floor : ⌊x₀⌋₊ = m := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
    have hpsi_x₀ : Chebyshev.psi x = Chebyshev.psi x₀ := by
      simp only [Chebyshev.psi, hx₀_floor]; rfl
    have hx₀_ge2 : 2 ≤ x₀ := by
      have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
      dsimp only [x₀]; linarith
    have hx₀_pos : 0 < x₀ := by linarith
    have hx₀_le2x : x₀ ≤ 2 * x := by dsimp only [x₀]; linarith
    have hlogx₀_nn : 0 ≤ Real.log x₀ := Real.log_nonneg (by linarith)
    have hlogx₀_le : Real.log x₀ ≤ 2 * Real.log x := by
      calc Real.log x₀ ≤ Real.log (2 * x) := Real.log_le_log hx₀_pos hx₀_le2x
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
        _ ≤ 2 * Real.log x := by linarith
    set T : ℝ := Real.sqrt x
    have hT_ge4 : 4 ≤ T := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx16
    have hT_le_quarter : T ≤ x / 4 := by
      have hsq : T ^ 2 ≤ (x / 4) ^ 2 := by
        rw [Real.sq_sqrt hx_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg x]
    have hmT : T + 1 ≤ (m : ℝ) := by linarith
    obtain ⟨T', hT'lo, hT'hi, hT'⟩ := hef T (by linarith)
    have hT'_ge2 : 2 ≤ T' := by linarith
    have hT'_le_x : T' ≤ x := by linarith
    have hlogT'_le : Real.log T' ≤ Real.log x := Real.log_le_log (by linarith) hT'_le_x
    have hlogT'_nn : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
    have hef_m := hT' m (by omega) hmT
    dsimp only at hef_m
    set Z : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ
    have hZ_bd : ‖Z‖ ≤ 2 * C_z * Real.sqrt x * (Real.log x) ^ 2 := by
      have hsqrt_x₀ : Real.sqrt x₀ ≤ 2 * Real.sqrt x := by
        calc Real.sqrt x₀ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hx₀_le2x
          _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt x := by
                rw [Real.sqrt_mul (by norm_num),
                  show Real.sqrt 4 = 2 by
                    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]]
      calc ‖Z‖ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
        _ = ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℝ) * Real.sqrt x₀ / ‖ρ‖ := by
              refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
              rw [norm_div, norm_mul, Complex.norm_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos,
                re_eq_half_of_mem_zetaZerosInBox hRH hρ, Real.sqrt_eq_rpow]
        _ = Real.sqrt x₀ * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ρ _ ↦ by ring
        _ ≤ Real.sqrt x₀ * (C_z * (Real.log T') ^ 2) := by
              gcongr; exact hzero T' hT'_ge2
        _ ≤ (2 * Real.sqrt x) * (C_z * (Real.log x) ^ 2) := by
              gcongr
        _ = 2 * C_z * Real.sqrt x * (Real.log x) ^ 2 := by ring
    have hef_rhs : C_ef * (x₀ * (Real.log x₀) ^ 2 / T + Real.log x₀) ≤
        (8 * C_ef + 2 * C_ef / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
      have h1 : x₀ * (Real.log x₀) ^ 2 / T ≤ 8 * Real.sqrt x * (Real.log x) ^ 2 := by
        have hT_pos : 0 < T := Real.sqrt_pos.mpr hx_pos
        have hdiv : x / T = Real.sqrt x := by
          dsimp only [T]
          rw [div_eq_iff hT_pos.ne', Real.mul_self_sqrt hx_pos.le]
        calc x₀ * (Real.log x₀) ^ 2 / T
            ≤ (2 * x) * (2 * Real.log x) ^ 2 / T := by gcongr
          _ = 8 * (x / T) * (Real.log x) ^ 2 := by ring
          _ = 8 * Real.sqrt x * (Real.log x) ^ 2 := by rw [hdiv]
      have h2 : Real.log x₀ ≤ (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt x := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
        calc Real.log x₀ ≤ 2 * Real.log x := hlogx₀_le
          _ = 2 * Real.log x * 1 * 1 := by ring
          _ ≤ 2 * Real.log x * Real.sqrt x * (Real.log x / Real.log 2) := by gcongr
          _ = (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring
      have hmul : C_ef * (x₀ * (Real.log x₀) ^ 2 / T + Real.log x₀) ≤
          C_ef * (8 * Real.sqrt x * (Real.log x) ^ 2 +
            (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_ef.le
      calc C_ef * (x₀ * (Real.log x₀) ^ 2 / T + Real.log x₀)
          ≤ C_ef * (8 * Real.sqrt x * (Real.log x) ^ 2 +
              (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2) := hmul
        _ = (8 * C_ef + 2 * C_ef / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by ring
    have hdiff_x₀ : |Chebyshev.psi x₀ - x₀| ≤
        (8 * C_ef + 2 * C_ef / Real.log 2 + 2 * C_z) * Real.sqrt x * (Real.log x) ^ 2 := by
      have htri : ‖((Chebyshev.psi x₀ - x₀ : ℝ) : ℂ)‖ ≤
          ‖((Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z)‖ + ‖Z‖ := by
        have h := norm_sub_le ((Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z) Z
        simpa only [add_sub_cancel_right, Complex.ofReal_sub] using h
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    have hhalf_le : |x₀ - x| ≤ Real.sqrt x * (Real.log x) ^ 2 := by
      have habs : |x₀ - x| ≤ 1 / 2 := by
        rw [abs_le]; dsimp only [x₀]; constructor <;> linarith
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      have hsq1 : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
      nlinarith
    have htri_x : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₀ - x₀| + |x₀ - x| := by
      rw [hpsi_x₀]
      have h := abs_add_le (Chebyshev.psi x₀ - x₀) (x₀ - x)
      simpa only [sub_add_sub_cancel] using h
    have hC_ge := le_max_right (C_small / (Real.sqrt 2 * (Real.log 2) ^ 2) + 1)
      (8 * C_ef + 2 * C_ef / Real.log 2 + 4 * C_z + 1)
    have hpos_rhs : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
    nlinarith

/-! ### Section 3: Twisted von Mangoldt sum bounds under `RiemannHypothesis` -/

/-- `LSeriesSummable` for `fun n ↦ (Λ n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)` on `Re s > 1`. -/
private lemma LSeriesSummable_vonMangoldt_mul_cpow (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)) s := by
  have hbase := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [LSeriesSummable]
  refine Summable.of_norm (hbase.norm.congr fun n ↦ ?_)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow1 : ‖(n : ℂ) ^ ((y : ℂ) * I)‖ = 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp
    simp only [hn, ↓reduceIte, norm_mul, hpow1, mul_one]

/-- For `Re s > 1`, `LSeries (fun n ↦ (Λ n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)) s =
-logDeriv riemannZeta (s - (y : ℂ) * I)`. -/
private lemma LSeries_vonMangoldt_mul_cpow_eq_neg_logDeriv (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)) s =
      -logDeriv riemannZeta (s - (y : ℂ) * I) := by
  have hsub_re : 1 < (s - (y : ℂ) * I).re := by simpa using hs
  have hzeta := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsub_re
  rw [logDeriv_apply, ← neg_div, ← hzeta, LSeries, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [LSeries.term, hn, ↓reduceIte]
    rw [Complex.cpow_sub _ _ hn0]
    field_simp [hn0]

/-- Elementary logarithm lower bound `|x - u| / (2 * x) ≤ |Real.log (x / u)|` for
`0 < u ≤ 2 * x` and `x > 0`. -/
private lemma abs_sub_div_le_abs_log_div {x u : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hhi : u ≤ 2 * x) : |x - u| / (2 * x) ≤ |Real.log (x / u)| := by
  rcases le_or_gt u x with hle | hgt
  · have h1 : 1 ≤ x / u := (one_le_div hu).mpr hle
    have hlog : 1 - u / x ≤ Real.log (x / u) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hu)
      rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (x - u) / (2 * x) ≤ 1 - u / x := by
      rw [show 1 - u / x = (x - u) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have h1 : 1 ≤ u / x := (one_le_div hx).mpr hgt.le
    have hlog : 1 - x / u ≤ Real.log (u / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hx)
      rwa [inv_div] at h
    have hlog_neg : Real.log (x / u) = -Real.log (u / x) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_of_neg (by linarith), hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (u - x) / (2 * x) ≤ 1 - x / u := by
      rw [show 1 - x / u = (u - x) / u by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hu hhi
    have hneg_eq : -(x - u) / (2 * x) = (u - x) / (2 * x) := by ring
    linarith

/-- Quantitative truncated Perron error bound for `∑ n ∈ Icc 1 m, Λ n * n ^ (y * I)` at a
half-integer `x = m + 1 / 2` (`m ≥ 2`), with abscissa `c = 1 + 1 / Real.log x` and `T ≥ 2`. -/
lemma exists_perron_twisted_vonMangoldt_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (m : ℕ) (T : ℝ), 2 ≤ m → 2 ≤ T →
      let x : ℝ := (m : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log x
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (y : ℂ) * I)) *
            TauCeti.perronIntegrand x c t) -
          ∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (n : ℂ) ^ ((y : ℂ) * I)‖ ≤
        C * (x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tail : ℝ := Real.exp 1 * (2 / Real.log 2 + |C₀| / Real.log 2) /
      (π * (Real.log 2) ^ 2)
  set C_near : ℝ := (2 : ℝ) ^ (1 + 1 / Real.log 2) * (64 / π) * (1 + 1 / Real.log 2)
  refine ⟨C_tail + C_near, by positivity, fun y m T hm hT ↦ ?_⟩
  set x : ℝ := (m : ℝ) + 1 / 2
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_pos : 0 < c := by linarith
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ ((y : ℂ) * I)
  have hLsum : LSeriesSummable f (c : ℂ) :=
    LSeriesSummable_vonMangoldt_mul_cpow y (by simpa using hc_gt1)
  have hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ (n : ℝ) := by
    intro n _ hEq
    have h1 : (m : ℝ) < x := by dsimp only [x]; linarith
    have h2 : x < ((m + 1 : ℕ) : ℝ) := by dsimp only [x]; push_cast; linarith
    rw [hEq] at h1 h2
    have h1' : m < n := Nat.cast_lt.mp h1
    have h2' : n < m + 1 := Nat.cast_lt.mp h2
    omega
  have hceil : ⌈x⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
    exact ⟨by dsimp only [x]; push_cast; linarith, by dsimp only [x]; push_cast; linarith⟩
  have hsum_eq : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, f n = ∑ n ∈ Finset.Icc 1 m, f n := by
    rw [hceil]; congr 1
  have hper := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    (f := f) (T := T) hx_pos hc_pos (by linarith) hoff hLsum
  rw [hsum_eq] at hper
  have hint_eq : (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I - (y : ℂ) * I)) *
      TauCeti.perronIntegrand x c t) =
      ∫ t in (-T)..T, LSeries f ((c : ℂ) + (t : ℂ) * I) *
        TauCeti.perronIntegrand x c t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [LSeries_vonMangoldt_mul_cpow_eq_neg_logDeriv y (by simp [hc_gt1])]
  dsimp only
  rw [hint_eq]
  refine hper.trans ?_
  have hfnorm : ∀ n : ℕ, ‖f n‖ = (Λ n : ℝ) := by
    intro n
    dsimp only [f]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpow1 : ‖(n : ℂ) ^ ((y : ℂ) * I)‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      rw [norm_mul, hpow1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  set g : ℕ → ℝ := fun n ↦ (Λ n : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
  have htsum_eq : ∑' n : ℕ, ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|)) =
      ∑' n : ℕ, g n := tsum_congr fun n ↦ by rw [hfnorm]
  rw [htsum_eq]
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hLsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
    refine hLsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq, hfnorm]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, ofReal_re]
  have htsum_Λ : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤
      (2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x := by
    have hL_re : ∀ σ : ℝ, 1 < σ →
        ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ σ = (-logDeriv riemannZeta (σ : ℂ)).re := fun σ hσ ↦ by
      have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (σ : ℂ) =
          ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [LSeries, Complex.ofReal_tsum]
        congr 1 with n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term, ArithmeticFunction.map_zero]
        · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
          rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
      have hL_zeta := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (σ : ℂ)) (by simpa using hσ)
      rw [logDeriv_apply, ← neg_div]
      have h := congrArg Complex.re (show LSeries (fun n ↦ (Λ n : ℂ)) (σ : ℂ) =
        -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) by simpa only [LSeries] using hL_zeta)
      rwa [hL_eq, Complex.ofReal_re] at h
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
    have hC0_le : C₀ ≤ |C₀| / Real.log 2 * Real.log x := by
      calc C₀ ≤ |C₀| := le_abs_self _
        _ = |C₀| * 1 := (mul_one _).symm
        _ ≤ |C₀| * ((1 / Real.log 2) * Real.log x) := by gcongr
        _ = |C₀| / Real.log 2 * Real.log x := by ring
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (Real.log_le_log (by norm_num) h).trans_eq (Real.log_exp 1)
    by_cases hη : 1 / Real.log x ≤ 1
    · rw [hL_re c hc_gt1,
        show (c : ℂ) = 1 + ((1 / Real.log x : ℝ) : ℂ) by dsimp only [c]; push_cast; ring]
      have hbd := hC₀ (1 / Real.log x) (div_pos one_pos hlogx_pos) hη
      have htri : ‖-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))‖ ≤ Real.log x + C₀ := by
        have h := norm_add_le (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ)) -
          ((1 / Real.log x : ℝ) : ℂ)⁻¹) ((1 / Real.log x : ℝ) : ℂ)⁻¹
        rw [sub_add_cancel, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hlogx_pos), one_div, inv_inv] at h
        rw [one_div] at hbd ⊢
        linarith
      have h1 : (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))).re ≤ Real.log x + C₀ :=
        (Complex.re_le_norm _).trans htri
      have hlogx_le : Real.log x ≤ (2 / Real.log 2) * Real.log x := by
        have : (1 : ℝ) ≤ 2 / Real.log 2 := by rw [one_le_div hlog2]; linarith
        nlinarith
      linarith
    · push Not at hη
      have hc2 : 2 ≤ c := by dsimp only [c]; linarith
      have hsum2 : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
        refine (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ))
          (by norm_num)).norm.congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.re_ofNat]
      have hle2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) :=
        hLsum_real.tsum_le_tsum (fun n ↦ by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [ArithmeticFunction.map_zero]
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            gcongr) hsum2
      have hL2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) = (-logDeriv riemannZeta 2).re := by
        simpa using hL_re 2 one_lt_two
      have hbd1 := hC₀ 1 zero_lt_one le_rfl
      rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num, Complex.ofReal_one, inv_one] at hbd1
      have hnorm2 : ‖-logDeriv riemannZeta 2‖ ≤ 1 + C₀ := by
        have h := norm_add_le (-logDeriv riemannZeta 2 - 1) 1
        rw [sub_add_cancel, norm_one] at h; linarith
      have hle_re : (-logDeriv riemannZeta 2).re ≤ 1 + C₀ := (Complex.re_le_norm _).trans hnorm2
      have h2_le : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
        calc (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := h1_le
          _ ≤ (2 / Real.log 2) * Real.log x := by gcongr; norm_num
      linarith
  have hg_out : ∀ n : ℕ, n ∉ S_near →
      g n ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [g, ArithmeticFunction.map_zero]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
      have hnot : ¬ (x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) := by
        intro h
        have hle_real : (n : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
          push_cast; dsimp only [x] at h; linarith [h.2]
        have hle_m : n ≤ 2 * m + 1 := Nat.cast_le.mp hle_real
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hle_m⟩, h⟩)
      rcases lt_or_ge (n : ℝ) (x / 2) with hlt | hge
      · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hn_rpos).mpr (by linarith)))]
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hn_rpos).mpr (by linarith))
      · have hgt : 2 * x < (n : ℝ) := by by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
        rw [show Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) by rw [← Real.log_inv, inv_div],
          abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hx_pos).mpr (by linarith)))]
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hx_pos).mpr (by linarith))
    dsimp only [g]
    rw [Real.div_rpow hx_pos.le hn_rpos.le, hxc]
    have hle1 : (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|) ≤
        (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2) := by gcongr
    exact (mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_)
      ((hLsum_real.mul_left (x * Real.exp 1 / (π * T * Real.log 2))).add
        (summable_of_ne_finset_zero (s := S_near) (f := fun n ↦ if n ∈ S_near then g n else 0)
          fun n hn ↦ by simp [hn]))
    by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      linarith [show 0 ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
        ((Λ n : ℝ) / (n : ℝ) ^ c) by positivity]
    · simp only [hn, ↓reduceIte, add_zero]; exact hg_out n hn
  have hg_split : ∑' n : ℕ, g n ≤
      (∑ n ∈ S_near, g n) +
      (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := by
    have hfin : Summable fun n : ℕ ↦ if n ∈ S_near then g n else 0 :=
      summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]
    have hcomp : Summable fun n : ℕ ↦ if n ∈ S_near then 0 else g n :=
      (hg_sum.sub hfin).congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    have hpart : ∑' n : ℕ, g n =
        (∑ n ∈ S_near, g n) + ∑' n : ℕ, (if n ∈ S_near then 0 else g n) := by
      have hsum_ite : ∑ n ∈ S_near, g n = ∑' n : ℕ, if n ∈ S_near then g n else 0 := by
        rw [tsum_eq_sum (s := S_near) (fun n hn ↦ by simp [hn])]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      rw [hsum_ite, ← hfin.tsum_add hcomp]
      exact tsum_congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    rw [hpart]; gcongr; rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hcomp (hLsum_real.mul_left _)
    by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]; have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    · simp only [hn, ↓reduceIte]; exact hg_out n hn
  have htail_bd : (x * Real.exp 1 / (π * T * Real.log 2)) *
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_tail * (x * (Real.log x) ^ 2 / T) := by
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) :=
              mul_le_mul_of_nonneg_left htsum_Λ (by positivity)
      _ = ((x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x)) * 1 := (mul_one _).symm
      _ ≤ ((x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x)) * (Real.log x / Real.log 2) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = C_tail * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_tail]; ring
  have hnear_bd : ∑ n ∈ S_near, g n ≤ C_near * (x * (Real.log x) ^ 2 / T) := by
    have hterm : ∀ n ∈ S_near, g n ≤
        ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
          (1 / |x - (n : ℝ)|) := by
      intro n hn
      obtain ⟨hIcc, hlo, hhi⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hΛ_le : (Λ n : ℝ) ≤ 2 * Real.log x := by
        calc (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * x) := Real.log_le_log hn_rpos hhi
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hxn_le : (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) := by
        calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (div_nonneg hx_pos.le hn_rpos.le)
                  ((div_le_iff₀ hn_rpos).mpr (by linarith)) hc_pos.le
          _ ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hc_le
      have hlog_lo : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| :=
        abs_sub_div_le_abs_log_div hx_pos hn_rpos hhi
      have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (fun hEq ↦ by
        have h1' : m < n := by
          have : (m : ℝ) < (n : ℝ) := by dsimp only [x] at hEq; linarith
          exact Nat.cast_lt.mp this
        have h2' : n < m + 1 := by
          have : (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; dsimp only [x] at hEq; linarith
          exact Nat.cast_lt.mp this
        omega))
      dsimp only [g]
      have hdiv_le : (x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|) ≤
          (2 : ℝ) ^ (1 + 1 / Real.log 2) / (π * T * (|x - (n : ℝ)| / (2 * x))) :=
        div_le_div₀ (by positivity) hxn_le (by positivity) (by gcongr)
      calc (Λ n : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ (2 * Real.log x) * ((2 : ℝ) ^ (1 + 1 / Real.log 2) /
              (π * T * (|x - (n : ℝ)| / (2 * x)))) :=
            mul_le_mul hΛ_le hdiv_le (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
              (1 / |x - (n : ℝ)|) := by field_simp; ring
    have hinv_sum : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
        16 * (1 + 1 / Real.log 2) * Real.log x := by
      have hsub_Icc : S_near ⊆ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 1) := by
        intro n hn
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 1)) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have hle1 : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
          (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|) +
          (∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ ↦ by positivity)).trans_eq
          (Finset.sum_union hdisj)
      have hside : ∀ (I : Finset ℕ) (M : ℕ) (idx : ℕ → ℕ), 1 ≤ M →
          (∀ n ∈ I, 1 ≤ idx n ∧ idx n ≤ M ∧ ((idx n : ℝ) / 2 ≤ |x - (n : ℝ)|)) →
          (∀ n₁ ∈ I, ∀ n₂ ∈ I, idx n₁ = idx n₂ → n₁ = n₂) →
          ∑ n ∈ I, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 * (1 + Real.log (M : ℝ)) := by
        intro I M idx hM hidx hinj
        have h1 : ∑ n ∈ I, (1 : ℝ) / |x - (n : ℝ)| ≤ ∑ n ∈ I, (2 : ℝ) / (idx n : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨hpos, _, hdiff⟩ := hidx n hn
          have h1' : (1 : ℝ) ≤ idx n := by exact_mod_cast hpos
          have hk : (0 : ℝ) < (idx n : ℝ) / 2 := by linarith
          exact (div_le_div_of_nonneg_left zero_le_one hk hdiff).trans_eq (by ring)
        have h2 : ∑ n ∈ I, (2 : ℝ) / (idx n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (2 : ℝ) / (k : ℝ) := by
          rw [← Finset.sum_image (f := fun k : ℕ ↦ (2 : ℝ) / (k : ℝ))
            (fun n₁ hn₁ n₂ hn₂ h ↦ hinj n₁ hn₁ n₂ hn₂ h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_Icc.mpr ⟨(hidx n hn).1, (hidx n hn).2.1⟩
        calc ∑ n ∈ I, (1 : ℝ) / |x - (n : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 M, (2 : ℝ) / (k : ℝ) := h1.trans h2
          _ = 2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 2 * (1 + Real.log (M : ℝ)) := by gcongr; exact sum_inv_Icc_le M hM
      have hleft : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤ 2 * (1 + Real.log (m : ℝ)) :=
        hside (Finset.Icc 1 m) m (fun n ↦ m + 1 - n) (by omega)
          (fun n hn ↦ by
            rw [Finset.mem_Icc] at hn
            have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn.2
            refine ⟨by omega, by omega, ?_⟩
            rw [Nat.cast_sub (by omega), abs_of_pos (by dsimp only [x]; linarith)]
            push_cast; dsimp only [x]; linarith)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by
            rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      have hright : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
          2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) :=
        hside (Finset.Icc (m + 1) (2 * m + 1)) (m + 1) (fun n ↦ n - m) (by omega)
          (fun n hn ↦ by
            rw [Finset.mem_Icc] at hn
            have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
            refine ⟨by omega, by omega, ?_⟩
            rw [Nat.cast_sub (by omega), abs_of_neg (by dsimp only [x]; linarith)]
            dsimp only [x]; linarith)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by
            rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      have hlogm : Real.log (m : ℝ) ≤ Real.log x :=
        Real.log_le_log (by positivity) (by dsimp only [x]; linarith)
      have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
        have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hle2x : ((m + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; dsimp only [x]; linarith
        calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hle2x
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
      nlinarith
    calc ∑ n ∈ S_near, g n
        ≤ ∑ n ∈ S_near, ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (1 / |x - (n : ℝ)|) := Finset.sum_le_sum hterm
      _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (16 * (1 + 1 / Real.log 2) * Real.log x) := by gcongr
      _ = C_near * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_near]; ring
  calc ∑' n : ℕ, g n
      ≤ (∑ n ∈ S_near, g n) +
          (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := hg_split
    _ ≤ C_near * (x * (Real.log x) ^ 2 / T) + C_tail * (x * (Real.log x) ^ 2 / T) :=
          add_le_add hnear_bd htail_bd
    _ = (C_tail + C_near) * (x * (Real.log x) ^ 2 / T) := by ring

/-- Bound `logDeriv riemannZeta (σ + t * I)` from a lower bound `δ ≤ |t - ρ.im|` on zeros in
`zetaZerosInClosedBall (2 + t * I) 4`. -/
private lemma norm_logDeriv_le_of_ball_gap :
    ∃ C > 0, ∀ (σ t δ : ℝ), -1 ≤ σ → σ ≤ 2 → 10 ≤ |t| → 0 < δ →
      (∀ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4, δ ≤ |t - ρ.im|) →
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (C + C / δ) * Real.log (|t| + 2) := by
  obtain ⟨C₁, hC₁, hpf⟩ := logDeriv_riemannZeta_local_partial_fraction
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨max C₁ C₂ + 1, by positivity, fun σ t δ hσlo hσhi ht hδ hgap ↦ ?_⟩
  set S_ball := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4
  set S_box := (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1)
  have hsub : S_box ⊆ S_ball := by
    intro ρ hρ
    obtain ⟨hbox, hlt⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hζ, h0, h1, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hbox
    refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff
      (fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ)).mpr hζ⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
      have : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      linarith [hlt.le])
  have hζ_ne : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro h0
    have hre1 : σ < 1 := by
      by_contra h; push Not at h
      exact riemannZeta_ne_zero_of_one_le_re (by simpa using h) h0
    have hre0 : 0 < σ := by
      by_contra h; push Not at h
      exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
        (by simpa using (by linarith : (-2 : ℝ) < σ)) (by simpa using h) h0
    have hmem : (σ : ℂ) + (t : ℂ) * I ∈ S_box := Finset.mem_filter.mpr
      ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨h0, by simp [hre0.le], by simp [hre1.le], by simp⟩,
       by simp⟩
    have hg := hgap _ (hsub hmem)
    simp at hg; linarith
  have h1 := hpf σ t hσlo hσhi ht hζ_ne
  have hsum : ‖∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) /
      (((σ : ℂ) + (t : ℂ) * I) - ρ)‖ ≤ (C₂ / δ) * Real.log (|t| + 2) := by
    calc _ ≤ ∑ ρ ∈ S_box, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) / δ := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_div, Complex.norm_natCast]
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ ?_
          calc δ ≤ |t - ρ.im| := hgap ρ (hsub hρ)
            _ = |(((σ : ℂ) + (t : ℂ) * I) - ρ).im| := by simp
            _ ≤ ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ := Complex.abs_im_le_norm _
      _ = (∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ)) / δ := (Finset.sum_div _ _ _).symm
      _ ≤ ((∑ ρ ∈ S_ball, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) / δ := by
          have hle : (∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
              ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
          have hcast : ((∑ ρ ∈ S_ball, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) =
              ∑ ρ ∈ S_ball, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by push_cast; rfl
          rw [hcast]; exact div_le_div_of_nonneg_right hle hδ.le
      _ ≤ (C₂ * Real.log (|t| + 2)) / δ := by
          have hc := hcnt t
          exact div_le_div_of_nonneg_right hc hδ.le
      _ = (C₂ / δ) * Real.log (|t| + 2) := by ring
  have hlog_le : Real.log |t| ≤ Real.log (|t| + 2) := Real.log_le_log (by linarith) (by linarith)
  have htri := norm_add_le
    (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
      ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ρ))
    (∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ : ℂ) + (t : ℂ) * I) - ρ))
  rw [sub_add_cancel] at htri
  have hpos_log : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith)
  have hmax1 : C₁ ≤ max C₁ C₂ + 1 := (le_max_left _ _).trans (by linarith)
  have hmax2 : C₂ / δ ≤ (max C₁ C₂ + 1) / δ :=
    div_le_div_of_nonneg_right ((le_max_right _ _).trans (by linarith)) hδ.le
  nlinarith

/-- Any zero `ρ` of `riemannZeta` with `ρ.im ≠ 0` satisfies `0 < ρ.re ∧ ρ.re < 1`. -/
private lemma re_mem_Ioo_of_riemannZeta_eq_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (him_ne : ρ.im ≠ 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hre1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
  refine ⟨?_, hre1⟩
  by_contra h; push Not at h
  rcases le_or_gt ρ.re (-2) with hle2 | hgt2
  · set w : ℂ := 1 - ρ
    have hw_re : 3 ≤ w.re := by simp only [w, sub_re, one_re]; linarith
    have hfe := riemannZeta_one_sub
      (fun n h' ↦ by have := congrArg Complex.re h'; simp at this; linarith)
      (fun h' ↦ by have := congrArg Complex.re h'; simp at this; linarith)
    have hfe' : riemannZeta ρ = 2 * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w *
        Complex.cos ((π : ℂ) * w / 2) * riemannZeta w := by
      have h1 : 1 - w = ρ := by simp [w]
      simpa only [w, h1] using hfe
    rw [hfe'] at hζ
    have hcos : Complex.cos ((π : ℂ) * w / 2) ≠ 0 := by
      intro h0; rw [Complex.cos_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
      have him_k : ρ.im = 0 := by
        have h1 := congrArg Complex.im hk
        simpa [w, Complex.div_ofNat_im] using h1
      exact him_ne him_k
    have hpow_ne : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero
        (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne)
      (Complex.Gamma_ne_zero_of_re_pos (by linarith))) hcos)
      (riemannZeta_ne_zero_of_one_le_re (by linarith)) hζ
  · exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero hgt2 h hζ

/-- Pigeonhole choice of `T' ∈ [T, T + 1]` at distance `≥ 1 / (2 * (B.card + 2))` from `B`. -/
private lemma exists_mem_Icc_dist_ge (B : Finset ℝ) (T : ℝ) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ ∀ b ∈ B, 1 / (2 * (B.card + 2 : ℝ)) ≤ |T' - b| := by
  set M : ℕ := B.card + 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set B' := B.filter (fun b ↦ T ≤ b ∧ b < T + 1)
  let φ : ℝ → ℕ := fun b ↦ ⌊(b - T) * (M : ℝ)⌋₊
  have hmaps : ∀ b ∈ B', φ b ∈ Finset.range M := fun b hb ↦ by
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_range.mpr
      ((Nat.floor_lt (mul_nonneg (by linarith) hM_pos.le)).mpr (by nlinarith))
  have hlt : (B'.image φ).card < (Finset.range M).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_lt (by omega)
  obtain ⟨j, hj_rng, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hj_rng
  have hj1_le : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hj_rng
  set T' : ℝ := T + ((j : ℝ) + 1 / 2) / (M : ℝ)
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hfrac_pos : 0 < ((j : ℝ) + 1 / 2) / (M : ℝ) := div_pos (by linarith) hM_pos
  have hfrac_le : ((j : ℝ) + 1 / 2) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  refine ⟨T', by dsimp only [T']; linarith, by dsimp only [T']; linarith, fun b hb ↦ ?_⟩
  have hgoal : 1 / (2 * (M : ℝ)) ≤ |T' - b| := by
    by_cases hlo : b < T
    · have : 1 / (2 * (M : ℝ)) ≤ ((j : ℝ) + 1 / 2) / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hM_pos]; nlinarith
      exact (by dsimp only [T']; linarith : 1 / (2 * (M : ℝ)) ≤ T' - b).trans (le_abs_self _)
    · by_cases hhi : T + 1 ≤ b
      · have : ((j : ℝ) + 1 / 2) / (M : ℝ) + 1 / (2 * (M : ℝ)) ≤ 1 := by
          rw [show ((j : ℝ) + 1 / 2) / (M : ℝ) + 1 / (2 * (M : ℝ)) =
              ((j : ℝ) + 1) / (M : ℝ) by ring]
          exact (div_le_one hM_pos).mpr hj1_le
        have hge : 1 / (2 * (M : ℝ)) ≤ b - T' := by dsimp only [T']; linarith
        exact hge.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      · push Not at hlo hhi
        have hne : φ b ≠ j := fun h ↦
          hj_not (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hlo, hhi⟩, h⟩)
        have hfl_le : (φ b : ℝ) ≤ (b - T) * (M : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) hM_pos.le)
        have hfl_lt : (b - T) * (M : ℝ) < (φ b : ℝ) + 1 := Nat.lt_floor_add_one _
        rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
        · have hj1 : (φ b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt'
          have h1 : b - T < ((φ b : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr hfl_lt
          have h2 : ((φ b : ℝ) + 1) / (M : ℝ) + 1 / (2 * (M : ℝ)) ≤
              ((j : ℝ) + 1 / 2) / (M : ℝ) := by
            rw [show ((φ b : ℝ) + 1) / (M : ℝ) + 1 / (2 * (M : ℝ)) =
                ((φ b : ℝ) + 1 + 1 / 2) / (M : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
          exact (by dsimp only [T']; linarith : 1 / (2 * (M : ℝ)) ≤ T' - b).trans (le_abs_self _)
        · have hj1 : (j : ℝ) + 1 ≤ (φ b : ℝ) := by exact_mod_cast hgt'
          have h1 : (φ b : ℝ) / (M : ℝ) ≤ b - T := (div_le_iff₀ hM_pos).mpr hfl_le
          have h2 : ((j : ℝ) + 1 / 2) / (M : ℝ) + 1 / (2 * (M : ℝ)) ≤ (φ b : ℝ) / (M : ℝ) := by
            rw [show ((j : ℝ) + 1 / 2) / (M : ℝ) + 1 / (2 * (M : ℝ)) =
                ((j : ℝ) + 1) / (M : ℝ) by ring]
            exact div_le_div_of_nonneg_right hj1 hM_pos.le
          have hge : 1 / (2 * (M : ℝ)) ≤ b - T' := by dsimp only [T']; linarith
          exact hge.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  simpa only [M, Nat.cast_add, Nat.cast_ofNat] using hgoal

/-- Twin horizontal-line avoidance and bound for `logDeriv riemannZeta (σ ± T' * I - y * I)`. -/
lemma exists_twin_good_height_and_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (y T : ℝ), |y| + 12 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T' - y ∧ ρ.im ≠ -T' - y) ∧
        ∀ σ : ℝ, (-1 : ℝ) ≤ σ → σ ≤ 2 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I - (y : ℂ) * I)‖ ≤
            C * (Real.log (T + |y| + 7)) ^ 2 ∧
          ‖logDeriv riemannZeta ((σ : ℂ) - (T' : ℂ) * I - (y : ℂ) * I)‖ ≤
            C * (Real.log (T + |y| + 7)) ^ 2 := by
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  obtain ⟨C₀, hC₀, hgap_bd⟩ := norm_logDeriv_le_of_ball_gap
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tot : ℝ := C₀ + 2 * C₀ * (16 * C₂ + 4 / Real.log 2) + 1
  refine ⟨C_tot, by positivity, fun y T hT ↦ ?_⟩
  set S₁ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((T + 1 / 2 - y : ℝ) : ℂ) * I) 5
  set S₂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((-(T + 1 / 2) - y : ℝ) : ℂ) * I) 5
  set B : Finset ℝ := S₁.image (fun ρ ↦ ρ.im + y) ∪ S₂.image (fun ρ ↦ -ρ.im - y)
  obtain ⟨T', hT'lo, hT'hi, hgap⟩ := exists_mem_Icc_dist_ge B T
  set δ : ℝ := 1 / (2 * (B.card + 2 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hball_sub : ∀ (t s : ℝ), |s - t| ≤ 1 / 2 →
      RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s : ℂ) * I) 4 ⊆
      RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 5 := fun t s hst ρ hρ ↦ by
    obtain ⟨hb, hz⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
    refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hz⟩
    rw [mem_closedBall, dist_eq_norm] at hb ⊢
    have hdiff : ((2 : ℂ) + (s : ℂ) * I) - ((2 : ℂ) + (t : ℂ) * I) = ((s - t : ℝ) : ℂ) * I := by
      push_cast; ring
    have hnorm : ‖((2 : ℂ) + (s : ℂ) * I) - ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 / 2 := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hst
    calc ‖ρ - ((2 : ℂ) + (t : ℂ) * I)‖
        = ‖(ρ - ((2 : ℂ) + (s : ℂ) * I)) +
            (((2 : ℂ) + (s : ℂ) * I) - ((2 : ℂ) + (t : ℂ) * I))‖ := by ring_nf
      _ ≤ 4 + 1 / 2 := (norm_add_le _ _).trans (add_le_add hb hnorm)
      _ ≤ 5 := by norm_num
  have hcard5 : ∀ t : ℝ, 10 ≤ |t| →
      ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 5).card : ℝ) ≤
        4 * C₂ * Real.log (|t| + 6) := fun t ht ↦ by
    have hsub5 : RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 5 ⊆
        (RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t - 3 : ℝ) : ℂ) * I) 4 ∪
         RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4) ∪
        RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t + 3 : ℝ) : ℂ) * I) 4 := fun ρ hρ ↦ by
      obtain ⟨hb, hz⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
      rw [mem_closedBall, dist_eq_norm] at hb
      have him_abs : |ρ.im - t| ≤ 5 := by
        simpa using (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (t : ℂ) * I))).trans hb
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, _root_.riemannZeta₁_one] at hz; exact one_ne_zero hz
      have hζ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hz
      rw [abs_le] at him_abs
      have him_ne : ρ.im ≠ 0 := by
        intro h0
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at ht; linarith [him_abs.1]
        · rw [abs_of_neg ht0] at ht; linarith [him_abs.2]
      obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero hζ him_ne
      have hre_abs : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hmem4 : ∀ s : ℝ, |ρ.im - s| ≤ 2 →
          ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s : ℂ) * I) 4 := fun s hs ↦ by
        refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hz⟩
        rw [mem_closedBall, dist_eq_norm]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
            I_im, mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
          linarith)
      rcases le_or_gt ρ.im (t - 1) with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hmem4 (t - 3) (by rw [abs_le]; constructor <;> linarith [him_abs.1])))
      · rcases le_or_gt ρ.im (t + 1) with h2 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (hmem4 t (by rw [abs_le]; constructor <;> linarith)))
        · exact Finset.mem_union_right _
            (hmem4 (t + 3) (by rw [abs_le]; constructor <;> linarith [him_abs.2]))
    have hcard_4 : ∀ s : ℝ, ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s : ℂ) * I) 4).card : ℝ)
        ≤ C₂ * Real.log (|s| + 2) := fun s ↦ by
      have hle : (RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s : ℂ) * I) 4).card ≤
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s : ℂ) * I) 4,
            RiemannZeta.zetaZeroOrder ρ := by
        calc _ = ∑ _ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s : ℂ) * I) 4, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun ρ hρ ↦ Nat.pos_of_ne_zero fun h0 ↦
              (RiemannZeta.zetaZeroOrder_eq_zero_iff.mp h0)
                (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
      exact (Nat.cast_le.mpr hle).trans (hcnt s)
    have h1 : ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 5).card : ℝ) ≤
        ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t - 3 : ℝ) : ℂ) * I) 4).card : ℝ) +
        ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4).card : ℝ) +
        ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t + 3 : ℝ) : ℂ) * I) 4).card : ℝ) := by
      have := (Finset.card_le_card hsub5).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    have habs1 : |t - 3| ≤ |t| + 3 := by simpa using abs_sub t 3
    have habs2 : |t + 3| ≤ |t| + 3 := by simpa using abs_add_le t 3
    have hl1 : Real.log (|t - 3| + 2) ≤ Real.log (|t| + 6) :=
      Real.log_le_log (by positivity) (by linarith)
    have hl0 : Real.log (|t| + 2) ≤ Real.log (|t| + 6) :=
      Real.log_le_log (by positivity) (by linarith)
    have hl2 : Real.log (|t + 3| + 2) ≤ Real.log (|t| + 6) :=
      Real.log_le_log (by positivity) (by linarith)
    have hc1 : ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t - 3 : ℝ) : ℂ) * I) 4).card : ℝ) ≤
        C₂ * Real.log (|t| + 6) := (hcard_4 (t - 3)).trans (by gcongr)
    have hc0 : ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4).card : ℝ) ≤
        C₂ * Real.log (|t| + 6) := (hcard_4 t).trans (by gcongr)
    have hc2 : ((RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((t + 3 : ℝ) : ℂ) * I) 4).card : ℝ) ≤
        C₂ * Real.log (|t| + 6) := (hcard_4 (t + 3)).trans (by gcongr)
    have hpos_t : 0 ≤ C₂ * Real.log (|t| + 6) :=
      mul_nonneg hC₂.le (Real.log_nonneg (by linarith))
    linarith [h1, hc1, hc0, hc2, hpos_t]
  have hlog_ge2 : 2 ≤ Real.log (T + |y| + 7) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg y])]
    have hsq : Real.exp 2 < 10 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith [abs_nonneg y]
  have hinv_δ : 1 / δ ≤ (16 * C₂ + 4 / Real.log 2) * Real.log (T + |y| + 7) := by
    have hB_le : (B.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
      have := (Finset.card_union_le
          (Finset.image (fun ρ ↦ ρ.im + y) S₁) (Finset.image (fun ρ ↦ -ρ.im - y) S₂)).trans
        (add_le_add (Finset.card_image_le (s := S₁)) (Finset.card_image_le (s := S₂)))
      exact_mod_cast this
    have ht1_nn : 10 ≤ T + 1 / 2 - y := by linarith [le_abs_self y]
    have ht2_np : -(T + 1 / 2) - y ≤ -10 := by linarith [neg_abs_le y]
    have ht1 : 10 ≤ |T + 1 / 2 - y| := ht1_nn.trans (le_abs_self _)
    have ht2 : 10 ≤ |-(T + 1 / 2) - y| :=
      (by linarith : 10 ≤ -(-(T + 1 / 2) - y)).trans (neg_le_abs _)
    have h_abs1 : |T + 1 / 2 - y| + 6 ≤ T + |y| + 7 := by
      rw [abs_of_nonneg (by linarith)]; linarith [neg_abs_le y]
    have h_abs2 : |-(T + 1 / 2) - y| + 6 ≤ T + |y| + 7 := by
      rw [abs_of_nonpos (by linarith)]; linarith [le_abs_self y]
    have hl1 : Real.log (|T + 1 / 2 - y| + 6) ≤ Real.log (T + |y| + 7) :=
      Real.log_le_log (by positivity) h_abs1
    have hl2 : Real.log (|-(T + 1 / 2) - y| + 6) ≤ Real.log (T + |y| + 7) :=
      Real.log_le_log (by positivity) h_abs2
    have hS1 : (S₁.card : ℝ) ≤ 4 * C₂ * Real.log (T + |y| + 7) := (hcard5 _ ht1).trans (by gcongr)
    have hS2 : (S₂.card : ℝ) ≤ 4 * C₂ * Real.log (T + |y| + 7) := (hcard5 _ ht2).trans (by gcongr)
    have hlog2_le2 : Real.log 2 ≤ 2 := by
      have h2le : (2 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_one_gt_d9]
      exact (Real.log_le_log zero_lt_two h2le).trans_eq (Real.log_exp 2)
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (T + |y| + 7) := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; linarith [hlog_ge2, hlog2_le2]
    have h4_le : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log (T + |y| + 7) := by
      have : (4 / Real.log 2) * Real.log (T + |y| + 7) =
          4 * ((1 / Real.log 2) * Real.log (T + |y| + 7)) := by ring
      linarith
    have h2S : 2 * ((S₁.card : ℝ) + (S₂.card : ℝ)) ≤ 16 * C₂ * Real.log (T + |y| + 7) := by
      nlinarith [hS1, hS2]
    have h2B : 2 * ((B.card : ℝ) + 2) = 2 * (B.card : ℝ) + 4 := by ring
    dsimp only [δ]; rw [one_div_one_div]; linarith [hB_le, h2S, h4_le, h2B]
  have hmem_ball4 : ∀ (t : ℝ) (ρ : ℂ), 10 ≤ |t| → riemannZeta ρ = 0 → ρ.im = t →
      ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4 := fun t ρ ht hζ him ↦ by
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ
    obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero hζ
      (fun h0 ↦ by rw [← him, h0, abs_zero] at ht; linarith)
    refine RiemannZeta.mem_zetaZerosInClosedBall.mpr
      ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add, him,
        sub_self, abs_zero]; rw [abs_le]; constructor <;> linarith)
  have ht'1_nn : 10 ≤ T' - y := by linarith [le_abs_self y]
  have ht'2_np : -T' - y ≤ -10 := by linarith [neg_abs_le y]
  have hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T' - y ∧ ρ.im ≠ -T' - y := fun ρ hζ ↦
    ⟨fun h1 ↦ by
      have hρS₁ := hball_sub (T + 1 / 2 - y) (T' - y)
        (by rw [abs_le]; constructor <;> linarith)
        (hmem_ball4 (T' - y) ρ (ht'1_nn.trans (le_abs_self _)) hζ h1)
      have hg := hgap _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ρ, hρS₁, rfl⟩))
      rw [show T' - (ρ.im + y) = 0 by linarith, abs_zero] at hg; linarith,
     fun h2 ↦ by
      have hρS₂ := hball_sub (-(T + 1 / 2) - y) (-T' - y)
        (by rw [abs_le]; constructor <;> linarith) (hmem_ball4 (-T' - y) ρ
          ((by linarith : 10 ≤ -(-T' - y)).trans (neg_le_abs _)) hζ h2)
      have hg := hgap _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ρ, hρS₂, rfl⟩))
      rw [show T' - (-ρ.im - y) = 0 by linarith, abs_zero] at hg; linarith⟩
  have hbranch : ∀ (s₀ t' : ℝ), 10 ≤ |t'| → |t' - s₀| ≤ 1 / 2 →
      |t'| + 2 ≤ T + |y| + 7 →
      (∀ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (s₀ : ℂ) * I) 5, δ ≤ |t' - ρ.im|) →
      ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (t' : ℂ) * I)‖ ≤
          C_tot * (Real.log (T + |y| + 7)) ^ 2 := fun s₀ t' ht' hst' hlt' hgap' σ hσlo hσhi ↦ by
    have hl' : Real.log (|t'| + 2) ≤ Real.log (T + |y| + 7) :=
      Real.log_le_log (by positivity) hlt'
    have h1 := hgap_bd σ t' δ hσlo hσhi ht' hδ_pos fun ρ hρ ↦ hgap' ρ (hball_sub s₀ t' hst' hρ)
    have hpos_log : 0 ≤ Real.log (T + |y| + 7) := by linarith
    have hl_sq : Real.log (T + |y| + 7) ≤ (Real.log (T + |y| + 7)) ^ 2 := by nlinarith
    have h_inner : (C₀ + C₀ / δ) * Real.log (|t'| + 2) ≤
        (C₀ + C₀ / δ) * Real.log (T + |y| + 7) := by gcongr
    have h_prod : C₀ * (1 / δ) ≤ C₀ * ((16 * C₂ + 4 / Real.log 2) * Real.log (T + |y| + 7)) := by
      gcongr
    have h_div : C₀ / δ = C₀ * (1 / δ) := by ring
    have hle_ctot : C₀ + C₀ * (16 * C₂ + 4 / Real.log 2) ≤ C_tot := by
      dsimp only [C_tot]
      have hpos_term : 0 ≤ C₀ * (16 * C₂ + 4 / Real.log 2) := by positivity
      linarith
    have htot : (C₀ + C₀ / δ) * Real.log (|t'| + 2) ≤ C_tot * (Real.log (T + |y| + 7)) ^ 2 := by
      calc (C₀ + C₀ / δ) * Real.log (|t'| + 2)
          ≤ (C₀ + C₀ / δ) * Real.log (T + |y| + 7) := h_inner
        _ = (C₀ + C₀ * (1 / δ)) * Real.log (T + |y| + 7) := by rw [h_div]
        _ = C₀ * Real.log (T + |y| + 7) + (C₀ * (1 / δ)) * Real.log (T + |y| + 7) := by ring
        _ ≤ C₀ * (Real.log (T + |y| + 7)) ^ 2 +
              (C₀ * ((16 * C₂ + 4 / Real.log 2) * Real.log (T + |y| + 7))) *
                Real.log (T + |y| + 7) := by gcongr
        _ = (C₀ + C₀ * (16 * C₂ + 4 / Real.log 2)) * (Real.log (T + |y| + 7)) ^ 2 := by ring
        _ ≤ C_tot * (Real.log (T + |y| + 7)) ^ 2 :=
              mul_le_mul_of_nonneg_right hle_ctot (sq_nonneg _)
    exact h1.trans htot
  refine ⟨T', hT'lo, hT'hi, hno_zero, fun σ hσlo hσhi ↦ ⟨?_, ?_⟩⟩
  · rw [show (σ : ℂ) + (T' : ℂ) * I - (y : ℂ) * I = (σ : ℂ) + ((T' - y : ℝ) : ℂ) * I by
      push_cast; ring]
    refine hbranch (T + 1 / 2 - y) (T' - y) (ht'1_nn.trans (le_abs_self _))
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith [neg_abs_le y])
      (fun ρ hρ ↦ ?_) σ hσlo hσhi
    have hg := hgap _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩))
    rwa [show T' - (ρ.im + y) = (T' - y) - ρ.im by ring] at hg
  · rw [show (σ : ℂ) - (T' : ℂ) * I - (y : ℂ) * I = (σ : ℂ) + ((-T' - y : ℝ) : ℂ) * I by
      push_cast; ring]
    refine hbranch (-(T + 1 / 2) - y) (-T' - y)
      ((by linarith : 10 ≤ -(-T' - y)).trans (neg_le_abs _))
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith [le_abs_self y])
      (fun ρ hρ ↦ ?_) σ hσlo hσhi
    have hg := hgap _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩))
    rwa [show T' - (-ρ.im - y) = -((-T' - y) - ρ.im) by ring, abs_neg] at hg

end Papers.arxiv_2405_11084
