module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.Defs
public import Papers.arxiv_2404_17250.ShiftedPerron
public import Papers.arxiv_2404_17250.ContourShiftBounds
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Zero-Free Rectangle Bounds and Perron Approximations for `-ζ'/ζ` and `-L'/L`

This module formalizes Section 2 of Zhonghua Li and Shengbo Zhao,
*Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the $1$-Line*
(`arXiv:2404.17250v1`), proving both parts of Lemma 2.1 for the
Riemann zeta function and the repaired Part 1 of Lemma 2.2 for
Dirichlet $L$-functions modulo a prime $q \ge 3$ unconditionally under standard Lean axioms.

## Main declarations

- `exists_norm_logDeriv_riemannZeta_le_of_isZeroFreeRect`: vertical-strip upper bound
  `‖logDeriv riemannZeta (σ_A(T) + ξ * I)‖ ≤ C * Real.log t / (σ_A(T) - σ₀)` on
  `ξ ∈ [t - Y, t + Y]` inside a zero-free rectangle (Lemma 2.1, Part 1).
- `exists_norm_logDeriv_riemannZeta_add_truncVonMangoldtSum_le`: truncated von Mangoldt
  approximation for `-logDeriv riemannZeta (σ_A(T) + t * I)` obtained by shifting Perron's formula
  to `Re s = σ₁` inside the zero-free rectangle (Lemma 2.1, Part 2).
- `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect`: unrestricted vertical-strip upper bound
  `‖logDeriv χ.LFunction (σ_A(q) + ξ * I)‖ ≤ C * Real.log (q * (Y + 4)) / (σ_A(q) - σ₀)` for
  nonprincipal characters modulo prime `q ≥ 3` (repaired Lemma 2.2, Part 1).
- `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_le`: specialization of Lemma 2.2, Part 1
  under `Y ≤ 3 * q` recovering `C * Real.log q / (σ_A(q) - σ₀)`.
- `exists_norm_logDeriv_LFunction_strip_le`: auxiliary unrestricted strip bound reused in
  `ApproxLogDerivDirichlet` for the twisted truncated von Mangoldt approximation.
- `exists_lemma2_2_nonvacuous`: unconditional joint non-vacuity witness for Lemma 2.2, Parts 1
  and 2.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 2:
  - Lemma 2.1 (`\label{approximatezeta}`, lines 245–290), equations `\eqref{Perron}`,
    `\eqref{residue}`, `\eqref{tom}`, `\eqref{jerry}`.
  - Lemma 2.2 (`\label{approximateL}`, lines 294–309).

## Formalization Notes

See `README.md#formalization-notes` §2 regarding Lemma 2.2 (`PNMLB.tex:294-309`): line 307
cites `Koukoulopoulos2019, Lemma 11.4` with `O(log q)` rather than `O(log (q * (|ξ| + 2)))`, so
the literal `log q` conclusion fails when `Y` grows unboundedly relative to `q` (proved in
`ApproxLogDerivErratum`). Here `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect` proves the
unrestricted sharp repair with `log (q * (Y + 4))`, while
`exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_le` specializes to `Y ≤ 3 * q` with
`log q`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2404_17250

/-! ### 1. Vertical-Strip Logarithmic-Derivative Bounds in Zero-Free Rectangles -/

/-- Uniform strip bound `‖logDeriv riemannZeta (σ + ξ * I)‖ ≤ C * log t / (σ - σ₀)` for all
`σ ∈ (σ₀, 2]` and `ξ ∈ [t - Y - 1, t + Y + 1]` when `(σ₀, 1] × [t - Y - 2, t + Y + 2]` is
zero-free for `riemannZeta` and `1/2 ≤ σ₀ < 1`, `Y ≥ 3`, `t ≥ Y + 3`. -/
private lemma exists_norm_logDeriv_riemannZeta_strip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y t σ₀ σ ξ : ℝ},
      3 ≤ Y → Y + 3 ≤ t → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      σ₀ < σ → σ ≤ 2 →
      IsZeroFreeRectZeta σ₀ t Y →
      ξ ∈ Set.Icc (t - Y - 1) (t + Y + 1) →
      ‖logDeriv riemannZeta ((σ : ℂ) + (ξ : ℂ) * I)‖ ≤ C * Real.log t / (σ - σ₀) := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := (8 * C₁ + 2 + 8 * C₂) / Real.log 2
  refine ⟨K, by positivity, fun {Y t σ₀ σ ξ} hY ht hσ₀ hσ₀_lt1 hσ_lo hσ_hi hzf hξ ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (ξ : ℂ) * I
  set c : ℂ := (2 : ℂ) + (ξ : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = ξ := by simp [s]
  have hξ_lo : 2 ≤ ξ := by linarith [hξ.1]
  have hξ_hi : ξ ≤ 2 * t := by linarith [hξ.2]
  have ht6 : 6 ≤ t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogξ2_le : Real.log (|ξ| + 2) ≤ 4 * Real.log t := by
    rw [abs_of_pos (by linarith)]
    have h1 : ξ + 2 ≤ t ^ 4 := by
      have ht2 : 6 * t ≤ t ^ 2 := by nlinarith
      have ht4 : t ^ 2 ≤ t ^ 4 := by nlinarith
      linarith
    calc Real.log (ξ + 2) ≤ Real.log (t ^ 4) := Real.log_le_log (by linarith) h1
      _ = 4 * Real.log t := by rw [Real.log_pow]; norm_num
  have hlogt_ge2 : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two (by linarith)
  have h1_le_logt : (1 : ℝ) ≤ Real.log t / Real.log 2 := (one_le_div hlog2).mpr hlogt_ge2
  have hσ_sub_pos : 0 < σ - σ₀ := sub_pos.mpr hσ_lo
  have hσ_sub_le2 : σ - σ₀ ≤ 2 := by linarith
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsc : s - c = ((σ - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s, c]
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp [s] at this; linarith
  have hζs : riemannZeta s ≠ 0 := by
    rcases le_or_gt σ 1 with hle1 | hgt1
    · exact (isZeroFreeRectZeta_iff.mp hzf) s
        (by rw [hs_re]; exact hσ_lo) (by rw [hs_re]; exact hle1)
        (by rw [hs_im]; exact abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    · exact riemannZeta_ne_zero_of_one_lt_re (by rw [hs_re]; exact hgt1)
  have hpf_s := hpf ξ s hs_ball hs1 hζs
  have hinv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have him : |(s - 1).im| = ξ := by simp [s, abs_of_pos (by linarith : 0 < ξ)]
    calc (1 : ℝ) ≤ ξ := by linarith
      _ = |(s - 1).im| := him.symm
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have hsum_bd :
      ‖∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
        (8 * C₂ / Real.log 2) * Real.log t / (σ - σ₀) := by
    calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
            (2 / (σ - σ₀)) * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hρ_mem := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
          have hρ1 : ρ ≠ 1 := fun h ↦ by
            rw [h, riemannZeta₁_one] at hρ_mem; exact one_ne_zero hρ_mem.2
          have hζρ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hρ_mem.2
          have hρ_re_lt1 : ρ.re < 1 := by
            by_contra hge1; push Not at hge1
            exact riemannZeta_ne_zero_of_one_le_re hge1 hζρ
          have hρ_im_diff : |ρ.im - ξ| ≤ 4 := by
            have h1 : ‖ρ - c‖ ≤ 4 := by
              simpa only [mem_closedBall, dist_eq_norm] using hρ_mem.1
            have h2 := Complex.abs_im_le_norm (ρ - c)
            simp only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero,
              ofReal_re, I_im, mul_one, zero_add, add_zero] at h2
            linarith
          have hdist : (σ - σ₀) / 2 ≤ ‖s - ρ‖ := by
            rcases le_or_gt |ρ.im - ξ| 1 with him1 | him1
            · have hρ_im_t : |ρ.im - t| ≤ Y + 2 := by
                have hdiff := abs_le.mp him1
                have hξ_le := Set.mem_Icc.mp hξ
                exact abs_le.mpr ⟨by linarith [hdiff.1, hξ_le.1], by linarith [hdiff.2, hξ_le.2]⟩
              have hρ_not_gt : ¬ σ₀ < ρ.re := fun hgt ↦
                ((isZeroFreeRectZeta_iff.mp hzf) ρ hgt hρ_re_lt1.le hρ_im_t) hζρ
              have hre_ge : σ - ρ.re ≤ ‖s - ρ‖ := by
                have h1 := Complex.abs_re_le_norm (s - ρ)
                rw [sub_re, hs_re] at h1
                exact (le_abs_self _).trans h1
              linarith
            · have him_ge : |ρ.im - ξ| ≤ ‖s - ρ‖ := by
                have h1 := Complex.abs_im_le_norm (s - ρ)
                rw [sub_im, hs_im, abs_sub_comm] at h1
                exact h1
              linarith
          rw [norm_div, Complex.norm_natCast]
          calc (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖s - ρ‖
              ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) / ((σ - σ₀) / 2) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdist
            _ = (2 / (σ - σ₀)) * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
                field_simp [hσ_sub_pos.ne']
      _ = (2 / (σ - σ₀)) *
            ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
              RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ (2 / (σ - σ₀)) * (C₂ * Real.log (|ξ| + 2)) := by gcongr; exact hcnt ξ
      _ ≤ (2 / (σ - σ₀)) * (4 * C₂ * Real.log t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ ≤ (8 * C₂ / Real.log 2) * Real.log t / (σ - σ₀) := by
          have h1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
            rw [le_div_iff₀ hlog2, one_mul]; linarith [Real.log_two_lt_d9]
          have hnum : 8 * C₂ * Real.log t ≤ (8 * C₂ / Real.log 2) * Real.log t := by
            have : 8 * C₂ ≤ 8 * C₂ / Real.log 2 := by
              calc 8 * C₂ = (8 * C₂) * 1 := (mul_one _).symm
                _ ≤ (8 * C₂) * (1 / Real.log 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 8 * C₂ / Real.log 2 := by ring
            gcongr
          calc (2 / (σ - σ₀)) * (4 * C₂ * Real.log t)
              = (8 * C₂ * Real.log t) / (σ - σ₀) := by ring
            _ ≤ ((8 * C₂ / Real.log 2) * Real.log t) / (σ - σ₀) :=
                div_le_div_of_nonneg_right hnum hσ_sub_pos.le
  have htri : logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) -
      (s - 1)⁻¹ +
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) := by ring
  rw [htri]
  have hna := norm_add_le
    ((logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)) - (s - 1)⁻¹)
    (∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ))
  have hns := norm_sub_le
    (logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ))
    (s - 1)⁻¹
  have h1_scaled : 1 ≤ (2 / Real.log 2) * Real.log t / (σ - σ₀) := by
    rw [le_div_iff₀ hσ_sub_pos, one_mul, div_mul_eq_mul_div, le_div_iff₀ hlog2]
    have hmul : (σ - σ₀) / 2 ≤ Real.log t / Real.log 2 := by linarith
    have hmul' : (σ - σ₀) * Real.log 2 ≤ 2 * Real.log t := by
      have := (div_le_div_iff₀ zero_lt_two hlog2).mp hmul
      linarith
    linarith
  have hpf_scaled : C₁ * Real.log (|ξ| + 2) ≤ (8 * C₁ / Real.log 2) * Real.log t / (σ - σ₀) := by
    have h1 : C₁ * Real.log (|ξ| + 2) ≤ 4 * C₁ * Real.log t := by nlinarith
    have h2 : (1 : ℝ) ≤ (2 / Real.log 2) / (σ - σ₀) := by
      rw [le_div_iff₀ hσ_sub_pos, one_mul, le_div_iff₀ hlog2]
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      nlinarith
    calc C₁ * Real.log (|ξ| + 2) ≤ (4 * C₁ * Real.log t) * 1 := by linarith
      _ ≤ (4 * C₁ * Real.log t) * ((2 / Real.log 2) / (σ - σ₀)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (8 * C₁ / Real.log 2) * Real.log t / (σ - σ₀) := by ring
  have htot : (8 * C₁ / Real.log 2) * Real.log t / (σ - σ₀) +
      (2 / Real.log 2) * Real.log t / (σ - σ₀) +
      (8 * C₂ / Real.log 2) * Real.log t / (σ - σ₀) = K * Real.log t / (σ - σ₀) := by
    dsimp only [K]; ring
  linarith

/-- **Lemma 2.1, Part 1**: if the rectangle
`{s : σ₀ < Re s ≤ 1, |Im s - t| ≤ Y + 2}` is zero-free for `ζ(s)` with `1/2 ≤ σ₀ < σ_A(T)`,
`Y ≥ 3`, and `t ≥ Y + 3`, then `‖(ζ'/ζ)(σ_A(T) + iξ)‖ ≤ C * log t / (σ_A(T) - σ₀)` for every
`ξ ∈ [t - Y, t + Y]`. -/
theorem exists_norm_logDeriv_riemannZeta_le_of_isZeroFreeRect :
    ∃ C : ℝ, 0 < C ∧ ∀ {A T Y t σ₀ ξ : ℝ},
      0 < A → Real.exp (Real.exp 1) < T → 3 ≤ Y → Y + 3 ≤ t →
      1 / 2 ≤ σ₀ → σ₀ < sigmaNearOneZeta A T →
      IsZeroFreeRectZeta σ₀ t Y →
      ξ ∈ Set.Icc (t - Y) (t + Y) →
      ‖logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log t / (sigmaNearOneZeta A T - σ₀) := by
  obtain ⟨C, hC, hstrip⟩ := exists_norm_logDeriv_riemannZeta_strip_le
  refine ⟨C, hC, fun {A T Y t σ₀ ξ} hA hT hY ht hσ₀ hσ_lo hzf hξ ↦ ?_⟩
  have hT_e : Real.exp 1 < T :=
    lt_trans (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)) hT
  have hσ_lt1 : sigmaNearOneZeta A T < 1 := sigmaNearOneZeta_lt_one hA hT_e
  exact hstrip hY ht hσ₀ (lt_trans hσ_lo hσ_lt1) hσ_lo (by linarith) hzf
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- Uniform strip bound `‖logDeriv χ.LFunction (σ + ξ * I)‖ ≤ C * log (q * (Y + 4)) / (σ - σ₀)`
for a nonprincipal character `χ` modulo a prime `q ≥ 3`, `σ ∈ (σ₀, 2]`, `|t| ≤ 3 * q`, `3 ≤ Y`,
and `ξ ∈ [t - Y - 1, t + Y + 1]`, when `(σ₀, 1] × [t - Y - 2, t + Y + 2]` is zero-free for
`χ.LFunction`. -/
theorem exists_norm_logDeriv_LFunction_strip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q.Prime → χ ≠ 1 → ∀ {Y t σ₀ σ ξ : ℝ},
      3 ≤ Y → |t| ≤ 3 * (q : ℝ) → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      σ₀ < σ → σ ≤ 2 →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ξ ∈ Set.Icc (t - Y - 1) (t + Y + 1) →
      ‖logDeriv χ.LFunction ((σ : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) := by
  obtain ⟨C₁, hC₁, hpf⟩ :=
    DirichletCharacter.exists_norm_logDeriv_LFunction_sub_sum_le_of_dist
      (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C₂, hC₂, hcnt⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := (8 * C₁ + 8 * C₂) / Real.log 2
  refine ⟨K, by positivity,
    fun {q} _ χ hq hne {Y t σ₀ σ ξ} hY ht hσ₀ hσ₀_lt1 hσ_lo hσ_hi hzf hξ ↦ ?_⟩
  have hprim : χ.IsPrimitive := isPrimitive_of_ne_one_of_prime hq hne
  have hq3 : 3 ≤ q := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hqY_ge : (21 : ℝ) ≤ (q : ℝ) * (Y + 4) := by nlinarith
  have hlogqY_pos : 0 < Real.log ((q : ℝ) * (Y + 4)) := Real.log_pos (by linarith)
  have hlogqY_ge2 : Real.log 2 ≤ Real.log ((q : ℝ) * (Y + 4)) :=
    Real.log_le_log zero_lt_two (by linarith)
  set s : ℂ := (σ : ℂ) + (ξ : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = ξ := by simp [s]
  have hσ_sub_pos : 0 < σ - σ₀ := sub_pos.mpr hσ_lo
  have hσ_sub_le2 : σ - σ₀ ≤ 2 := by linarith
  have hLs : χ.LFunction s ≠ 0 := by
    rcases le_or_gt σ 1 with hle1 | hgt1
    · exact (isZeroFreeRectDirichlet_iff.mp hzf) s
        (by rw [hs_re]; exact hσ_lo) (by rw [hs_re]; exact hle1)
        (by rw [hs_im]; exact abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
        (by rw [hs_re]; exact hgt1.le)
  have htriv_dist : (1 / 2 : ℝ) ≤ ‖s - DirichletCharacter.trivialZeroPole χ‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (s - DirichletCharacter.trivialZeroPole χ))
    rw [sub_re, hs_re]
    rcases χ.even_or_odd with he | ho
    · rw [DirichletCharacter.trivialZeroPole_of_even he, zero_re, sub_zero,
        abs_of_pos (by linarith)]
      linarith
    · rw [DirichletCharacter.trivialZeroPole_of_odd ho, neg_re, one_re, sub_neg_eq_add,
        abs_of_pos (by linarith)]
      linarith
  have hξ_abs : |ξ| ≤ Y + 1 + 3 * (q : ℝ) := by
    have htri : |ξ| ≤ |ξ - t| + |t| := by simpa using abs_add_le (ξ - t) t
    have hξt : |ξ - t| ≤ Y + 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    linarith
  have hlog_qξ : Real.log ((q : ℝ) * (|ξ| + 4)) ≤ 4 * Real.log ((q : ℝ) * (Y + 4)) := by
    have hξ4_le : |ξ| + 4 ≤ (q : ℝ) * (Y + 4) := by
      have hnonneg : 0 ≤ ((q : ℝ) - 3) * (Y - 3) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hq_le : (q : ℝ) ≤ (q : ℝ) * (Y + 4) := by nlinarith
    have hprod_le : (q : ℝ) * (|ξ| + 4) ≤ ((q : ℝ) * (Y + 4)) ^ 2 := by
      nlinarith [hq_le, hξ4_le]
    have hlog2_le :
        Real.log ((q : ℝ) * (|ξ| + 4)) ≤ 2 * Real.log ((q : ℝ) * (Y + 4)) := by
      calc Real.log ((q : ℝ) * (|ξ| + 4))
          ≤ Real.log (((q : ℝ) * (Y + 4)) ^ 2) := Real.log_le_log (by positivity) hprod_le
        _ = 2 * Real.log ((q : ℝ) * (Y + 4)) := by rw [Real.log_pow]; norm_num
    linarith
  have hpf_s :=
    hpf χ hprim hne s (by rw [hs_re]; linarith) (by rw [hs_re]; exact hσ_hi) hLs htriv_dist
  rw [hs_im] at hpf_s
  have hsum_bd :
      ‖∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ ≤
        (8 * C₂ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) := by
    calc ‖∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
            (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
            ‖(DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
            (2 / (σ - σ₀)) * (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          obtain ⟨hLρ, _, hρ_le1, hρ_lo, hρ_hi⟩ :=
            (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
          have hρ_not_gt : ¬ σ₀ < ρ.re := fun hgt ↦
            ((isZeroFreeRectDirichlet_iff.mp hzf) ρ hgt hρ_le1.le
              (abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)) hLρ
          have hdist : (σ - σ₀) / 2 ≤ ‖s - ρ‖ := by
            have hre_ge : σ - ρ.re ≤ ‖s - ρ‖ := by
              have h1 := Complex.abs_re_le_norm (s - ρ)
              rw [sub_re, hs_re] at h1
              exact (le_abs_self _).trans h1
            linarith
          rw [norm_div, Complex.norm_natCast]
          calc (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ‖s - ρ‖
              ≤ (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) / ((σ - σ₀) / 2) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdist
            _ = (2 / (σ - σ₀)) * (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) := by
                field_simp [hσ_sub_pos.ne']
      _ = (2 / (σ - σ₀)) *
            (DirichletCharacter.dirichletZeroCount χ (ξ - 1) (ξ + 1) : ℝ) := by
          rw [← Finset.mul_sum, DirichletCharacter.dirichletZeroCount_def]; push_cast; rfl
      _ ≤ (2 / (σ - σ₀)) * (C₂ * Real.log ((q : ℝ) * (|ξ| + 4))) := by
          gcongr; exact hcnt χ hprim hne ξ
      _ ≤ (2 / (σ - σ₀)) * (4 * C₂ * Real.log ((q : ℝ) * (Y + 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ ≤ (8 * C₂ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) := by
          have h1 : (1 : ℝ) ≤ 1 / Real.log 2 := by
            rw [le_div_iff₀ hlog2, one_mul]; linarith [Real.log_two_lt_d9]
          have hnum : 8 * C₂ * Real.log ((q : ℝ) * (Y + 4)) ≤
              (8 * C₂ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) := by
            have : 8 * C₂ ≤ 8 * C₂ / Real.log 2 := by
              calc 8 * C₂ = (8 * C₂) * 1 := (mul_one _).symm
                _ ≤ (8 * C₂) * (1 / Real.log 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 8 * C₂ / Real.log 2 := by ring
            gcongr
          calc (2 / (σ - σ₀)) * (4 * C₂ * Real.log ((q : ℝ) * (Y + 4)))
              = (8 * C₂ * Real.log ((q : ℝ) * (Y + 4))) / (σ - σ₀) := by ring
            _ ≤ ((8 * C₂ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4))) / (σ - σ₀) :=
                div_le_div_of_nonneg_right hnum hσ_sub_pos.le
  have htri : logDeriv χ.LFunction s =
      (logDeriv χ.LFunction s -
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ)) +
      ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ) := by ring
  rw [htri]
  have hna := norm_add_le
    (logDeriv χ.LFunction s -
      ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (ξ - 1) (ξ + 1),
      (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) / (s - ρ))
  have hpf_scaled : C₁ * Real.log ((q : ℝ) * (|ξ| + 4)) ≤
      (8 * C₁ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) := by
    have h1 : C₁ * Real.log ((q : ℝ) * (|ξ| + 4)) ≤
        4 * C₁ * Real.log ((q : ℝ) * (Y + 4)) := by nlinarith
    have h2 : (1 : ℝ) ≤ (2 / Real.log 2) / (σ - σ₀) := by
      rw [le_div_iff₀ hσ_sub_pos, one_mul, le_div_iff₀ hlog2]
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      nlinarith
    calc C₁ * Real.log ((q : ℝ) * (|ξ| + 4))
        ≤ (4 * C₁ * Real.log ((q : ℝ) * (Y + 4))) * 1 := by linarith
      _ ≤ (4 * C₁ * Real.log ((q : ℝ) * (Y + 4))) * ((2 / Real.log 2) / (σ - σ₀)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (8 * C₁ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) := by ring
  have htot : (8 * C₁ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) +
      (8 * C₂ / Real.log 2) * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) =
      K * Real.log ((q : ℝ) * (Y + 4)) / (σ - σ₀) := by
    dsimp only [K]; ring
  linarith

/-- **Lemma 2.2, Part 1 (repaired unrestricted form)**: for a
nonprincipal character `χ` modulo a prime `q ≥ 3`, if `{s : σ₀ < Re s ≤ 1, |Im s - t| ≤ Y + 2}`
is zero-free for `L(s, χ)` with `1/2 ≤ σ₀ < σ_A(q)`, `3 ≤ Y`, and `|t| ≤ 3 * q`, then
`‖(L'/L)(σ_A(q) + iξ, χ)‖ ≤ C * log (q * (Y + 4)) / (σ_A(q) - σ₀)` for every `ξ ∈ [t - Y, t + Y]`.
(See `README.md#formalization-notes` §2 for why replacing `log q` by `log (q * (Y + 4))` or
restricting `Y ≤ 3 * q` is
necessary.) -/
theorem exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q.Prime → χ ≠ 1 → ∀ {A Y t σ₀ ξ : ℝ},
      0 < A → 3 ≤ Y → |t| ≤ 3 * (q : ℝ) →
      1 / 2 ≤ σ₀ → σ₀ < sigmaNearOneDirichlet A q →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ξ ∈ Set.Icc (t - Y) (t + Y) →
      ‖logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log ((q : ℝ) * (Y + 4)) / (sigmaNearOneDirichlet A q - σ₀) := by
  obtain ⟨C, hC, hstrip⟩ := exists_norm_logDeriv_LFunction_strip_le
  refine ⟨C, hC, fun {q} _ χ hq hne {A Y t σ₀ ξ} hA hY ht hσ₀ hσ_lo hzf hξ ↦ ?_⟩
  have hq3 : 3 ≤ q := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hσ_lt1 : sigmaNearOneDirichlet A q < 1 := sigmaNearOneDirichlet_lt_one hA hq3
  exact hstrip χ hq hne hY ht hσ₀ (lt_trans hσ_lo hσ_lt1) hσ_lo (by linarith) hzf
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- **Lemma 2.2, Part 1 (polynomial-height `Y ≤ 3 * q` specialization)**:
recovering the `C * log q / (σ_A(q) - σ₀)` bound of `PNMLB.tex:300` when `Y ≤ 3 * q`. -/
theorem exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q.Prime → χ ≠ 1 → ∀ {A Y t σ₀ ξ : ℝ},
      0 < A → 3 ≤ Y → Y ≤ 3 * (q : ℝ) → |t| ≤ 3 * (q : ℝ) →
      1 / 2 ≤ σ₀ → σ₀ < sigmaNearOneDirichlet A q →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ξ ∈ Set.Icc (t - Y) (t + Y) →
      ‖logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log (q : ℝ) / (sigmaNearOneDirichlet A q - σ₀) := by
  obtain ⟨C, hC, hgen⟩ := exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect
  refine ⟨4 * C, by positivity, fun {q} _ χ hq hne {A Y t σ₀ ξ} hA hY hYq ht hσ₀ hσ_lo hzf hξ ↦ ?_⟩
  have hq3 : 3 ≤ q := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hσ_pos : 0 < sigmaNearOneDirichlet A q - σ₀ := sub_pos.mpr hσ_lo
  have hlog_le : Real.log ((q : ℝ) * (Y + 4)) ≤ 4 * Real.log (q : ℝ) := by
    have hq2 : 3 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hq3' : 9 * (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
    have hprod_le : (q : ℝ) * (Y + 4) ≤ (q : ℝ) ^ 4 := by nlinarith [sq_nonneg (q : ℝ)]
    calc Real.log ((q : ℝ) * (Y + 4)) ≤ Real.log ((q : ℝ) ^ 4) :=
          Real.log_le_log (by positivity) hprod_le
      _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have hbound := hgen χ hq hne hA hY ht hσ₀ hσ_lo hzf hξ
  calc ‖logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (ξ : ℂ) * I)‖
      ≤ C * Real.log ((q : ℝ) * (Y + 4)) / (sigmaNearOneDirichlet A q - σ₀) := hbound
    _ ≤ C * (4 * Real.log (q : ℝ)) / (sigmaNearOneDirichlet A q - σ₀) := by gcongr
    _ = (4 * C) * Real.log (q : ℝ) / (sigmaNearOneDirichlet A q - σ₀) := by ring

/-- Joint non-vacuity witness for Lemma 2.2, Parts 1 and 2:
there exist `q`, `χ : DirichletCharacter ℂ q`, `A, Y, t, σ₀, σ₁, ξ` satisfying all standing
and local hypotheses of Lemma 2.2 unconditionally under standard Lean axioms. -/
theorem exists_lemma2_2_nonvacuous :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q)
      (A Y t σ₀ σ₁ ξ : ℝ),
      q.Prime ∧ χ ≠ 1 ∧ 0 < A ∧ 3 ≤ Y ∧ Y ≤ 3 * (q : ℝ) ∧ |t| ≤ 3 * (q : ℝ) ∧
      1 / 2 ≤ σ₀ ∧ σ₀ < σ₁ ∧ σ₁ < sigmaNearOneDirichlet A q ∧
      IsZeroFreeRectDirichlet χ σ₀ t Y ∧ ξ ∈ Set.Icc (t - Y) (t + Y) := by
  obtain ⟨χ, hχ⟩ := nonprincipalFinset_nonempty (by norm_num : 3 ≤ 3)
  rw [mem_nonprincipalFinset] at hχ
  set K : Set ℂ := Set.Icc (1 / 2 : ℝ) 1 ×ℂ Set.Icc (-5 : ℝ) 5
  have hK_cpt : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hZ_fin : (K ∩ {ρ : ℂ | χ.LFunction ρ = 0}).Finite :=
    DirichletCharacter.finite_inter_LFunction_zeros hχ hK_cpt
  set Z : Finset ℂ := hZ_fin.toFinset
  have hZ_lt1 : ∀ ρ ∈ Z, ρ.re < 1 := fun ρ hρ ↦ by
    have hm := hZ_fin.mem_toFinset.mp hρ
    have hre_le : ρ.re ≤ 1 := (Complex.mem_reProdIm.mp hm.1).1.2
    rcases lt_or_eq_of_le hre_le with hlt | heq
    · exact hlt
    · exfalso
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) heq.ge hm.2
  obtain ⟨σ₀, hσ₀_lo, hσ₀_lt1, hσ₀_zero⟩ :
      ∃ σ₀ : ℝ, 1 / 2 ≤ σ₀ ∧ σ₀ < 1 ∧ ∀ ρ ∈ Z, ρ.re ≤ σ₀ := by
    rcases Z.eq_empty_or_nonempty with hZ_emp | hZ_ne
    · refine ⟨1 / 2, le_rfl, by norm_num, fun ρ hρ ↦ by simp [hZ_emp] at hρ⟩
    · set m : ℝ := Z.sup' hZ_ne Complex.re
      have hm_lt1 : m < 1 := (Finset.sup'_lt_iff hZ_ne).mpr hZ_lt1
      refine ⟨max (1 / 2) m, le_max_left _ _, max_lt (by norm_num) hm_lt1, fun ρ hρ ↦ ?_⟩
      exact (Finset.le_sup' Complex.re hρ).trans (le_max_right _ _)
  have h3_gt : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hL₂_pos : 0 < iterLog2 (3 : ℝ) := iterLog2_pos h3_gt
  set A : ℝ := ((1 - σ₀) / 2) * iterLog2 (3 : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hσA_eq : sigmaNearOneDirichlet A 3 = (1 + σ₀) / 2 := by
    rw [sigmaNearOneDirichlet_def]
    dsimp only [A]
    have hne : iterLog2 (3 : ℝ) ≠ 0 := hL₂_pos.ne'
    field_simp [hne]
    ring
  set σ₁ : ℝ := (σ₀ + sigmaNearOneDirichlet A 3) / 2
  refine ⟨3, inferInstance, χ, A, 3, 0, σ₀, σ₁, 0, Nat.prime_three, hχ, hA_pos, le_rfl,
    by norm_num, by norm_num, hσ₀_lo, by dsimp only [σ₁]; linarith [hσA_eq],
    by dsimp only [σ₁]; linarith [hσA_eq], ?_, by norm_num⟩
  rw [isZeroFreeRectDirichlet_iff]
  intro s hs_lo hs_hi hs_im hLs0
  have hs_K : s ∈ K := by
    rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]
    have him := abs_le.mp (by simpa only [sub_zero] using hs_im)
    exact ⟨⟨by linarith, hs_hi⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩
  have hs_Z : s ∈ Z := hZ_fin.mem_toFinset.mpr ⟨hs_K, hLs0⟩
  linarith [hσ₀_zero s hs_Z]

/-! ### 2. Main Approximation Theorems (Lemma 2.1, Part 2) -/

/-- **Lemma 2.1, Part 2**: if the rectangle
`{s : σ₀ < Re s ≤ 1, |Im s - t| ≤ Y + 2}` is zero-free for `ζ(s)` with
`1/2 ≤ σ₀ < σ₁ < σ_A(T)`, `Y ≥ 3`, and `t ≥ Y + 3`, then
`‖-logDeriv riemannZeta (σ_A(T) + it) - truncVonMangoldtSum Y (σ_A(T)) t‖` is bounded by
`C * (log t / (σ₁ - σ₀)) * Y^(σ₁ - σ_A(T)) * log (Y / (σ_A(T) - σ₁))`. -/
theorem exists_norm_logDeriv_riemannZeta_add_truncVonMangoldtSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A T Y t σ₀ σ₁ : ℝ},
      0 < A → Real.exp (Real.exp 1) < T → 3 ≤ Y → Y + 3 ≤ t →
      1 / 2 ≤ σ₀ → σ₀ < σ₁ → σ₁ < sigmaNearOneZeta A T →
      IsZeroFreeRectZeta σ₀ t Y →
      ‖-logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * I) -
          truncVonMangoldtSum Y (sigmaNearOneZeta A T) t‖ ≤
        C * (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - sigmaNearOneZeta A T) *
          Real.log (Y / (sigmaNearOneZeta A T - σ₁)) := by
  obtain ⟨C_strip, hC_strip, hstrip⟩ := exists_norm_logDeriv_riemannZeta_strip_le
  obtain ⟨C_perr, hC_perr, hperr⟩ := exists_shifted_perron_vonMangoldt_le
  set K : ℝ := 64 * C_perr + (16 * Real.exp 1 / π) * C_strip
  refine ⟨K, by positivity, fun {A T Y t σ₀ σ₁} hA hT hY ht hσ₀ hσ₀₁ hσ₁ hzf ↦ ?_⟩
  set σ : ℝ := sigmaNearOneZeta A T
  have hT_e : Real.exp 1 < T :=
    lt_trans (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)) hT
  have hσ_lt1 : σ < 1 := sigmaNearOneZeta_lt_one hA hT_e
  have hσ_pos : 0 < σ := by linarith
  set Y₀ : ℝ := (⌊Y⌋₊ : ℝ) + 1 / 2
  set c' : ℝ := 1 - σ + 1 / Real.log Y₀
  have hY₀_lo : (7 / 2 : ℝ) ≤ Y₀ := by
    have hm3 : (3 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.le_floor hY)
    dsimp only [Y₀]; linarith
  have hY₀_pos : 0 < Y₀ := by linarith
  have hY₀_ge_half : Y / 2 ≤ Y₀ := by
    have : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    dsimp only [Y₀]; linarith
  have hY₀_le_add1 : Y₀ ≤ Y + 1 := by
    have : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
    dsimp only [Y₀]; linarith
  have hlogY₀_ge1 : 1 ≤ Real.log Y₀ := by
    have h1 := Real.log_le_log (Real.exp_pos 1)
      (le_trans (by linarith [Real.exp_one_lt_d9]) hY₀_lo)
    rwa [Real.log_exp] at h1
  have hlogY₀_pos : 0 < Real.log Y₀ := by linarith
  have hperron_1 := hperr (1 : DirichletCharacter ℂ 1) (Y := Y) (σ := σ) (t := t) hY hσ_pos hσ_lt1
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (Λ n : ℂ) * (1 : DirichletCharacter ℂ 1) n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
        truncVonMangoldtSum Y σ t := by
    rw [truncVonMangoldtSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 : (1 : DirichletCharacter ℂ 1) n = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1))
    rw [h1, mul_one]
  have hL_mod1 :
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    @DirichletCharacter.LFunction_modOne_eq 1
  rw [hsum_eq, hL_mod1] at hperron_1
  dsimp only at hperron_1
  set s₀ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set g : ℂ → ℂ := fun w ↦ -logDeriv riemannZeta (s₀ + w)
  set U : Set ℂ := Set.Ioo (σ₀ - σ) (c' + 1) ×ℂ Set.Ioo (-(Y₀ + 1)) (Y₀ + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub :
      Complex.Rectangle (((σ₁ - σ : ℝ) : ℂ) - (Y₀ : ℂ) * I) ((c' : ℂ) + (Y₀ : ℂ) * I) ⊆ U := by
    intro w hw
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hw
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add, zero_sub] at hw
    rw [Set.uIcc_of_le (by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]),
      Set.uIcc_of_le (by linarith)] at hw
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hg_diff : DifferentiableOn ℂ g U := fun w hwU ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hwU
    have hsw_re : (s₀ + w).re = σ + w.re := by simp [s₀]
    have hsw_im : (s₀ + w).im = t + w.im := by simp [s₀]
    have hsw_ne1 : s₀ + w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; rw [hsw_im, one_im] at this; linarith [hwU.2.1]
    have hζ_ne : riemannZeta (s₀ + w) ≠ 0 := by
      rcases le_or_gt (σ + w.re) 1 with hle1 | hgt1
      · exact (isZeroFreeRectZeta_iff.mp hzf) (s₀ + w) (by rw [hsw_re]; linarith [hwU.1.1])
          (by rw [hsw_re]; exact hle1)
          (by rw [hsw_im]; exact abs_le.mpr ⟨by linarith [hwU.2.1], by linarith [hwU.2.2]⟩)
      · exact riemannZeta_ne_zero_of_one_lt_re (by rw [hsw_re]; exact hgt1)
    have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ s₀ + z) w := differentiableAt_id.const_add s₀
    have hζ_diffOn : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz ↦
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hζ_ana : AnalyticAt ℂ riemannZeta (s₀ + w) :=
      hζ_diffOn.analyticAt (isOpen_compl_singleton.mem_nhds hsw_ne1)
    have hd_log :=
      (AnalyticAt.logDeriv hζ_ana hζ_ne).differentiableAt
    exact ((hd_log.comp w hcomp).neg).differentiableWithinAt
  have hshift := rect_contour_shift_simple_pole hY₀_pos (sub_neg.mpr hσ₁)
    (by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]) U hU_open hRect_sub hg_diff
  have hperron_int_eq :
      (∫ u in (-Y₀)..Y₀, (-logDeriv riemannZeta (((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I)) *
        TauCeti.perronIntegrand Y₀ c' u) =
      ∫ u in (-Y₀)..Y₀, (g ((c' : ℂ) + (u : ℂ) * I) * (Y₀ : ℂ) ^ ((c' : ℂ) + (u : ℂ) * I) /
        ((c' : ℂ) + (u : ℂ) * I)) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g]
    rw [TauCeti.perronIntegrand_def, mul_div_assoc]
    have harg : s₀ + ((c' : ℂ) + (u : ℂ) * I) =
        ((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I := by
      simp only [s₀, ofReal_add]; ring
    rw [harg]
  rw [hperron_int_eq, hshift] at hperron_1
  have hg0 : g 0 = -logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) := by simp [g, s₀]
  rw [hg0] at hperron_1
  have hg_cont : ContinuousOn g (Set.Icc (σ₁ - σ) c' ×ℂ Set.Icc (-Y₀) Y₀) :=
    hg_diff.continuousOn.mono fun w hw ↦ hRect_sub (by
      rw [Complex.Rectangle, Complex.mem_reProdIm]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, sub_im, add_im, mul_im, zero_add, zero_sub]
      rw [Set.uIcc_of_le (by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]),
        Set.uIcc_of_le (by linarith)]
      have hwm := Complex.mem_reProdIm.mp hw
      exact ⟨by simpa using hwm.1, hwm.2⟩)
  have hg_bd : ∀ x u : ℝ, x ∈ Set.Icc (σ₁ - σ) c' → u ∈ Set.Icc (-Y₀) Y₀ →
      ‖g ((x : ℂ) + (u : ℂ) * I)‖ ≤ C_strip * Real.log t / (σ + x - σ₀) := by
    intro x u hx hu
    have hsw : s₀ + ((x : ℂ) + (u : ℂ) * I) = ((σ + x : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I := by
      simp [s₀]; ring
    dsimp only [g]; rw [hsw, norm_neg]
    have hc'_le : σ + c' ≤ 2 := by
      have hinv1 : 1 / Real.log Y₀ ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ hlogY₀_ge1
      dsimp only [c']; linarith
    have hx_le := Set.mem_Icc.mp hx
    exact hstrip hY ht hσ₀ (by linarith) (by linarith [hx_le.1]) (by linarith [hx_le.2]) hzf
      ⟨by linarith [(Set.mem_Icc.mp hu).1], by linarith [(Set.mem_Icc.mp hu).2]⟩
  have hedges := norm_rect_contour_shift_edges_le (B := C_strip * Real.log t)
    (by linarith) (by linarith) hσ₀₁ hσ₁ hσ_lt1 (by
      have : 0 < Real.log t := Real.log_pos (by linarith)
      positivity) hg_cont hg_bd
  have hY₀_exp_le : Y₀ ^ (σ₁ - σ) ≤ 2 * Y ^ (σ₁ - σ) := by
    have h1 : Y₀ ^ (σ₁ - σ) ≤ (Y / 2) ^ (σ₁ - σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hY₀_ge_half (by linarith)
    have h2 : (Y / 2) ^ (σ₁ - σ) = Y ^ (σ₁ - σ) / (2 : ℝ) ^ (σ₁ - σ) :=
      Real.div_rpow (by positivity) zero_le_two (z := σ₁ - σ)
    have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (σ₁ - σ) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (σ₁ - σ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [h2] at h1
    calc Y₀ ^ (σ₁ - σ) ≤ Y ^ (σ₁ - σ) / (2 : ℝ) ^ (σ₁ - σ) := h1
      _ ≤ Y ^ (σ₁ - σ) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
      _ = 2 * Y ^ (σ₁ - σ) := by ring
  have hlog_ratio_le : Real.log (Y₀ / (σ - σ₁)) ≤ 2 * Real.log (Y / (σ - σ₁)) := by
    have h1 : Y₀ / (σ - σ₁) ≤ (Y / (σ - σ₁)) ^ 2 := by
      have hratio_ge3 : 3 ≤ Y / (σ - σ₁) := by
        rw [le_div_iff₀ (sub_pos.mpr hσ₁)]; nlinarith
      calc Y₀ / (σ - σ₁) ≤ (Y + 1) / (σ - σ₁) := by gcongr
        _ ≤ 2 * (Y / (σ - σ₁)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (Y / (σ - σ₁)) ^ 2 := by nlinarith
    calc Real.log (Y₀ / (σ - σ₁)) ≤ Real.log ((Y / (σ - σ₁)) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (Y / (σ - σ₁)) := by rw [Real.log_pow]; norm_num
  have hperr_dom : C_perr * Y ^ (-σ) * (Real.log Y) ^ 2 ≤
      (64 * C_perr) * (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) := by
    have hY_split : Y ^ (-σ) = Y ^ (σ₁ - σ) * Y ^ (-σ₁) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hYσ₁_le64 : Y ^ (-σ₁) * (Real.log Y) ^ 2 ≤ 64 := by
      have h8 : Real.log Y ≤ 8 * Y ^ (1 / 8 : ℝ) := by
        have hy8 : 0 < Y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have h := Real.log_le_sub_one_of_pos hy8
        rw [Real.log_rpow (by linarith)] at h; linarith
      have hsq8 : (Real.log Y) ^ 2 ≤ 64 * Y ^ (1 / 4 : ℝ) := by
        calc (Real.log Y) ^ 2 ≤ (8 * Y ^ (1 / 8 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h8 2
          _ = 64 * (Y ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 64 * Y ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hY_half : Y ^ (-σ₁) ≤ Y ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hY14 : Y ^ (-1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < Y) (-1 / 2 : ℝ),
        Real.rpow_pos_of_pos (by linarith : 0 < Y) (1 / 4 : ℝ)]
    have hlogt_div : (1 : ℝ) ≤ Real.log t / (σ₁ - σ₀) := by
      rw [le_div_iff₀ (sub_pos.mpr hσ₀₁), one_mul]
      have h1 : Real.exp 1 ≤ t := le_trans (by linarith [Real.exp_one_lt_d9]) ht
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rw [Real.log_exp] at h2; linarith
    have hlog_rat : (1 : ℝ) ≤ Real.log (Y / (σ - σ₁)) := by
      have h1 : Real.exp 1 ≤ Y / (σ - σ₁) := by
        rw [le_div_iff₀ (sub_pos.mpr hσ₁)]; nlinarith [Real.exp_one_lt_d9]
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    rw [hY_split]
    calc C_perr * (Y ^ (σ₁ - σ) * Y ^ (-σ₁)) * (Real.log Y) ^ 2
        = C_perr * Y ^ (σ₁ - σ) * (Y ^ (-σ₁) * (Real.log Y) ^ 2) := by ring
      _ ≤ C_perr * Y ^ (σ₁ - σ) * 64 := by gcongr
      _ = (64 * C_perr) * 1 * Y ^ (σ₁ - σ) * 1 := by ring
      _ ≤ (64 * C_perr) * (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
            Real.log (Y / (σ - σ₁)) := by gcongr
  set F : ℂ → ℂ := fun w ↦ g w * (Y₀ : ℂ) ^ w / w
  have hcomb : ‖-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) - truncVonMangoldtSum Y σ t‖ ≤
      (64 * C_perr + (16 * Real.exp 1 / π) * C_strip) *
        (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) := by
    have htri := norm_add_le
      (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) +
          (2 * (π : ℂ) * I)⁻¹ *
            ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
             (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
             I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I))))
      ((2 * (π : ℂ) * I)⁻¹ *
        ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
         (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
         I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)))
    have hneg_edges :
        ‖(2 * (π : ℂ) * I)⁻¹ *
          ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
           (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
           I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I))‖ ≤
        (16 * Real.exp 1 / π) * C_strip *
          (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) := by
      have heq_I : (2 * (π : ℂ) * I)⁻¹ = (-I) * ((2 * π : ℝ) : ℂ)⁻¹ := by
        push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; simp [Complex.I_sq]
      rw [heq_I, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      calc ‖((2 * π : ℝ) : ℂ)⁻¹‖ *
              ‖(∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
               (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
               I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖
          = (2 * π)⁻¹ *
              ‖(∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
               (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
               I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ (4 * Real.exp 1 / π) * (C_strip * Real.log t / (σ₁ - σ₀)) * Y₀ ^ (σ₁ - σ) *
              Real.log (Y₀ / (σ - σ₁)) := by
            dsimp only at hedges
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity)] at hedges
            exact hedges
        _ ≤ (4 * Real.exp 1 / π) * (C_strip * Real.log t / (σ₁ - σ₀)) * (2 * Y ^ (σ₁ - σ)) *
              (2 * Real.log (Y / (σ - σ₁))) := by
            have h1 : 0 ≤ (4 * Real.exp 1 / π) * (C_strip * Real.log t / (σ₁ - σ₀)) :=
              mul_nonneg (by positivity) (div_nonneg (mul_nonneg hC_strip.le
                (Real.log_nonneg (by linarith))) (sub_pos.mpr hσ₀₁).le)
            have h2 : 0 ≤ Real.log (Y₀ / (σ - σ₁)) :=
              Real.log_nonneg ((one_le_div (sub_pos.mpr hσ₁)).mpr (by linarith))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hY₀_exp_le h1) hlog_ratio_le h2
              (mul_nonneg h1 (by positivity))
        _ = (16 * Real.exp 1 / π) * C_strip *
              (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) := by ring
    have hrew : -logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) - truncVonMangoldtSum Y σ t =
        (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) +
          (2 * (π : ℂ) * I)⁻¹ *
            ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
             (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
             I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)) -
          truncVonMangoldtSum Y σ t) -
        ((2 * (π : ℂ) * I)⁻¹ *
          ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
           (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
           I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I))) := by ring
    rw [hrew]
    rw [norm_sub_rev] at hperron_1
    have hsum_le :
        C_perr * Y ^ (-σ) * (Real.log Y) ^ 2 +
          ‖(2 * (π : ℂ) * I)⁻¹ *
            ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
             (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
             I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I))‖ ≤
        (64 * C_perr + (16 * Real.exp 1 / π) * C_strip) *
          (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) := by
      have hid :
          (64 * C_perr) * (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) +
          (16 * Real.exp 1 / π) * C_strip *
            (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) =
          (64 * C_perr + (16 * Real.exp 1 / π) * C_strip) *
            (Real.log t / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) * Real.log (Y / (σ - σ₁)) := by ring
      linarith [hperr_dom, hneg_edges]
    exact (norm_sub_le _ _).trans ((add_le_add hperron_1 le_rfl).trans hsum_le)
  exact hcomb

end Papers.arxiv_2404_17250
