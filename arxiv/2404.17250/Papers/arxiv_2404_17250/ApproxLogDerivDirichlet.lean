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

public import Papers.arxiv_2404_17250.ApproxLogDeriv

import Papers.arxiv_2404_17250.ShiftedPerron
import Papers.arxiv_2404_17250.ContourShiftBounds
import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Truncated von Mangoldt Approximation for Dirichlet `L`-Functions Near the `1`-Line

This module completes the formalization of Section 2 of Zhonghua Li
and Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`), proving the repaired Part 2 of Lemma 2.2
for nonprincipal Dirichlet characters modulo a prime $q \ge 3$ unconditionally in Lean with standard
axioms.

## Main declarations

- `exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le`: unrestricted twisted truncated
  von Mangoldt approximation for `-logDeriv χ.LFunction (σ_A(q) + it)` inside a zero-free
  rectangle with `Real.log (q * (Y + 4))` (repaired Lemma 2.2, Part 2).
- `exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le_of_le`: specialization under
  `Y ≤ 3 * q` recovering the paper's `Real.log q` bound for Section 5.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 2, Lemma 2.2 (lines 294–309).

## Formalization Notes

See `README.md#formalization-notes` §2 regarding Lemma 2.2 (`PNMLB.tex:294-309`): because
line 307 cites `Koukoulopoulos2019, Lemma 11.4` with `O(log q)` in place of
`O(log (q * (|ξ| + 2)))`, the unrestricted Lemma 2.2 proof replaces `log q` by
`log (q * (Y + 4))` (removing the unassumed `Y ≤ 3 * q` restriction), while
`exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le_of_le` retains the `log q`
conclusion when `Y ≤ 3 * q` (as used in `DirichletNearOneOmega`). See also
`ApproxLogDerivErratum` for the formal disproof of the literal unrestricted `log q` Part 1
statement.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-- **Lemma 2.2, Part 2 (repaired unrestricted form)**: for a
nonprincipal character `χ` modulo a prime `q ≥ 3`, if `{s : σ₀ < Re s ≤ 1, |Im s - t| ≤ Y + 2}`
is zero-free for `L(s, χ)` with `1/2 ≤ σ₀ < σ₁ < σ_A(q)`, `3 ≤ Y`, and `|t| ≤ 3 * q`, then
`‖-logDeriv χ.LFunction (σ_A(q) + it) - truncVonMangoldtTwistSum χ Y (σ_A(q)) t‖` is bounded by
`C * (log (q * (Y + 4)) / (σ₁ - σ₀)) * Y^(σ₁ - σ_A(q)) * log (Y / (σ_A(q) - σ₁))`. -/
theorem exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q.Prime → χ ≠ 1 → ∀ {A Y t σ₀ σ₁ : ℝ},
      0 < A → 3 ≤ Y → |t| ≤ 3 * (q : ℝ) →
      1 / 2 ≤ σ₀ → σ₀ < σ₁ → σ₁ < sigmaNearOneDirichlet A q →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ‖-logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (t : ℂ) * I) -
          truncVonMangoldtTwistSum χ Y (sigmaNearOneDirichlet A q) t‖ ≤
        C * (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := by
  obtain ⟨C_strip, hC_strip, hstrip⟩ := exists_norm_logDeriv_LFunction_strip_le
  obtain ⟨C_perr, hC_perr, hperr⟩ := exists_shifted_perron_vonMangoldt_le
  set K : ℝ := 64 * C_perr + (16 * Real.exp 1 / π) * C_strip
  refine ⟨K, by positivity, fun {q} _ χ hq hne {A Y t σ₀ σ₁} hA hY ht hσ₀ hσ₀₁ hσ₁ hzf ↦ ?_⟩
  have hq3 : 3 ≤ q := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hqY_ge : (21 : ℝ) ≤ (q : ℝ) * (Y + 4) := by nlinarith
  set σ : ℝ := sigmaNearOneDirichlet A q
  have hσ_lt1 : σ < 1 := sigmaNearOneDirichlet_lt_one hA hq3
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
  have hperron_1 :
      ‖truncVonMangoldtTwistSum χ Y σ t -
        ((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ u in (-Y₀)..Y₀, (-logDeriv χ.LFunction (((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I)) *
            TauCeti.perronIntegrand Y₀ c' u)‖ ≤
        C_perr * Y ^ (-σ) * (Real.log Y) ^ 2 := by
    rw [truncVonMangoldtTwistSum_def]
    exact hperr χ (Y := Y) (σ := σ) (t := t) hY hσ_pos hσ_lt1
  set s₀ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set g : ℂ → ℂ := fun w ↦ -logDeriv χ.LFunction (s₀ + w)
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
    have hL_ne : χ.LFunction (s₀ + w) ≠ 0 := by
      rcases le_or_gt (σ + w.re) 1 with hle1 | hgt1
      · exact (isZeroFreeRectDirichlet_iff.mp hzf) (s₀ + w)
          (by rw [hsw_re]; linarith [hwU.1.1]) (by rw [hsw_re]; exact hle1)
          (by rw [hsw_im]; exact abs_le.mpr ⟨by linarith [hwU.2.1], by linarith [hwU.2.2]⟩)
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
          (by rw [hsw_re]; exact hgt1.le)
    have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ s₀ + z) w := differentiableAt_id.const_add s₀
    have hd_log := (AnalyticAt.logDeriv
      ((DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticAt
        (isOpen_univ.mem_nhds (Set.mem_univ _)))
      hL_ne).differentiableAt
    exact ((hd_log.comp w hcomp).neg).differentiableWithinAt
  have hshift := rect_contour_shift_simple_pole hY₀_pos (sub_neg.mpr hσ₁)
    (by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]) U hU_open hRect_sub hg_diff
  set F : ℂ → ℂ := fun w ↦ g w * (Y₀ : ℂ) ^ w / w
  have hperron_int_eq :
      (∫ u in (-Y₀)..Y₀, (-logDeriv χ.LFunction (((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I)) *
        TauCeti.perronIntegrand Y₀ c' u) =
      ∫ u in (-Y₀)..Y₀, F ((c' : ℂ) + (u : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [F, g]
    rw [TauCeti.perronIntegrand_def, mul_div_assoc]
    have harg : s₀ + ((c' : ℂ) + (u : ℂ) * I) =
        ((σ + c' : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I := by
      simp only [s₀, ofReal_add]; ring
    rw [harg]
  rw [hperron_int_eq, hshift] at hperron_1
  have hg0 : g 0 = -logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I) := by simp [g, s₀]
  rw [hg0] at hperron_1
  have hg_cont : ContinuousOn g (Set.Icc (σ₁ - σ) c' ×ℂ Set.Icc (-Y₀) Y₀) :=
    hg_diff.continuousOn.mono fun w hw ↦ hRect_sub (by
      rw [Complex.Rectangle, Complex.mem_reProdIm]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, sub_im, add_im, mul_im, zero_add, zero_sub]
      rw [Set.uIcc_of_le (by dsimp only [c']; linarith [one_div_pos.mpr hlogY₀_pos]),
        Set.uIcc_of_le (by linarith)]
      have hw' := Complex.mem_reProdIm.mp hw
      exact ⟨by simpa using hw'.1, hw'.2⟩)
  have hg_bd : ∀ x u : ℝ, x ∈ Set.Icc (σ₁ - σ) c' → u ∈ Set.Icc (-Y₀) Y₀ →
      ‖g ((x : ℂ) + (u : ℂ) * I)‖ ≤ C_strip * Real.log ((q : ℝ) * (Y + 4)) / (σ + x - σ₀) := by
    intro x u hx hu
    have hsw : s₀ + ((x : ℂ) + (u : ℂ) * I) = ((σ + x : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * I := by
      simp [s₀]; ring
    dsimp only [g]; rw [hsw, norm_neg]
    have hc'_le : σ + c' ≤ 2 := by
      have hinv1 : 1 / Real.log Y₀ ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ hlogY₀_ge1
      dsimp only [c']; linarith
    have hx_le := Set.mem_Icc.mp hx
    exact hstrip χ hq hne hY ht hσ₀ (by linarith) (by linarith [hx_le.1])
      (by linarith [hx_le.2]) hzf
      (Set.mem_Icc.mpr ⟨by linarith [(Set.mem_Icc.mp hu).1], by linarith [(Set.mem_Icc.mp hu).2]⟩)
  have hedges := norm_rect_contour_shift_edges_le (B := C_strip * Real.log ((q : ℝ) * (Y + 4)))
    (by linarith) (by linarith) hσ₀₁ hσ₁ hσ_lt1 (by
      have : 0 < Real.log ((q : ℝ) * (Y + 4)) := Real.log_pos (by linarith)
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
      (64 * C_perr) * (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
        Real.log (Y / (σ - σ₁)) := by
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
    have hlogqY_div : (1 : ℝ) ≤ Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀) := by
      rw [le_div_iff₀ (sub_pos.mpr hσ₀₁), one_mul]
      have h1 : Real.exp 1 ≤ (q : ℝ) * (Y + 4) :=
        le_trans (by linarith [Real.exp_one_lt_d9]) hqY_ge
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
      _ ≤ (64 * C_perr) * (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
            Real.log (Y / (σ - σ₁)) := by gcongr
  have hneg_edges :
      ‖(2 * (π : ℂ) * I)⁻¹ *
        ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
         (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
         I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I))‖ ≤
      (16 * Real.exp 1 / π) * C_strip *
        (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
        Real.log (Y / (σ - σ₁)) := by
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
      _ ≤ (4 * Real.exp 1 / π) * (C_strip * Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) *
            Y₀ ^ (σ₁ - σ) * Real.log (Y₀ / (σ - σ₁)) := by
          dsimp only at hedges
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)] at hedges
          exact hedges
      _ ≤ (4 * Real.exp 1 / π) * (C_strip * Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) *
            (2 * Y ^ (σ₁ - σ)) * (2 * Real.log (Y / (σ - σ₁))) := by
          have h1 :
              0 ≤ (4 * Real.exp 1 / π) * (C_strip * Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) :=
            mul_nonneg (by positivity) (div_nonneg (mul_nonneg hC_strip.le
              (Real.log_nonneg (by linarith))) (sub_pos.mpr hσ₀₁).le)
          have h2 : 0 ≤ Real.log (Y₀ / (σ - σ₁)) :=
            Real.log_nonneg ((one_le_div (sub_pos.mpr hσ₁)).mpr (by linarith))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hY₀_exp_le h1) hlog_ratio_le h2
            (mul_nonneg h1 (by positivity))
      _ = (16 * Real.exp 1 / π) * C_strip *
            (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
            Real.log (Y / (σ - σ₁)) := by ring
  have hrew : -logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I) - truncVonMangoldtTwistSum χ Y σ t =
      (-logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I) +
        (2 * (π : ℂ) * I)⁻¹ *
          ((∫ x in (σ₁ - σ)..c', F ((x : ℂ) + (Y₀ : ℂ) * I)) -
           (∫ x in (σ₁ - σ)..c', F ((x : ℂ) + ((-Y₀ : ℝ) : ℂ) * I)) +
           I * ∫ u in (-Y₀)..Y₀, F (((σ₁ - σ : ℝ) : ℂ) + (u : ℂ) * I)) -
        truncVonMangoldtTwistSum χ Y σ t) -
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
        (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
        Real.log (Y / (σ - σ₁)) := by
    have hid :
        (64 * C_perr) * (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
          Real.log (Y / (σ - σ₁)) +
        (16 * Real.exp 1 / π) * C_strip *
          (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
          Real.log (Y / (σ - σ₁)) =
        (64 * C_perr + (16 * Real.exp 1 / π) * C_strip) *
          (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) * Y ^ (σ₁ - σ) *
          Real.log (Y / (σ - σ₁)) := by ring
    linarith [hperr_dom, hneg_edges]
  exact (norm_sub_le _ _).trans ((add_le_add hperron_1 le_rfl).trans hsum_le)

/-- **Lemma 2.2, Part 2 (polynomial-height `Y ≤ 3 * q` specialization)**:
recovering the `C * (log q / (σ₁ - σ₀)) * Y^(σ₁ - σ_A(q)) * log (Y / (σ_A(q) - σ₁))` bound of
`PNMLB.tex:303` when `Y ≤ 3 * q`. -/
theorem exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le_of_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q.Prime → χ ≠ 1 → ∀ {A Y t σ₀ σ₁ : ℝ},
      0 < A → 3 ≤ Y → Y ≤ 3 * (q : ℝ) → |t| ≤ 3 * (q : ℝ) →
      1 / 2 ≤ σ₀ → σ₀ < σ₁ → σ₁ < sigmaNearOneDirichlet A q →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ‖-logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (t : ℂ) * I) -
          truncVonMangoldtTwistSum χ Y (sigmaNearOneDirichlet A q) t‖ ≤
        C * (Real.log (q : ℝ) / (σ₁ - σ₀)) * Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := by
  obtain ⟨C, hC, hgen⟩ := exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le
  refine ⟨4 * C, by positivity,
    fun {q} _ χ hq hne {A Y t σ₀ σ₁} hA hY hYq ht hσ₀ hσ₀₁ hσ₁ hzf ↦ ?_⟩
  have hq3 : 3 ≤ q := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hσ_lt1 : sigmaNearOneDirichlet A q < 1 := sigmaNearOneDirichlet_lt_one hA hq3
  have hσ_pos : 0 < σ₁ - σ₀ := sub_pos.mpr hσ₀₁
  have hY_pos : 0 < Y := by linarith
  have hlog_ratio_nn : 0 ≤ Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hσ₁)).mpr (by linarith))
  have hlog_le : Real.log ((q : ℝ) * (Y + 4)) ≤ 4 * Real.log (q : ℝ) := by
    have hq2 : 3 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hq3' : 9 * (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
    have hprod_le : (q : ℝ) * (Y + 4) ≤ (q : ℝ) ^ 4 := by nlinarith [sq_nonneg (q : ℝ)]
    calc Real.log ((q : ℝ) * (Y + 4)) ≤ Real.log ((q : ℝ) ^ 4) :=
          Real.log_le_log (by positivity) hprod_le
      _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have hbound := hgen χ hq hne hA hY ht hσ₀ hσ₀₁ hσ₁ hzf
  calc ‖-logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (t : ℂ) * I) -
          truncVonMangoldtTwistSum χ Y (sigmaNearOneDirichlet A q) t‖
      ≤ C * (Real.log ((q : ℝ) * (Y + 4)) / (σ₁ - σ₀)) *
          Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := hbound
    _ ≤ C * ((4 * Real.log (q : ℝ)) / (σ₁ - σ₀)) *
          Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := by
        gcongr
    _ = (4 * C) * (Real.log (q : ℝ) / (σ₁ - σ₀)) *
          Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := by ring

end Papers.arxiv_2404_17250
