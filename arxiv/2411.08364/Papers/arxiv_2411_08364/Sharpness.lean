module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Papers.arxiv_2411_08364.Count
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaRatio
import Papers.arxiv_2411_08364.Strip
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

This module constructs genuine `GeneralDirichletSeries` witnesses and proves the counterexamples
documented in `README.md#formalization-notes` under standard Lean axioms (together with the
$N = 1$ counterexample theorem in `Papers.arxiv_2411_08364.SharpnessNOne`).

## Main declarations

* `Papers.arxiv_2411_08364.lambdaFourSeries`: `GeneralDirichletSeries` with $\lambda = 4$,
  $k = 1$, $\alpha_0 = 1/2$, $\beta_0 = 0$, $\delta = 1$, $a_n = 1$, $\lambda_n = n$.
* `Papers.arxiv_2411_08364.zeroFirstSeries`: `GeneralDirichletSeries` with $a_1 = 0$,
  $a_n = 1$ ($n \neq 1$), $\lambda_n = n$, $\delta = 1$, $\lambda = \sqrt{\pi}$, $k = 1$,
  $\alpha_0 = 1/2$, $\beta_0 = 0$.
* `Papers.arxiv_2411_08364.errata_chi_bound_lambda_sign`: disproof of the
  $\lambda^{2\sigma - \delta}$ sign in Lemma 2.4 on `lambdaFourSeries`.
* `Papers.arxiv_2411_08364.errata_chi_bound_exp_t_of_re`,
  `Papers.arxiv_2411_08364.errata_chi_bound_exp_t`: disproof of the $\prod_{i=1}^k e^{\alpha_i t}$
  factor in Lemma 2.4 on `riemannZetaSeries` even after correcting the
  $\lambda$-exponent sign to $\lambda^{\delta - 2\sigma}$.
* `Papers.arxiv_2411_08364.errata_count_psi_nonzero_a_zero_a1`: disproof of $2\Psi =
  +\log \lambda_2$ in Theorem 1.3 when $a \neq a_1 = 0$ on `zeroFirstSeries`.
* `Papers.arxiv_2411_08364.errata_count_psi_zero_a_zero_a1`: disproof of $2\Psi = 0$ in
  Theorem 1.3 when $a = a_1 = 0$ on `zeroFirstSeries`.
* `errata_critical_zero_small_U`: disproof of Theorem 1.5 without a positive lower bound $U \ge
  U_0 > 0$ on
  `riemannZetaSeries` at $N = 2$.
* `Papers.arxiv_2411_08364.errata_strip_disk_center`: disproof of the exterior disk center
  $|a_1 - a|$ in Theorem 1.7 on `riemannZetaSeries` at $a = 2$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 2, Lemma 2.4 (`\label{Chi Bound}`, `main.tex:345-350, 372-389`):
  `errata_chi_bound_lambda_sign`, `errata_chi_bound_exp_t_of_re`, `errata_chi_bound_exp_t`
* Section 1, Theorem 1.3 (`\label{Count}`, `main.tex:226-230`):
  `errata_count_psi_nonzero_a_zero_a1`, `errata_count_psi_zero_a_zero_a1`
* Section 1, Theorem 1.5 (`\label{Critical Zero}`, `main.tex:260-263`):
  `errata_critical_zero_small_U`
* Section 1, Theorem 1.7 (`\label{Strip}`, `main.tex:291-295`):
  `errata_strip_disk_center`

## Formalization Notes

These theorems provide formal counterexamples to the un-repaired source claims in
`README.md#formalization-notes` (with the $N = 1$ counterexample in
`Papers.arxiv_2411_08364.SharpnessNOne`).
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology

/-! ### 1. Genuine Counterexample Carriers -/

/-- Genuine `GeneralDirichletSeries` with scale factor $\lambda = 4$, $a_n = 1$, $\lambda_n = n$,
$\delta = 1$, $k = 1$, $\alpha_0 = 1/2$, $\beta_0 = 0$, exhibiting the sign error in Lemma 2.4. -/
noncomputable def lambdaFourSeries : GeneralDirichletSeries where
  a _ := 1
  lam n := (n : ℝ)
  lam_one := by norm_num
  lam_strictMono := fun _ _ _ _ hlt ↦ Nat.cast_lt.mpr hlt
  a_two_ne_zero := one_ne_zero
  a_three_ne_zero := one_ne_zero
  exists_absConv := by
    obtain ⟨σ₀, hσ₀⟩ := riemannZetaSeries.exists_absConv
    exact ⟨σ₀, hσ₀.congr fun n ↦ by simp [riemannZetaSeries_a, riemannZetaSeries_lam]⟩
  a_poly_growth := ⟨1, 0, zero_lt_one, le_rfl, fun _ _ ↦ by simp⟩
  lam_poly_growth := ⟨1, 1, zero_lt_one, zero_le_one, fun _ _ ↦ by simp⟩
  δ := 1
  lamFactor := 4
  lamFactor_pos := by norm_num
  k := 1
  k_pos := zero_lt_one
  α _ := 1 / 2
  α_pos _ := by norm_num
  β _ := 0

@[simp] theorem lambdaFourSeries_δ : lambdaFourSeries.δ = 1 := by rfl
@[simp] theorem lambdaFourSeries_lamFactor : lambdaFourSeries.lamFactor = 4 := by rfl
@[simp] theorem lambdaFourSeries_k : lambdaFourSeries.k = 1 := by rfl
@[simp] theorem lambdaFourSeries_α (i : Fin lambdaFourSeries.k) :
    lambdaFourSeries.α i = 1 / 2 := by rfl
@[simp] theorem lambdaFourSeries_β (i : Fin lambdaFourSeries.k) :
    lambdaFourSeries.β i = 0 := by rfl

private lemma lambdaFourSeries_Ω (w : ℂ) :
    lambdaFourSeries.Ω w = Complex.Gamma (w / 2) := by
  rw [GeneralDirichletSeries.Ω_def]
  change ∏ _i : Fin 1, Complex.Gamma (((1 / 2 : ℝ) : ℂ) * w + ((0 : ℝ) : ℂ)) =
    Complex.Gamma (w / 2)
  rw [Fin.prod_univ_one]; congr 1; push_cast; ring

/-- Genuine `GeneralDirichletSeries` with vanishing constant term $a_1 = 0$, $a_n = 1$ ($n \neq 1$),
$\lambda_n = n$, $\delta = 1$, $\lambda = \sqrt{\pi}$, $k = 1$, $\alpha_0 = 1/2$, $\beta_0 = 0$. -/
noncomputable def zeroFirstSeries : GeneralDirichletSeries where
  a n := if n = 1 then 0 else 1
  lam n := (n : ℝ)
  lam_one := by norm_num
  lam_strictMono := fun _ _ _ _ hlt ↦ Nat.cast_lt.mpr hlt
  a_two_ne_zero := by norm_num
  a_three_ne_zero := by norm_num
  exists_absConv := by
    obtain ⟨σ₀, hσ₀⟩ := riemannZetaSeries.exists_absConv
    refine ⟨σ₀, Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by positivity) _)) (fun n ↦ ?_) hσ₀⟩
    have hnorm : ‖if n + 1 = 1 then (0 : ℂ) else 1‖ ≤ ‖riemannZetaSeries.a (n + 1)‖ := by
      split_ifs <;> simp [riemannZetaSeries_a]
    simpa [riemannZetaSeries_lam] using
      mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (by positivity) (-σ₀))
  a_poly_growth := ⟨1, 0, zero_lt_one, le_rfl, fun n _ ↦ by split_ifs <;> simp⟩
  lam_poly_growth := ⟨1, 1, zero_lt_one, zero_le_one, fun _ _ ↦ by simp⟩
  δ := 1
  lamFactor := Real.sqrt Real.pi
  lamFactor_pos := Real.sqrt_pos.mpr Real.pi_pos
  k := 1
  k_pos := zero_lt_one
  α _ := 1 / 2
  α_pos _ := by norm_num
  β _ := 0

@[simp] theorem zeroFirstSeries_a_one : zeroFirstSeries.a 1 = 0 := by
  dsimp only [zeroFirstSeries]; simp
@[simp] theorem zeroFirstSeries_lam (n : ℕ) : zeroFirstSeries.lam n = (n : ℝ) := by rfl
@[simp] theorem zeroFirstSeries_psiShift_one : zeroFirstSeries.psiShift 1 = -Real.log 2 / 2 := by
  rw [GeneralDirichletSeries.psiShift_def, zeroFirstSeries_a_one, zeroFirstSeries_lam]; simp
@[simp] theorem zeroFirstSeries_psiShift_zero : zeroFirstSeries.psiShift 0 = -Real.log 2 := by
  rw [GeneralDirichletSeries.psiShift_def, zeroFirstSeries_a_one, zeroFirstSeries_lam]
  simp only [↓reduceIte, Nat.cast_ofNat]; ring

/-! ### 2. Hyperbolic, Reflection, and Sectorial Stirling Helpers -/

private lemma sinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]

private lemma sinh_ne_zero_of_ne_zero {y : ℝ} (hy : y ≠ 0) : Real.sinh y ≠ 0 := by
  rw [Real.sinh_eq]
  rcases lt_or_gt_of_ne hy with h | h
  · linarith [Real.exp_lt_exp.mpr (by linarith : y < -y)]
  · linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]

private lemma sinh_le_sinh_of_le {a b : ℝ} (hab : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr hab, Real.exp_le_exp.mpr (neg_le_neg hab)]

private lemma abs_sinh_le_norm_sin_le_cosh (x y : ℝ) :
    |Real.sinh y| ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ∧
      ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.cosh y := by
  have hsin : Complex.sin ((x : ℂ) + (y : ℂ) * I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]; push_cast; ring
  have hre : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).re = Real.sin x * Real.cosh y := by
    rw [hsin]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).im = Real.cos x * Real.sinh y := by
    rw [hsin]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hnorm_sq : ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hcosh_ge : Real.sinh y ^ 2 ≤ Real.cosh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y]
  have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hlo : Real.sinh y ^ 2 ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [hnorm_sq]
    calc Real.sinh y ^ 2 = (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sinh y ^ 2 := by
          rw [htrig, one_mul]
      _ = Real.sin x ^ 2 * Real.sinh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 := by ring
      _ ≤ Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 := by gcongr
  have hhi : ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ Real.cosh y ^ 2 := by
    rw [hnorm_sq]
    calc Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2
        ≤ Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.cosh y ^ 2 := by gcongr
      _ = (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.cosh y ^ 2 := by ring
      _ = Real.cosh y ^ 2 := by rw [htrig, one_mul]
  exact ⟨by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hlo,
    by simpa [Real.sqrt_sq (Real.cosh_pos y).le] using Real.sqrt_le_sqrt hhi⟩

private lemma norm_sin_add_mul_I_le_exp {x y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp y := by
  refine (abs_sinh_le_norm_sin_le_cosh x y).2.trans ?_
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ y)]

private lemma abs_log_norm_Gamma_sub_stirling_le_two {z : ℂ} (hzre : 1 ≤ z.re) :
    |Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)| ≤
      2 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre; linarith
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hnorm1 : 1 ≤ ‖z‖ :=
    hzre.trans (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
  have harg_le : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)]
  have hst := Complex.norm_logGamma_sub_stirlingApprox_le 0
    (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) harg_le hz0
  have hconst : Complex.stirlingSectorConst 0 (Real.pi / 2) = 2 := by
    rw [Complex.stirlingSectorConst_zero, Real.cos_pi_div_two]; norm_num
  rw [hconst, show max (0 : ℕ) 1 = 1 by rfl, pow_one] at hst
  have hre_sub : |(TauCeti.logGamma z - Complex.stirlingApprox 0 z).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (hst.trans (div_le_self zero_le_two hnorm1))
  have hre_st : (Complex.stirlingApprox 0 z).re =
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 := by
    rw [Complex.stirlingApprox_zero]
    simp only [add_re, sub_re, mul_re, ofReal_re, Complex.log_re, Complex.log_im,
      div_ofNat_re, one_re]
    norm_num
  have hlogG := TauCeti.logGamma_re hslit
  simpa only [sub_re, hlogG, hre_st] using hre_sub

private lemma gamma_half_div_reflection {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2) =
      Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2) *
        (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by
  have h1s : 1 - (s + 1) / 2 = (1 - s) / 2 := by ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) ≠ 0 := by
    have him_ne : ((s + 1) / 2).im ≠ 0 := by simp [hs]
    have hsplit : (Real.pi : ℂ) * ((s + 1) / 2) =
        ((Real.pi * ((s + 1) / 2).re : ℝ) : ℂ) +
          ((Real.pi * ((s + 1) / 2).im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hsinh_pos : 0 < |Real.sinh (Real.pi * ((s + 1) / 2).im)| :=
      abs_pos.mpr (sinh_ne_zero_of_ne_zero (mul_ne_zero Real.pi_pos.ne' him_ne))
    have hbd := (abs_sinh_le_norm_sin_le_cosh (Real.pi * ((s + 1) / 2).re)
      (Real.pi * ((s + 1) / 2).im)).1
    rw [← hsplit] at hbd
    exact norm_pos_iff.mp (lt_of_lt_of_le hsinh_pos hbd)
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((s + 1) / 2)
  rw [h1s] at hrefl
  have hmul : Complex.Gamma ((1 - s) / 2) * (Complex.Gamma ((s + 1) / 2) *
      (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ))) = 1 := by
    calc Complex.Gamma ((1 - s) / 2) * (Complex.Gamma ((s + 1) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)))
        = (Complex.Gamma ((s + 1) / 2) * Complex.Gamma ((1 - s) / 2)) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by ring
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by rw [hrefl]
      _ = ((Real.pi : ℂ) / (Real.pi : ℂ)) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) /
              Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2))) := by ring
      _ = 1 := by rw [div_self hpi_ne, div_self hsin_ne, mul_one]
  rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hmul, mul_assoc]

private lemma abs_im_mul_arg_le {z : ℂ} {u : ℝ} (hre : 0 ≤ z.re) (him0 : 0 ≤ z.im)
    (him : z.im ≤ u) : |z.im * z.arg| ≤ u * (Real.pi / 2) := by
  rw [abs_mul, abs_of_nonneg him0]
  exact mul_le_mul him (Complex.abs_arg_le_pi_div_two_iff.mpr hre) (abs_nonneg _)
    (him0.trans him)

/-! ### 3. Theorem 1: Counterexample to `Lemma 2.4` -/

/-- Counterexample showing the sign error $\lambda^{2\sigma-\delta}$ in Lemma 2.4
(`\label{Chi Bound}`, `main.tex:345-350`) fails on `lambdaFourSeries` ($\lambda = 4$) as
$\sigma \to \infty$ at fixed $t \ge 2$. -/
theorem errata_chi_bound_lambda_sign (c σ₀ t₀ : ℝ) (hc : 0 < c) :
    ∃ s : ℂ, σ₀ ≤ s.re ∧ t₀ ≤ s.im ∧
      ‖(lambdaFourSeries.G s)⁻¹‖ <
        c * lambdaFourSeries.lamFactor ^ (2 * s.re - lambdaFourSeries.δ) *
          (∏ i : Fin lambdaFourSeries.k,
            Real.exp (lambdaFourSeries.α i * s.im) *
              (‖(lambdaFourSeries.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
                (lambdaFourSeries.α i * (2 * s.re - lambdaFourSeries.δ))) := by
  let t : ℝ := max t₀ 2
  have ht₀ : t₀ ≤ t := le_max_left _ _
  have ht2 : 2 ≤ t := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_t : ℝ := (9 / 2 : ℝ) * Real.log 2 + (Real.pi - 1 / 2) * t + 3 - Real.log c
  let σ : ℝ := max (max σ₀ 2) ((C_t + 1) / ((13 / 2) * Real.log 2))
  have hσ₀ : σ₀ ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have hσ2 : 2 ≤ σ := (le_max_right _ _).trans (le_max_left _ _)
  have hσ_big : (C_t + 1) / ((13 / 2) * Real.log 2) ≤ σ := le_max_right _ _
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  refine ⟨s, by simp [s, hσ₀], by simp [s, ht₀], ?_⟩
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_im_ne : s.im ≠ 0 := by rw [hs_im]; linarith
  let z₁ : ℂ := s / 2
  let z₂ : ℂ := (s + 1) / 2
  have hz₁_re : 1 ≤ z₁.re := by simp [z₁, hs_re]; linarith
  have hz₂_re : 1 ≤ z₂.re := by simp [z₂, hs_re]; linarith
  have hz₂_im : 0 < z₂.im := by simp [z₂, hs_im]; linarith
  have hG_inv : ‖(lambdaFourSeries.G s)⁻¹‖ =
      4 ^ (1 - 2 * σ) *
        (‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
          (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)) := by
    rw [GeneralDirichletSeries.G_def, lambdaFourSeries_lamFactor, lambdaFourSeries_δ,
      lambdaFourSeries_Ω, lambdaFourSeries_Ω, Complex.ofReal_one, norm_inv, norm_mul, norm_div,
      mul_inv, inv_div, ← norm_div, gamma_half_div_reflection hs_im_ne, norm_mul, norm_mul,
      norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    congr 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re, hs_re]
    ring
  have hz₁_eq : ((1 / 2 : ℝ) : ℂ) * s = z₁ := by simp [z₁]; ring
  have hprod_eq : (∏ i : Fin lambdaFourSeries.k,
      Real.exp (lambdaFourSeries.α i * s.im) *
        (‖(lambdaFourSeries.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
          (lambdaFourSeries.α i * (2 * s.re - lambdaFourSeries.δ))) =
      Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2) := by
    change ∏ _i : Fin 1, Real.exp ((1 / 2 : ℝ) * s.im) *
        (‖((1 / 2 : ℝ) : ℂ) * s‖ / (2 * Real.exp 1)) ^ ((1 / 2 : ℝ) * (2 * s.re - 1)) = _
    rw [Fin.prod_univ_one, hs_re, hs_im, hz₁_eq]; congr 2 <;> ring
  have hnorm_z₁ : 1 ≤ ‖z₁‖ := hz₁_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hnorm_z₂_pos : 0 < ‖z₂‖ :=
    lt_of_lt_of_le zero_lt_one (hz₂_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
  have hnorm_z₂ : ‖z₂‖ ≤ 2 * ‖z₁‖ := by
    calc ‖z₂‖ = ‖z₁ + (1 / 2 : ℂ)‖ := by rw [show z₂ = z₁ + (1 / 2 : ℂ) by simp [z₁, z₂]; ring]
      _ ≤ ‖z₁‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z₁‖ + ‖z₁‖ := by norm_num; linarith
      _ = 2 * ‖z₁‖ := by ring
  have hG_pos : 0 < ‖(lambdaFourSeries.G s)⁻¹‖ :=
    norm_pos_iff.mpr (inv_ne_zero (lambdaFourSeries.G_ne_zero_of_im_ne_zero hs_im_ne))
  have hrhs_pos : 0 < c * 4 ^ (2 * σ - 1) *
      (Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2)) := by positivity
  rw [hprod_eq, lambdaFourSeries_lamFactor, lambdaFourSeries_δ, hs_re,
    ← Real.exp_log hG_pos, ← Real.exp_log hrhs_pos]
  refine Real.exp_lt_exp.mpr ?_
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi := by
    have h1 := (abs_sinh_le_norm_sin_le_cosh (Real.pi * z₂.re) (Real.pi * z₂.im)).1
    have hsplit : (Real.pi : ℂ) * z₂ =
        ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * z₂.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [← hsplit] at h1
    exact div_pos (lt_of_lt_of_le (sinh_pos_of_pos (mul_pos Real.pi_pos hz₂_im))
      ((le_abs_self _).trans h1)) Real.pi_pos
  have hGamma1_pos : 0 < ‖Complex.Gamma z₁‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hGamma2_pos : 0 < ‖Complex.Gamma z₂‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog_lhs : Real.log ‖(lambdaFourSeries.G s)⁻¹‖ =
      (1 - 2 * σ) * (2 * Real.log 2) + Real.log ‖Complex.Gamma z₁‖ +
        Real.log ‖Complex.Gamma z₂‖ +
        Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
    rw [hG_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hsin_pos.ne', Real.log_mul hGamma1_pos.ne' hGamma2_pos.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), hlog4]; ring
  have hlog_rhs : Real.log (c * 4 ^ (2 * σ - 1) *
      (Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2))) =
      Real.log c + (2 * σ - 1) * (2 * Real.log 2) + t / 2 +
        (σ - 1 / 2) * Real.log ‖z₁‖ - (σ - 1 / 2) * Real.log 2 - (σ - 1 / 2) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), hlog4, Real.log_exp,
      Real.log_rpow (by positivity : 0 < ‖z₁‖ / (2 * Real.exp 1)),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hst1 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₁_re)).2
  have hst2 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₂_re)).2
  have him_arg1 : -(z₁.im * z₁.arg) ≤ (t / 2) * (Real.pi / 2) :=
    (neg_le_abs _).trans (abs_im_mul_arg_le (by linarith)
      (by simp [z₁, hs_im]; linarith) (by simp [z₁, hs_im]))
  have him_arg2 : -(z₂.im * z₂.arg) ≤ (t / 2) * (Real.pi / 2) :=
    (neg_le_abs _).trans (abs_im_mul_arg_le (by linarith)
      (by simp [z₂, hs_im]; linarith) (by simp [z₂, hs_im]))
  have hsin_ub : Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) ≤
      Real.pi * (t / 2) - Real.log Real.pi := by
    have hsplit : (Real.pi : ℂ) * z₂ =
        ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * z₂.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hsin_exp : ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ ≤ Real.exp (Real.pi * (t / 2)) := by
      rw [hsplit, show z₂.im = t / 2 by simp [z₂, hs_im]]
      exact norm_sin_add_mul_I_le_exp (by positivity)
    calc Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)
        ≤ Real.log (Real.exp (Real.pi * (t / 2)) / Real.pi) :=
          Real.log_le_log hsin_pos (div_le_div_of_nonneg_right hsin_exp Real.pi_pos.le)
      _ = Real.pi * (t / 2) - Real.log Real.pi := by
          rw [Real.log_div (Real.exp_pos _).ne' Real.pi_pos.ne', Real.log_exp]
  have hlog_z2_le : Real.log ‖z₂‖ ≤ Real.log ‖z₁‖ + Real.log 2 := by
    calc Real.log ‖z₂‖ ≤ Real.log (2 * ‖z₁‖) := Real.log_le_log hnorm_z₂_pos hnorm_z₂
      _ = Real.log ‖z₁‖ + Real.log 2 := by rw [Real.log_mul two_ne_zero (by linarith), add_comm]
  have hz₁_re_eq : z₁.re = σ / 2 := by simp [z₁, hs_re]
  have hz₂_re_eq : z₂.re = (σ + 1) / 2 := by simp [z₂, hs_re]
  have hz₁_log : (z₁.re - 1 / 2) * Real.log ‖z₁‖ = (σ / 2 - 1 / 2) * Real.log ‖z₁‖ := by
    rw [hz₁_re_eq]
  have hz₂_log : (z₂.re - 1 / 2) * Real.log ‖z₂‖ ≤
      (σ / 2) * Real.log ‖z₁‖ + (σ / 2) * Real.log 2 := by
    rw [show z₂.re - 1 / 2 = σ / 2 by rw [hz₂_re_eq]; ring]
    linarith [mul_le_mul_of_nonneg_left hlog_z2_le (by linarith : 0 ≤ σ / 2)]
  have hz1_split : (σ / 2 - 1 / 2) * Real.log ‖z₁‖ + (σ / 2) * Real.log ‖z₁‖ =
      (σ - 1 / 2) * Real.log ‖z₁‖ := by ring
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  have hz_lin : -z₁.re - z₂.re + (σ - 1 / 2) = -1 := by rw [hz₁_re_eq, hz₂_re_eq]; ring
  have hpi_comb : Real.log (2 * Real.pi) / 2 + Real.log (2 * Real.pi) / 2 - Real.log Real.pi =
      Real.log 2 := by rw [hlog2pi]; ring
  have ht_comb : (t / 2) * (Real.pi / 2) + (t / 2) * (Real.pi / 2) +
      Real.pi * (t / 2) - t / 2 = (Real.pi - 1 / 2) * t := by ring
  have h4_comb : (1 - 2 * σ) * (2 * Real.log 2) - (2 * σ - 1) * (2 * Real.log 2) +
      (σ / 2) * Real.log 2 + (σ - 1 / 2) * Real.log 2 =
      (7 / 2) * Real.log 2 - ((13 / 2) * Real.log 2) * σ := by ring
  have hneg : C_t - ((13 / 2) * Real.log 2) * σ < 0 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < (13 / 2) * Real.log 2)).mp hσ_big
    linarith
  dsimp only [C_t] at hneg
  linarith [hlog_lhs, hlog_rhs, hst1, hst2, him_arg1, him_arg2, hsin_ub, hz₁_log, hz₂_log,
    hz1_split, hz_lin, hpi_comb, ht_comb, h4_comb, hneg]

private lemma neg_im_mul_arg_le_of_pos {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    -(z.im * z.arg) ≤ -(Real.pi / 2) * z.im + (Real.pi / 2) * z.re := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre
  have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
  have harg_le : z.arg ≤ Real.pi / 2 :=
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre.le)).2
  have hjordan : 2 / Real.pi * (Real.pi / 2 - z.arg) ≤ Real.sin (Real.pi / 2 - z.arg) :=
    Real.mul_le_sin (sub_nonneg.mpr harg_le) (by linarith)
  have hcos : Real.sin (Real.pi / 2 - z.arg) = z.re / ‖z‖ := by
    rw [Real.sin_pi_div_two_sub, Complex.cos_arg hz0]
  have hnorm_ge : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
  have hdiv_le : z.re / ‖z‖ ≤ z.re / z.im := div_le_div_of_nonneg_left hre.le him hnorm_ge
  have h1 : 2 / Real.pi * (Real.pi / 2 - z.arg) ≤ z.re / z.im := hjordan.trans (hcos ▸ hdiv_le)
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (div_pos Real.pi_pos two_pos) him).le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have him_ne : z.im ≠ 0 := him.ne'
  have hmul_eq : (2 / Real.pi * (Real.pi / 2 - z.arg)) * ((Real.pi / 2) * z.im) =
      (Real.pi / 2) * z.im - z.im * z.arg := by
    field_simp [hpi_ne]
  have hmul_rhs : (z.re / z.im) * ((Real.pi / 2) * z.im) = (Real.pi / 2) * z.re := by
    field_simp [him_ne]
  linarith

/-- Counterexample showing that for every fixed $\sigma \ge 2$, the $\prod_{i=1}^k e^{\alpha_i t}$
factor in Lemma 2.4 (`\label{Chi Bound}`, `main.tex:345-350, 372-389`) fails on
`riemannZetaSeries` as $t \to +\infty$, even after correcting $\lambda^{2\sigma-\delta}$ to
$\lambda^{\delta - 2\sigma}$. -/
theorem errata_chi_bound_exp_t_of_re (c σ t₀ : ℝ) (hc : 0 < c) (hσ : 2 ≤ σ) :
    ∃ t : ℝ, t₀ ≤ t ∧
      ‖(riemannZetaSeries.G ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ <
        c * riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * σ) *
          (∏ i : Fin riemannZetaSeries.k,
            Real.exp (riemannZetaSeries.α i * t) *
              (‖(riemannZetaSeries.α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)‖ / (2 * Real.exp 1)) ^
                (riemannZetaSeries.α i * (2 * σ - riemannZetaSeries.δ))) := by
  let K_σ : ℝ := (3 / 2 * σ + 1 / 2) * Real.log 2 + 3 + (Real.pi / 2) * (σ + 1 / 2) - Real.log c
  let t : ℝ := max t₀ (max 2 (2 * K_σ + 2))
  have ht₀ : t₀ ≤ t := le_max_left _ _
  have ht2 : 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_big : 2 * K_σ + 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  refine ⟨t, ht₀, ?_⟩
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_im_ne : s.im ≠ 0 := by rw [hs_im]; linarith
  let z₁ : ℂ := s / 2
  let z₂ : ℂ := (s + 1) / 2
  have hz₁_re_eq : z₁.re = σ / 2 := by simp [z₁, hs_re]
  have hz₂_re_eq : z₂.re = (σ + 1) / 2 := by simp [z₂, hs_re]
  have hz₁_im_eq : z₁.im = t / 2 := by simp [z₁, hs_im]
  have hz₂_im_eq : z₂.im = t / 2 := by simp [z₂, hs_im]
  have hz₁_re : 1 ≤ z₁.re := by linarith
  have hz₂_re : 1 ≤ z₂.re := by linarith
  have hz₁_im : 0 < z₁.im := by linarith
  have hz₂_im : 0 < z₂.im := by linarith
  have hlam_pos : 0 < riemannZetaSeries.lamFactor := riemannZetaSeries.lamFactor_pos
  have hlam_pow_pos : 0 < riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * σ) :=
    Real.rpow_pos_of_pos hlam_pos _
  have hG_inv : ‖(riemannZetaSeries.G s)⁻¹‖ =
      riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * σ) *
        (‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
          (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)) := by
    rw [GeneralDirichletSeries.G_def, riemannZetaSeries_Ω, riemannZetaSeries_Ω,
      riemannZetaSeries_δ, Complex.ofReal_one, norm_inv, norm_mul, norm_div, mul_inv, inv_div,
      ← norm_div, gamma_half_div_reflection hs_im_ne, norm_mul, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    congr 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos, ← Real.rpow_neg hlam_pos.le]
    congr 1
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re, hs_re]
    ring
  have hz₁_eq : ((1 / 2 : ℝ) : ℂ) * s = z₁ := by simp [z₁]; ring
  have hprod_eq : (∏ i : Fin riemannZetaSeries.k,
      Real.exp (riemannZetaSeries.α i * t) *
        (‖(riemannZetaSeries.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
          (riemannZetaSeries.α i * (2 * σ - riemannZetaSeries.δ))) =
      Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2) := by
    rw [prod_riemannZetaSeries_k, riemannZetaSeries_α, riemannZetaSeries_δ, hz₁_eq]
    congr 2 <;> ring
  have hnorm_z₁ : 1 ≤ ‖z₁‖ := hz₁_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hnorm_z₂_pos : 0 < ‖z₂‖ :=
    lt_of_lt_of_le zero_lt_one (hz₂_re.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
  have hnorm_z₂ : ‖z₂‖ ≤ 2 * ‖z₁‖ := by
    calc ‖z₂‖ = ‖z₁ + (1 / 2 : ℂ)‖ := by rw [show z₂ = z₁ + (1 / 2 : ℂ) by simp [z₁, z₂]; ring]
      _ ≤ ‖z₁‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z₁‖ + ‖z₁‖ := by norm_num; linarith
      _ = 2 * ‖z₁‖ := by ring
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi := by
    have h1 := (abs_sinh_le_norm_sin_le_cosh (Real.pi * z₂.re) (Real.pi * z₂.im)).1
    have hsplit : (Real.pi : ℂ) * z₂ =
        ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * z₂.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [← hsplit] at h1
    exact div_pos (lt_of_lt_of_le (sinh_pos_of_pos (mul_pos Real.pi_pos hz₂_im))
      ((le_abs_self _).trans h1)) Real.pi_pos
  have hGamma1_pos : 0 < ‖Complex.Gamma z₁‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hGamma2_pos : 0 < ‖Complex.Gamma z₂‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hlhs_core_pos :
      0 < ‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
        (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) :=
    mul_pos (mul_pos hGamma1_pos hGamma2_pos) hsin_pos
  have hrhs_core_pos :
      0 < c * (Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2)) := by positivity
  have hcore_lt : ‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
        (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) <
      c * (Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2)) := by
    rw [← Real.exp_log hlhs_core_pos, ← Real.exp_log hrhs_core_pos]
    refine Real.exp_lt_exp.mpr ?_
    have hlog_lhs : Real.log (‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
          (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)) =
        Real.log ‖Complex.Gamma z₁‖ + Real.log ‖Complex.Gamma z₂‖ +
          Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
      rw [Real.log_mul (mul_ne_zero hGamma1_pos.ne' hGamma2_pos.ne') hsin_pos.ne',
        Real.log_mul hGamma1_pos.ne' hGamma2_pos.ne']
    have hlog_rhs : Real.log (c * (Real.exp (t / 2) *
          (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2))) =
        Real.log c + t / 2 + (σ - 1 / 2) * Real.log ‖z₁‖ -
          (σ - 1 / 2) * Real.log 2 - (σ - 1 / 2) := by
      rw [Real.log_mul hc.ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp, Real.log_rpow (by positivity : 0 < ‖z₁‖ / (2 * Real.exp 1)),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
      ring
    have hst1 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₁_re)).2
    have hst2 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₂_re)).2
    rw [hz₁_im_eq] at hst1
    rw [hz₂_im_eq] at hst2
    have him_arg1 := neg_im_mul_arg_le_of_pos (by linarith : 0 < z₁.re) hz₁_im
    have him_arg2 := neg_im_mul_arg_le_of_pos (by linarith : 0 < z₂.re) hz₂_im
    rw [hz₁_re_eq, hz₁_im_eq] at him_arg1
    rw [hz₂_re_eq, hz₂_im_eq] at him_arg2
    have hsin_ub : Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) ≤
        Real.pi * (t / 2) - Real.log Real.pi := by
      have hsplit : (Real.pi : ℂ) * z₂ =
          ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * z₂.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have hsin_exp : ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ ≤ Real.exp (Real.pi * (t / 2)) := by
        rw [hsplit, hz₂_im_eq]
        exact norm_sin_add_mul_I_le_exp (by positivity)
      calc Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)
          ≤ Real.log (Real.exp (Real.pi * (t / 2)) / Real.pi) :=
            Real.log_le_log hsin_pos (div_le_div_of_nonneg_right hsin_exp Real.pi_pos.le)
        _ = Real.pi * (t / 2) - Real.log Real.pi := by
            rw [Real.log_div (Real.exp_pos _).ne' Real.pi_pos.ne', Real.log_exp]
    have hlog_z2_le : Real.log ‖z₂‖ ≤ Real.log ‖z₁‖ + Real.log 2 := by
      calc Real.log ‖z₂‖ ≤ Real.log (2 * ‖z₁‖) := Real.log_le_log hnorm_z₂_pos hnorm_z₂
        _ = Real.log ‖z₁‖ + Real.log 2 := by rw [Real.log_mul two_ne_zero (by linarith), add_comm]
    have hz₁_log : (z₁.re - 1 / 2) * Real.log ‖z₁‖ = (σ / 2 - 1 / 2) * Real.log ‖z₁‖ := by
      rw [hz₁_re_eq]
    have hz₂_log : (z₂.re - 1 / 2) * Real.log ‖z₂‖ ≤
        (σ / 2) * Real.log ‖z₁‖ + (σ / 2) * Real.log 2 := by
      rw [show z₂.re - 1 / 2 = σ / 2 by rw [hz₂_re_eq]; ring]
      linarith [mul_le_mul_of_nonneg_left hlog_z2_le (by linarith : 0 ≤ σ / 2)]
    have hz1_split : (σ / 2 - 1 / 2) * Real.log ‖z₁‖ + (σ / 2) * Real.log ‖z₁‖ =
        (σ - 1 / 2) * Real.log ‖z₁‖ := by ring
    have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul two_ne_zero Real.pi_pos.ne'
    have hpi_comb : Real.log (2 * Real.pi) / 2 + Real.log (2 * Real.pi) / 2 - Real.log Real.pi =
        Real.log 2 := by rw [hlog2pi]; ring
    have ht_cancel : -(Real.pi / 2) * (t / 2) + -(Real.pi / 2) * (t / 2) +
        Real.pi * (t / 2) = 0 := by ring
    have hre_lin : -z₁.re - z₂.re + (σ - 1 / 2) = -1 := by rw [hz₁_re_eq, hz₂_re_eq]; ring
    have harg_re_lin : (Real.pi / 2) * (σ / 2) + (Real.pi / 2) * ((σ + 1) / 2) =
        (Real.pi / 2) * (σ + 1 / 2) := by ring
    have hlog2_comb : (σ / 2) * Real.log 2 + (σ - 1 / 2) * Real.log 2 + Real.log 2 =
        (3 / 2 * σ + 1 / 2) * Real.log 2 := by ring
    have hK_neg : K_σ - t / 2 < 0 := by linarith
    dsimp only [K_σ] at hK_neg
    linarith [hlog_lhs, hlog_rhs, hst1, hst2, him_arg1, him_arg2, hsin_ub, hz₁_log, hz₂_log,
      hz1_split, hpi_comb, ht_cancel, hre_lin, harg_re_lin, hlog2_comb, hK_neg]
  rw [hG_inv, hprod_eq]
  calc riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * σ) *
        (‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
          (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi))
      < riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * σ) *
          (c * (Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2))) :=
        mul_lt_mul_of_pos_left hcore_lt hlam_pow_pos
    _ = c * riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * σ) *
          (Real.exp (t / 2) * (‖z₁‖ / (2 * Real.exp 1)) ^ (σ - 1 / 2)) := by ring

/-- Counterexample showing the $\prod_{i=1}^k e^{\alpha_i t}$ factor in Lemma 2.4
(`\label{Chi Bound}`, `main.tex:345-350, 372-389`) fails on `riemannZetaSeries` even after
correcting $\lambda^{2\sigma-\delta}$ to $\lambda^{\delta - 2\sigma}$. -/
theorem errata_chi_bound_exp_t (c σ₀ t₀ : ℝ) (hc : 0 < c) :
    ∃ s : ℂ, σ₀ ≤ s.re ∧ t₀ ≤ s.im ∧
      ‖(riemannZetaSeries.G s)⁻¹‖ <
        c * riemannZetaSeries.lamFactor ^ (riemannZetaSeries.δ - 2 * s.re) *
          (∏ i : Fin riemannZetaSeries.k,
            Real.exp (riemannZetaSeries.α i * s.im) *
              (‖(riemannZetaSeries.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
                (riemannZetaSeries.α i * (2 * s.re - riemannZetaSeries.δ))) := by
  obtain ⟨t, ht₀, ht⟩ := errata_chi_bound_exp_t_of_re c (max σ₀ 2) t₀ hc (le_max_right _ _)
  exact ⟨((max σ₀ 2 : ℝ) : ℂ) + (t : ℂ) * I, by simp, by simp [ht₀],
    by simpa using ht⟩

/-! ### 4. Theorems 2 & 3: Counterexamples to `Theorem 1.3` when $a_1 = 0$ -/

private lemma count_wrong_psi_counterexample (a : ℂ) (ψ_wrong : ℝ)
    (hdiff : ψ_wrong ≠ zeroFirstSeries.psiShift a)
    (T_a γ C_a : ℝ) :
    ∃ T U : ℝ, T_a * (2 : ℝ) ^ γ ≤ T ∧ 0 < U ∧
      C_a * (2 : ℝ) ^ γ * Real.log (T + U) <
        |(zeroFirstSeries.aValueCount 2 a T U : ℝ) -
          ((zeroFirstSeries.A / Real.pi) *
            ((T + U) * Real.log (T + U) - T * Real.log T) +
            ((zeroFirstSeries.B - Real.log zeroFirstSeries.lamFactor + ψ_wrong) / Real.pi) *
              U)| := by
  obtain ⟨T_p, γ_p, C_p, hTp, hγp, hCp, hasymp⟩ := zeroFirstSeries.aValueCount_asymptotic a
  let δ_ψ : ℝ := |ψ_wrong - zeroFirstSeries.psiShift a| / Real.pi
  have hδ_ψ : 0 < δ_ψ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hdiff)) Real.pi_pos
  let c_err : ℝ := max C_a 0 * (2 : ℝ) ^ γ + C_p * (2 : ℝ) ^ γ_p
  have hc_err : 0 < c_err := by positivity
  let T : ℝ := max (T_a * (2 : ℝ) ^ γ) (max (T_p * (2 : ℝ) ^ γ_p) 2)
  have hT_p : T_p * (2 : ℝ) ^ γ_p ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_2 : 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  let K : ℝ := max T ((2 * Real.sqrt 2 * c_err) / δ_ψ + 1)
  have hKT : T ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  let U : ℝ := K ^ 2
  have hU_pos : 0 < U := sq_pos_of_pos hK_pos
  have hTU_le : T + U ≤ 2 * K ^ 2 := by
    have : T ≤ U := hKT.trans (le_self_pow₀ hK1 (by norm_num))
    dsimp [U]; linarith
  have hTU_pos : 0 < T + U := by linarith
  have hsqrt_le : Real.sqrt (T + U) ≤ Real.sqrt 2 * K := by
    calc Real.sqrt (T + U) ≤ Real.sqrt (2 * K ^ 2) := Real.sqrt_le_sqrt hTU_le
      _ = Real.sqrt 2 * K := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hK_pos.le]
  have hlog_lt : Real.log (T + U) < 2 * Real.sqrt 2 * K := by
    have hsqrt_pos : 0 < Real.sqrt (T + U) := Real.sqrt_pos.mpr hTU_pos
    calc Real.log (T + U) = Real.log (Real.sqrt (T + U) ^ 2) := by rw [Real.sq_sqrt hTU_pos.le]
      _ = 2 * Real.log (Real.sqrt (T + U)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt (T + U) - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      _ < 2 * Real.sqrt 2 * K := by linarith
  have hδU_gt : c_err * Real.log (T + U) < δ_ψ * U := by
    have h1 : 2 * Real.sqrt 2 * c_err < δ_ψ * K :=
      ((div_lt_iff₀ hδ_ψ).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))).trans_eq
        (mul_comm _ _)
    calc c_err * Real.log (T + U) < c_err * (2 * Real.sqrt 2 * K) :=
          mul_lt_mul_of_pos_left hlog_lt hc_err
      _ = (2 * Real.sqrt 2 * c_err) * K := by ring
      _ < (δ_ψ * K) * K := mul_lt_mul_of_pos_right h1 hK_pos
      _ = δ_ψ * U := by dsimp [U]; ring
  have hbd := hasymp (le_refl 2) hT_p hU_pos.le
  norm_num at hbd
  let X_true : ℝ := (zeroFirstSeries.aValueCount 2 a T U : ℝ) -
    ((zeroFirstSeries.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
      ((zeroFirstSeries.B - Real.log zeroFirstSeries.lamFactor +
        zeroFirstSeries.psiShift a) / Real.pi) * U)
  let X_wrong : ℝ := (zeroFirstSeries.aValueCount 2 a T U : ℝ) -
    ((zeroFirstSeries.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
      ((zeroFirstSeries.B - Real.log zeroFirstSeries.lamFactor + ψ_wrong) / Real.pi) * U)
  have hnorm_shift : |X_true - X_wrong| = δ_ψ * U := by
    rw [show X_true - X_wrong = ((ψ_wrong - zeroFirstSeries.psiShift a) / Real.pi) * U by
      dsimp [X_true, X_wrong]; ring, abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hU_pos]
  have htri : δ_ψ * U ≤ |X_true| + |X_wrong| := by rw [← hnorm_shift]; exact abs_sub X_true X_wrong
  refine ⟨T, U, le_max_left _ _, hU_pos, ?_⟩
  have heq_err : c_err * Real.log (T + U) =
      max C_a 0 * (2 : ℝ) ^ γ * Real.log (T + U) + C_p * (2 : ℝ) ^ γ_p * Real.log (T + U) := by
    dsimp [c_err]; ring
  have hlog_pos : 0 < Real.log (T + U) := Real.log_pos (by linarith)
  have hCa_le : C_a * (2 : ℝ) ^ γ * Real.log (T + U) ≤
      max C_a 0 * (2 : ℝ) ^ γ * Real.log (T + U) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg zero_le_two _))
      hlog_pos.le
  change C_a * (2 : ℝ) ^ γ * Real.log (T + U) < |X_wrong|
  have hbd' : |X_true| ≤ C_p * (2 : ℝ) ^ γ_p * Real.log (T + U) := hbd
  linarith

/-- Counterexample showing the sign error $2\Psi = +\log \lambda_2$ in Theorem 1.3
(`\label{Count}`, `main.tex:226-227`) fails on `zeroFirstSeries` when $a = 1 \neq a_1 = 0$. -/
theorem errata_count_psi_nonzero_a_zero_a1 (T_a γ C_a : ℝ) :
    ∃ T U : ℝ, T_a * (2 : ℝ) ^ γ ≤ T ∧ 0 < U ∧
      C_a * (2 : ℝ) ^ γ * Real.log (T + U) <
        |(zeroFirstSeries.aValueCount 2 1 T U : ℝ) -
          ((zeroFirstSeries.A / Real.pi) *
            ((T + U) * Real.log (T + U) - T * Real.log T) +
            ((zeroFirstSeries.B - Real.log zeroFirstSeries.lamFactor +
              Real.log 2 / 2) / Real.pi) * U)| := by
  refine count_wrong_psi_counterexample 1 (Real.log 2 / 2) ?_ T_a γ C_a
  rw [zeroFirstSeries_psiShift_one]; linarith [Real.log_pos one_lt_two]

/-- Counterexample showing the omitted shift $2\Psi = 0$ in Theorem 1.3 (`\label{Count}`,
`main.tex:226-230`) fails on `zeroFirstSeries` when $a = a_1 = 0$. -/
theorem errata_count_psi_zero_a_zero_a1 (T_a γ C_a : ℝ) :
    ∃ T U : ℝ, T_a * (2 : ℝ) ^ γ ≤ T ∧ 0 < U ∧
      C_a * (2 : ℝ) ^ γ * Real.log (T + U) <
        |(zeroFirstSeries.aValueCount 2 0 T U : ℝ) -
          ((zeroFirstSeries.A / Real.pi) *
            ((T + U) * Real.log (T + U) - T * Real.log T) +
            ((zeroFirstSeries.B - Real.log zeroFirstSeries.lamFactor) / Real.pi) * U)| := by
  simpa using count_wrong_psi_counterexample 0 0 (by
    rw [zeroFirstSeries_psiShift_zero]; linarith [Real.log_pos one_lt_two]) T_a γ C_a

/-! ### 5. Theorem 4: Counterexample to `Theorem 1.5` for Small $U$ -/

private lemma re_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
private lemma im_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

private lemma riemannZetaSeries_h_one_eq (a s : ℂ) :
    riemannZetaSeries.h 1 a s = (1 - a) + riemannZetaSeries.G s := by
  rw [GeneralDirichletSeries.h_def, GeneralDirichletSeries.zetaApprox_def,
    GeneralDirichletSeries.F_def, GeneralDirichletSeries.F_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, riemannZetaSeries_a, riemannZetaSeries_lam,
    Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one]; ring

private lemma riemannZetaSeries_h_not_identically_zero (N : ℕ) (hN : 1 ≤ N) (a : ℂ) :
    ∃ s₀ : ℂ, 0 < s₀.im ∧ riemannZetaSeries.h N a s₀ ≠ 0 := by
  obtain ⟨t_G, ht_G, hdecay⟩ := riemannZetaSeries.exists_t0_for_G_decay
  by_cases hN2 : 2 ≤ N
  · obtain ⟨T_s, hT_s, hstrip⟩ :=
      riemannZetaSeries_strip_of_one_lt_gamma (by norm_num : (1 : ℝ) < 2)
    obtain ⟨σ_a, _, ha⟩ := hstrip a
    let s₀ : ℂ := ((-(σ_a * (N : ℝ) ^ (2 : ℝ)) : ℝ) : ℂ) + (T_s : ℂ) * I
    have hs₀_im : s₀.im = T_s := im_ofReal_add_mul_I _ _
    have hs₀_re : s₀.re = -(σ_a * (N : ℝ) ^ (2 : ℝ)) := re_ofReal_add_mul_I _ _
    have h1 : 1 < ‖riemannZetaSeries.h N a s₀‖ := (ha hN2 s₀ (by rw [hs₀_im])).2.1 (by rw [hs₀_re])
    exact ⟨s₀, by rw [hs₀_im]; exact hT_s, norm_pos_iff.mp (lt_trans zero_lt_one h1)⟩
  · have hN1 : N = 1 := by omega
    subst hN1
    by_cases ha1 : a = 1
    · subst ha1
      obtain ⟨σ_G', _, _⟩ := hdecay (1 / 2) 0 0 1 1 (by norm_num) one_pos one_pos (by simp)
      let s₁ : ℂ := (σ_G' : ℂ) + (t_G : ℂ) * I
      have hs₁_im : s₁.im = t_G := im_ofReal_add_mul_I _ _
      have hG_ne : riemannZetaSeries.G s₁ ≠ 0 :=
        riemannZetaSeries.G_ne_zero_of_im_ne_zero (by rw [hs₁_im]; exact ht_G.ne')
      exact ⟨s₁, by rw [hs₁_im]; exact ht_G, by simpa [riemannZetaSeries_h_one_eq] using hG_ne⟩
    · have hnorm_ne : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha1))
      obtain ⟨σ_G', _, hG'⟩ :=
        hdecay (‖1 - a‖ / 2) 0 0 1 1 (half_pos hnorm_ne) one_pos one_pos (by simp)
      let s₁ : ℂ := (σ_G' : ℂ) + (t_G : ℂ) * I
      have hs₁_im : s₁.im = t_G := im_ofReal_add_mul_I _ _
      have hs₁_re : s₁.re = σ_G' := re_ofReal_add_mul_I _ _
      have hlt' : ‖riemannZetaSeries.G s₁‖ < ‖1 - a‖ / 2 := by
        simpa using hG' 1 le_rfl s₁ (by simp [hs₁_re]) (by simp [hs₁_im, abs_of_pos ht_G])
      refine ⟨s₁, by rw [hs₁_im]; exact ht_G, fun h0 ↦ ?_⟩
      rw [riemannZetaSeries_h_one_eq] at h0
      have hneg : riemannZetaSeries.G s₁ = -(1 - a) := eq_neg_of_add_eq_zero_right h0
      rw [hneg, norm_neg] at hlt'; linarith

/-- Counterexample showing that Theorem 1.5 (`\label{Critical Zero}`, `main.tex:260-263`) fails
when small $U > 0$ is permitted: for every $T_0, C \in \mathbb{R}$, there exist $T \ge T_0$ and
$U > 0$ such that $N_{0,0}(T, U) = 0$ while the asymptotic RHS is strictly positive on
`riemannZetaSeries` ($N = 2$). -/
theorem errata_critical_zero_small_U (T₀ C : ℝ) :
    ∃ T U : ℝ, T₀ ≤ T ∧ 0 < U ∧
      (riemannZetaSeries.aValueCriticalCount 2 0 T U : ℝ) <
        (riemannZetaSeries.A / Real.pi) *
          ((T + U) * Real.log (T + U) - T * Real.log T) -
          C * (U * Real.log (2 : ℝ)) := by
  let T₁ : ℝ := max T₀ (max 4 (Real.exp (2 * Real.pi * (C * Real.log 2 + 1))))
  have hT₁_4 : 4 ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₁_pos : 0 < T₁ := by linarith
  have hlogT₁ : 2 * Real.pi * (C * Real.log 2 + 1) ≤ Real.log T₁ := by
    calc 2 * Real.pi * (C * Real.log 2 + 1)
        = Real.log (Real.exp (2 * Real.pi * (C * Real.log 2 + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log T₁ := Real.log_le_log (Real.exp_pos _)
          ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨s₀, hs₀, hne0⟩ := riemannZetaSeries_h_not_identically_zero 2 (by norm_num) 0
  let γ_line : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + (t : ℂ) * I
  have hγ_inj : Function.Injective γ_line := fun _ _ hEq ↦ by
    simpa [γ_line] using congrArg Complex.im hEq
  let K : Set ℂ := γ_line '' Set.Icc T₁ (T₁ + 1)
  have hfin_K : {z ∈ K | riemannZetaSeries.h 2 0 z = 0}.Finite :=
    riemannZetaSeries.finite_zeros_h_of_isCompact hs₀ hne0
      (isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      (by rintro _ ⟨t, ht, rfl⟩; change 0 < (γ_line t).im; rw [show (γ_line t).im = t by
        simp [γ_line]]; exact lt_of_lt_of_le hT₁_pos ht.1)
  let Z : Set ℝ := {t : ℝ | T₁ < t ∧ t < T₁ + 1 ∧ riemannZetaSeries.h 2 0 (γ_line t) = 0}
  have hZ_fin : Z.Finite :=
    (hfin_K.preimage hγ_inj.injOn).subset fun t ht ↦ ⟨⟨t, ⟨ht.1.le, ht.2.1.le⟩, rfl⟩, ht.2.2⟩
  let m : ℕ := hZ_fin.toFinset.card
  let U : ℝ := 1 / ((m : ℝ) + 1)
  have hU_pos : 0 < U := by positivity
  let a_pt : Fin (m + 1) → ℝ := fun j ↦ T₁ + (j : ℝ) * U
  have hex : ∃ j : Fin (m + 1), ∀ t ∈ Z, ¬ (a_pt j < t ∧ t < a_pt j + U) := by
    by_contra hall
    push Not at hall
    choose t_fn ht_Z ht_mem using hall
    let f_inj : Fin (m + 1) → hZ_fin.toFinset := fun j ↦
      ⟨t_fn j, hZ_fin.mem_toFinset.mpr (ht_Z j)⟩
    have hf_inj : Function.Injective f_inj := by
      intro i j hij
      by_contra hne
      have h_ord : ∀ {p q : Fin (m + 1)}, p < q → t_fn p < t_fn q := by
        intro p q hpq
        have hpq_real : ((p : ℕ) : ℝ) + 1 ≤ ((q : ℕ) : ℝ) := by exact_mod_cast hpq
        exact lt_trans (ht_mem p).2 ((by dsimp [a_pt]; nlinarith : a_pt p + U ≤ a_pt q).trans_lt
          (ht_mem q).1)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (h_ord hlt).ne (congrArg Subtype.val hij)
      · exact (h_ord hlt).ne' (congrArg Subtype.val hij)
    have hcard := Fintype.card_le_of_injective f_inj hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    change m + 1 ≤ m at hcard; omega
  obtain ⟨j, hj⟩ := hex
  let T : ℝ := a_pt j
  have hT_ge_T₁ : T₁ ≤ T := by
    dsimp [T, a_pt]; linarith [mul_nonneg (Nat.cast_nonneg (j : ℕ)) hU_pos.le]
  have hTU_le : T + U ≤ T₁ + 1 := by
    dsimp [T, a_pt]
    have hj_le : ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast j.isLt
    have h1 := mul_le_mul_of_nonneg_right hj_le hU_pos.le
    have h2 : ((m : ℝ) + 1) * U = 1 := by
      dsimp [U]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    linarith
  have hno_zeros :
      ∀ s : ℂ, s ∈ {w : ℂ | w.re = riemannZetaSeries.δ / 2 ∧ T < w.im ∧ w.im < T + U} →
        riemannZetaSeries.h 2 0 s ≠ 0 := by
    rintro s ⟨hsre, hsim1, hsim2⟩ hs0
    have hsre' : s.re = 1 / 2 := by simpa [riemannZetaSeries_δ] using hsre
    have hs_eq : γ_line s.im = s := Complex.ext (by simp [γ_line, hsre']) (by simp [γ_line])
    exact hj s.im ⟨lt_of_le_of_lt hT_ge_T₁ hsim1, lt_of_lt_of_le hsim2 hTU_le,
      by rwa [hs_eq]⟩ ⟨hsim1, hsim2⟩
  have hcount_zero : riemannZetaSeries.aValueCriticalCount 2 0 T U = 0 := by
    rw [GeneralDirichletSeries.aValueCriticalCount_def, TauCeti.zeroCount_def]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_uhp : s ∈ {w : ℂ | 0 < w.im} := lt_trans (lt_of_lt_of_le hT₁_pos hT_ge_T₁) hs.2.1
    have hana : AnalyticAt ℂ (riemannZetaSeries.h 2 0) s :=
      riemannZetaSeries.analyticOnNhd_h_upperHalfPlane 2 0 s hs_uhp
    have hm : MeromorphicOn (riemannZetaSeries.h 2 0) {w : ℂ | 0 < w.im} :=
      (riemannZetaSeries.analyticOnNhd_h_upperHalfPlane 2 0).meromorphicOn
    rw [hm.divisor_eq_analyticOrderNatAt hana hs_uhp, Int.toNat_natCast,
      analyticOrderNatAt, hana.analyticOrderAt_eq_zero.mpr (hno_zeros s hs), ENat.toNat_zero]
  have hT_pos : 0 < T := lt_of_lt_of_le hT₁_pos hT_ge_T₁
  have hlog_mono : Real.log T ≤ Real.log (T + U) := Real.log_le_log hT_pos (by linarith)
  have hmain_ge : U * Real.log T₁ ≤ (T + U) * Real.log (T + U) - T * Real.log T := by
    calc U * Real.log T₁ ≤ U * Real.log (T + U) :=
          mul_le_mul_of_nonneg_left ((Real.log_le_log hT₁_pos hT_ge_T₁).trans hlog_mono)
            hU_pos.le
      _ ≤ U * Real.log (T + U) + T * (Real.log (T + U) - Real.log T) := by
          linarith [mul_nonneg hT_pos.le (sub_nonneg.mpr hlog_mono)]
      _ = (T + U) * Real.log (T + U) - T * Real.log T := by ring
  have hrhs_ge : U ≤
      (riemannZetaSeries.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) -
        C * (U * Real.log (2 : ℝ)) := by
    rw [riemannZetaSeries_A]
    have h1 := mul_le_mul_of_nonneg_left hmain_ge (by positivity : 0 ≤ (1 / 2 : ℝ) / Real.pi)
    have h2 : U * (C * Real.log 2 + 1) ≤ U * (Real.log T₁ / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by linarith)) hU_pos.le
    have h3 : U * (Real.log T₁ / (2 * Real.pi)) = (1 / 2 : ℝ) / Real.pi * (U * Real.log T₁) := by
      ring
    linarith
  refine ⟨T, U, (le_max_left _ _).trans hT_ge_T₁, hU_pos, ?_⟩
  rw [hcount_zero, Nat.cast_zero]; linarith

/-! ### 6. Theorem 5: Counterexample to `Theorem 1.7` Disk Center -/

/-- Counterexample showing that Theorem 1.7 (`\label{Strip}`, `main.tex:292`) fails with the
printed exterior disk center $|a_1 - a|$ in place of $a_1 - a$: for every $N \ge 2$ and
arbitrary $T_0, \sigma_a, \gamma \in \mathbb{R}$, there exists $s \in \mathbb{C}$ with
$T_0 \le \mathrm{Im}(s)$ and $\sigma_a N^\gamma \le \mathrm{Re}(s)$ such that
$\tilde{Z}_N(s) - 2$ lies outside the ball centered at $|a_1 - 2|$ of radius
$|a_1 - 2| / 2$. -/
theorem errata_strip_disk_center {N : ℕ} (hN : 2 ≤ N) (T₀ σ_a γ : ℝ) :
    ∃ s : ℂ, T₀ ≤ s.im ∧ σ_a * (N : ℝ) ^ γ ≤ s.re ∧
      riemannZetaSeries.h N 2 s ∉
        Metric.ball ((‖riemannZetaSeries.a 1 - (2 : ℂ)‖ : ℝ) : ℂ)
          (‖riemannZetaSeries.a 1 - (2 : ℂ)‖ / 2) := by
  obtain ⟨T_s, _, hstrip⟩ := riemannZetaSeries_strip_of_one_lt_gamma (by norm_num : (1 : ℝ) < 2)
  obtain ⟨σ_2, _, ha⟩ := hstrip (2 : ℂ)
  let t : ℝ := max T₀ T_s
  let σ : ℝ := max (σ_a * (N : ℝ) ^ γ) (σ_2 * (N : ℝ) ^ (2 : ℝ))
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_im : s.im = t := im_ofReal_add_mul_I σ t
  have hs_re : s.re = σ := re_ofReal_add_mul_I σ t
  have hne : (2 : ℂ) ≠ riemannZetaSeries.a 1 := by
    rw [riemannZetaSeries_a]
    norm_num
  have hball := ((ha hN s (hs_im ▸ le_max_right T₀ T_s)).1
    (hs_re ▸ le_max_right (σ_a * (N : ℝ) ^ γ) (σ_2 * (N : ℝ) ^ (2 : ℝ)))).1 hne
  refine ⟨s, hs_im ▸ le_max_left T₀ T_s, hs_re ▸ le_max_left _ _, fun hmem ↦ ?_⟩
  rw [riemannZetaSeries_a] at hball hmem
  have h1 : dist (riemannZetaSeries.h N 2 s) (-1 : ℂ) < 1 / 2 := by
    simpa [Metric.mem_ball, show (1 : ℂ) - 2 = -1 by norm_num] using hball
  have h2 : dist (riemannZetaSeries.h N 2 s) (1 : ℂ) < 1 / 2 := by
    have hnorm : ‖(1 : ℂ) - 2‖ = 1 := by norm_num
    simpa [Metric.mem_ball, hnorm] using hmem
  have hdist : dist (1 : ℂ) (-1 : ℂ) = 2 := by
    rw [Complex.dist_eq, show (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) by norm_num]
    norm_num
  have htri : dist (1 : ℂ) (-1 : ℂ) ≤
      dist (1 : ℂ) (riemannZetaSeries.h N 2 s) + dist (riemannZetaSeries.h N 2 s) (-1 : ℂ) :=
    dist_triangle (1 : ℂ) (riemannZetaSeries.h N 2 s) (-1 : ℂ)
  rw [hdist, dist_comm (1 : ℂ) _] at htri
  linarith

end Papers.arxiv_2411_08364

