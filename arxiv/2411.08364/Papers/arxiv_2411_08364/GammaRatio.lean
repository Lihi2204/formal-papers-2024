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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import Papers.arxiv_2411_08364.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import PaperLib.Analysis.SpecialFunctions.VerticalStirling

/-!
# Gamma-Ratio Asymptotics, Decay Bounds, and Sectorial Estimates

This module establishes the asymptotic and modulus bounds of the functional-equation Gamma-ratio
$G(s) = \lambda^{2s - \delta} \Omega(\delta - s) / \Omega(s)$ associated with a
`GeneralDirichletSeries`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08364.exists_gamma_stirling_asymptotic`: multiplicative sectorial Stirling
  asymptotic for $\Gamma(s)$ on $|\arg s| \le \pi - \varepsilon$.
* `Papers.arxiv_2411_08364.norm_digamma_asymptotic_le`: sectorial asymptotic error bound for
  $\psi(s) - \log s + (2s)^{-1}$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_norm_inv_G_ge`: lower bound on
  $|G(s)^{-1}|$ for large $\mathrm{Re}(s)$ and $|\mathrm{Im}(s)|$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_t0_for_G_decay`,
  `GeneralDirichletSeries.exists_norm_G_mul_rpow_lt`: super-exponential horizontal decay of
  $|G(s)| N^{\mu \sigma + \nu} c^\sigma$ for $\sigma \ge \sigma_0 N^\gamma$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_log_norm_G_le_of_im_ge`,
  `GeneralDirichletSeries.exists_norm_G_le_of_im_ge`: sectorial upper bound on $\log |G(w)|$ and
  $|G(w)|$ for $2|w.\mathrm{re}| \le |w.\mathrm{im}|$ and large $|w.\mathrm{im}|$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`, Sections 2 and 4):
* Lemma 2.2: `exists_gamma_stirling_asymptotic`
* Lemma 2.3: `norm_digamma_asymptotic_le`
* Lemma 2.4 (`\label{Chi Bound}`, repaired): `GeneralDirichletSeries.exists_norm_inv_G_ge`
* Lemma 2.5 and Remark 1.8:
  `GeneralDirichletSeries.exists_t0_for_G_decay`,
  `GeneralDirichletSeries.exists_norm_G_mul_rpow_lt`
* `\eqref{ubdgn}`: `GeneralDirichletSeries.exists_log_norm_G_le_of_im_ge`,
  `GeneralDirichletSeries.exists_norm_G_le_of_im_ge`

## Formalization Notes

Lemma 2.4 (`\label{Chi Bound}`, `main.tex:345-350, 372-389`) prints $\lambda^{2\sigma-\delta}$ in
place of $\lambda^{\delta - 2\sigma}$ and includes a spurious $\prod_{i=1}^k e^{\alpha_i t}$ factor
(caused by bounding $|\sin(\pi z_2)| \gg e^{\pi\alpha_i t}$ while omitting Stirling's
$e^{-\mathrm{Im}(z)\arg(z)}$ exponential decay on both $\Gamma$-factors, whose product cancels
$e^{\pi\alpha_i t}$ as $t \to +\infty$). `GeneralDirichletSeries.exists_norm_inv_G_ge` proves the
repaired bound with $\lambda^{\delta - 2\sigma}$ and without $\prod_{i=1}^k e^{\alpha_i t}$;
counterexamples to both the $\lambda$-sign and the $\prod_{i=1}^k e^{\alpha_i t}$ factor are proved
in `Papers/arxiv_2411_08364/Sharpness.lean`. See `README.md#formalization-notes`.
-/

public section

open Complex Filter Set Topology

namespace Papers.arxiv_2411_08364

/-! ### Sectorial Stirling and digamma asymptotics -/

private lemma exp_stirlingApprox_zero_eq {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    Complex.exp (Complex.stirlingApprox 0 s) =
      ((2 * Real.pi : ℂ) / s) ^ ((1 / 2 : ℝ) : ℂ) * (s / (Real.exp 1 : ℂ)) ^ s := by
  have hs0 : s ≠ 0 := Complex.slitPlane_ne_zero hs
  have harg : s.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hs).1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he1_ne : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he1_pos.ne'
  have hdiv1_ne : (2 * Real.pi : ℂ) / s ≠ 0 :=
    div_ne_zero (by push_cast at h2pi_ne; exact h2pi_ne) hs0
  have hdiv2_ne : s / (Real.exp 1 : ℂ) ≠ 0 := div_ne_zero hs0 he1_ne
  have hlog_div1 : Complex.log ((2 * Real.pi : ℂ) / s) =
      (Real.log (2 * Real.pi) : ℂ) - Complex.log s := by
    rw [show (2 * Real.pi : ℂ) / s = ((2 * Real.pi : ℝ) : ℂ) * s⁻¹ by
          push_cast; rw [div_eq_mul_inv],
      Complex.log_ofReal_mul h2pi_pos (inv_ne_zero hs0),
      Complex.log_inv s harg, sub_eq_add_neg]
  have hlog_div2 : Complex.log (s / (Real.exp 1 : ℂ)) = Complex.log s - 1 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.log_mul_ofReal (Real.exp 1)⁻¹ (inv_pos.mpr he1_pos) s hs0,
      Real.log_inv, Real.log_exp, Complex.ofReal_neg, Complex.ofReal_one,
      add_comm, sub_eq_add_neg]
  rw [Complex.stirlingApprox_zero,
    Complex.cpow_def_of_ne_zero hdiv1_ne, Complex.cpow_def_of_ne_zero hdiv2_ne,
    ← Complex.exp_add, hlog_div1, hlog_div2]
  congr 1
  norm_num
  ring

/-- Sectorial multiplicative Stirling asymptotic for `Complex.Gamma s` on
`|\mathrm{arg}(s)| \le \pi - \varepsilon` for large `\|s\|`. -/
theorem exists_gamma_stirling_asymptotic {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, |s.arg| ≤ Real.pi - ε → R₀ ≤ ‖s‖ →
        ‖Complex.Gamma s / (((2 * Real.pi : ℂ) / s) ^ ((1 / 2 : ℝ) : ℂ) *
          (s / (Real.exp 1 : ℂ)) ^ s) - 1‖ ≤ C / ‖s‖ := by
  set K : ℝ := Complex.stirlingSectorConst 0 ε
  have hK : 0 ≤ K := Complex.stirlingSectorConst_nonneg 0 hε hεπ
  refine ⟨max 1 K, le_max_left _ _, 2 * K, by positivity, fun s hs hR ↦ ?_⟩
  have h1 : 1 ≤ ‖s‖ := (le_max_left 1 K).trans hR
  have hs0 : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)
  have hslit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_of_abs_arg_le hε hs hs0
  have hlarge : K ≤ ‖s‖ ^ (max 0 1) := by
    simpa [show max (0 : ℕ) 1 = 1 by rfl] using (le_max_right 1 K).trans hR
  rw [← exp_stirlingApprox_zero_eq hslit]
  have hbound := Complex.norm_Gamma_div_exp_stirlingApprox_sub_one_le 0 hε hεπ hs hs0 hlarge
  change ‖Complex.Gamma s / Complex.exp (Complex.stirlingApprox 0 s) - 1‖ ≤
      2 * K / ‖s‖ ^ (max 0 1) at hbound
  simpa [show max (0 : ℕ) 1 = 1 by rfl] using hbound

/-- Sectorial asymptotic error bound for the digamma function:
`\|\psi(s) - \log s + (2s)^{-1}\| \le 2 / ((1 - \cos \varepsilon)^3 \|s\|^2)`
whenever `|\mathrm{arg}(s)| \le \pi - \varepsilon`. -/
theorem norm_digamma_asymptotic_le {s : ℂ} {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi)
    (hs : |s.arg| ≤ Real.pi - ε) :
    ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤
      2 / ((1 - Real.cos ε) ^ 3 * ‖s‖ ^ 2) :=
  Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le hε hεπ hs

namespace GeneralDirichletSeries

variable (d : GeneralDirichletSeries)

/-! ### Gamma-ratio lower bound and horizontal decay -/

private lemma abs_sinh_le_norm_sin (x y : ℝ) :
    |Real.sinh y| ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ := by
  have hsin : Complex.sin ((x : ℂ) + (y : ℂ) * I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    push_cast; ring
  have hre : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).re = Real.sin x * Real.cosh y := by
    rw [hsin]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).im = Real.cos x * Real.sinh y := by
    rw [hsin]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hsq : (Real.sinh y) ^ 2 ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcosh : (Real.sinh y) ^ 2 ≤ (Real.cosh y) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq y]
    calc (Real.sinh y) ^ 2
        = (Real.sin x ^ 2 + Real.cos x ^ 2) * (Real.sinh y) ^ 2 := by
            rw [Real.sin_sq_add_cos_sq, one_mul]
      _ = Real.sin x ^ 2 * Real.sinh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 := by ring
      _ ≤ Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 := by
            gcongr
      _ = (Real.sin x * Real.cosh y) * (Real.sin x * Real.cosh y) +
            (Real.cos x * Real.sinh y) * (Real.cos x * Real.sinh y) := by ring
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private lemma exp_div_four_le_sinh {y : ℝ} (hy : Real.log 2 ≤ 2 * y) :
    Real.exp y / 4 ≤ Real.sinh y := by
  have hy_nonneg : 0 ≤ y := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hexp_le : Real.exp (-y) ≤ Real.exp y / 2 := by
    have h1 : Real.exp (-2 * y) ≤ (2 : ℝ)⁻¹ := by
      rw [show (-2 * y : ℝ) = -(2 * y) by ring, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp hy
    have hmul : Real.exp (-y) = Real.exp y * Real.exp (-2 * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    nlinarith [Real.exp_pos y]
  rw [Real.sinh_eq]
  linarith

private lemma single_gamma_ratio_lower {α β δ : ℝ} (hα : 0 < α) {s : ℂ}
    (hsre : 2 * (|β| + |1 - α * δ - β| + 1) ≤ α * s.re)
    (_hsre_pos : 0 < 2 * s.re - δ)
    (hsim : Real.log 2 ≤ 2 * Real.pi * α * s.im) :
    (Real.exp (-5) / 2) * (‖(α : ℂ) * s‖ / (2 * Real.exp 1)) ^ (α * (2 * s.re - δ)) ≤
      ‖Complex.Gamma ((α : ℂ) * s + (β : ℂ)) /
        Complex.Gamma ((α : ℂ) * ((δ : ℂ) - s) + (β : ℂ))‖ := by
  set z₁ : ℂ := (α : ℂ) * s + (β : ℂ)
  set z₂ : ℂ := (α : ℂ) * s + 1 - (α : ℂ) * (δ : ℂ) - (β : ℂ)
  set w : ℂ := (α : ℂ) * ((δ : ℂ) - s) + (β : ℂ)
  have hw_eq : 1 - z₂ = w := by simp only [z₂, w]; ring
  have hsim_pos : 0 < s.im := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    by_contra hle
    have hle' : s.im ≤ 0 := le_of_not_gt hle
    have hnonpos : 2 * Real.pi * α * s.im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle'
    linarith
  have hz₁_re : 1 ≤ z₁.re := by
    have h : z₁.re = α * s.re + β := by simp [z₁]
    have hβ : -|β| ≤ β := neg_abs_le β
    have h1 : 0 ≤ |1 - α * δ - β| := abs_nonneg _
    have h2 : 0 ≤ |β| := abs_nonneg _
    linarith
  have hz₂_re : 1 ≤ z₂.re := by
    have h : z₂.re = α * s.re + (1 - α * δ - β) := by simp [z₂]; ring
    have h1 : -|1 - α * δ - β| ≤ 1 - α * δ - β := neg_abs_le _
    have h2 : 0 ≤ |β| := abs_nonneg _
    have h3 : 0 ≤ |1 - α * δ - β| := abs_nonneg _
    linarith
  have hz₁_im : z₁.im = α * s.im := by simp [z₁]
  have hz₂_im : z₂.im = α * s.im := by simp [z₂]
  have hw_im : w.im = -(α * s.im) := by simp [w]
  have hw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have him := congrArg Complex.im hm
    simp only [hw_im, neg_im, natCast_im, neg_zero] at him
    nlinarith
  have hsin_lower : Real.exp (Real.pi * α * s.im) / 4 ≤
      ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ := by
    have hsplit : (Real.pi : ℂ) * z₂ =
        ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * α * s.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [z₂]
      · simp [hz₂_im]; ring
    rw [hsplit]
    have h1 := exp_div_four_le_sinh (y := Real.pi * α * s.im) (by linarith)
    have h2 := abs_sinh_le_norm_sin (Real.pi * z₂.re) (Real.pi * α * s.im)
    have hpos : 0 ≤ Real.sinh (Real.pi * α * s.im) := by
      linarith [Real.exp_pos (Real.pi * α * s.im)]
    rw [abs_of_nonneg hpos] at h2
    exact h1.trans h2
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * z₂) ≠ 0 := by
    rw [← norm_pos_iff]
    linarith [Real.exp_pos (Real.pi * α * s.im)]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z₂
  rw [hw_eq] at hrefl
  have hratio : Complex.Gamma z₁ / Complex.Gamma w =
      Complex.Gamma z₁ * Complex.Gamma z₂ *
        (Complex.sin ((Real.pi : ℂ) * z₂) / (Real.pi : ℂ)) := by
    calc Complex.Gamma z₁ / Complex.Gamma w
        = Complex.Gamma z₁ / Complex.Gamma w *
            (Complex.Gamma z₂ * Complex.Gamma w *
              Complex.sin ((Real.pi : ℂ) * z₂) / (Real.pi : ℂ)) := by
            rw [hrefl]; field_simp [hpi_ne, hsin_ne]
      _ = Complex.Gamma z₁ * Complex.Gamma z₂ *
            (Complex.sin ((Real.pi : ℂ) * z₂) / (Real.pi : ℂ)) := by
            field_simp [hw_ne, hpi_ne]
  have hz_log_bound : ∀ z : ℂ, 1 ≤ z.re → 0 < z.im →
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 - 2 ≤
        Real.log ‖Complex.Gamma z‖ := by
    intro z hzre hzim
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre; linarith
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hnorm1 : 1 ≤ ‖z‖ :=
      hzre.trans (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
    have harg_le : |z.arg| ≤ Real.pi - Real.pi / 2 := by
      have h := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)
      linarith
    have hst := Complex.norm_logGamma_sub_stirlingApprox_le 0
      (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) harg_le hz0
    have hconst : Complex.stirlingSectorConst 0 (Real.pi / 2) = 2 := by
      rw [Complex.stirlingSectorConst_zero, Real.cos_pi_div_two]; norm_num
    rw [hconst, show max (0 : ℕ) 1 = 1 by rfl, pow_one] at hst
    have hre_sub : |(TauCeti.logGamma z - Complex.stirlingApprox 0 z).re| ≤ 2 := by
      calc |(TauCeti.logGamma z - Complex.stirlingApprox 0 z).re|
          ≤ ‖TauCeti.logGamma z - Complex.stirlingApprox 0 z‖ := Complex.abs_re_le_norm _
        _ ≤ 2 / ‖z‖ := hst
        _ ≤ 2 := div_le_self zero_le_two hnorm1
    have hre_st : (Complex.stirlingApprox 0 z).re =
        (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 := by
      rw [Complex.stirlingApprox_zero]
      simp only [add_re, sub_re, mul_re, ofReal_re, Complex.log_re, Complex.log_im,
        div_ofNat_re, one_re]
      norm_num
    have hlogG := TauCeti.logGamma_re hslit
    rw [sub_re, hlogG, hre_st, abs_le] at hre_sub
    linarith [hre_sub.1]
  have hG1 := hz_log_bound z₁ hz₁_re (by rw [hz₁_im]; positivity)
  have hG2 := hz_log_bound z₂ hz₂_re (by rw [hz₂_im]; positivity)
  have harg1 : z₁.arg ≤ Real.pi / 2 :=
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith))).2
  have harg2 : z₂.arg ≤ Real.pi / 2 :=
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith))).2
  have hαs_norm : 2 * (|β| + |1 - α * δ - β| + 1) ≤ ‖(α : ℂ) * s‖ := by
    have hre : ((α : ℂ) * s).re = α * s.re := by simp
    exact hsre.trans (by rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hnorm_z₁ : ‖(α : ℂ) * s‖ / 2 ≤ ‖z₁‖ := by
    have htri := norm_sub_le ((α : ℂ) * s + (β : ℂ)) (β : ℂ)
    have hsub : (α : ℂ) * s + (β : ℂ) - (β : ℂ) = (α : ℂ) * s := by ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs] at htri
    change ‖(α : ℂ) * s‖ ≤ ‖z₁‖ + |β| at htri
    have h0 : 0 ≤ |1 - α * δ - β| := abs_nonneg _
    linarith
  have hnorm_z₂ : ‖(α : ℂ) * s‖ / 2 ≤ ‖z₂‖ := by
    have hz₂_eq : z₂ = (α : ℂ) * s + ((1 - α * δ - β : ℝ) : ℂ) := by
      simp only [z₂]; push_cast; ring
    have htri := norm_sub_le z₂ ((1 - α * δ - β : ℝ) : ℂ)
    have hsub : z₂ - ((1 - α * δ - β : ℝ) : ℂ) = (α : ℂ) * s := by rw [hz₂_eq]; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs] at htri
    have h0 : 0 ≤ |β| := abs_nonneg _
    linarith
  have hhalf_pos : 0 < ‖(α : ℂ) * s‖ / 2 := by
    have h0 : 0 ≤ |β| := abs_nonneg _
    have h1 : 0 ≤ |1 - α * δ - β| := abs_nonneg _
    linarith
  have hlog_z₁ : Real.log (‖(α : ℂ) * s‖ / 2) ≤ Real.log ‖z₁‖ :=
    Real.log_le_log hhalf_pos hnorm_z₁
  have hlog_z₂ : Real.log (‖(α : ℂ) * s‖ / 2) ≤ Real.log ‖z₂‖ :=
    Real.log_le_log hhalf_pos hnorm_z₂
  have hz₁_half : 0 ≤ z₁.re - 1 / 2 := by linarith
  have hz₂_half : 0 ≤ z₂.re - 1 / 2 := by linarith
  have hsum_re : z₁.re + z₂.re = α * (2 * s.re - δ) + 1 := by
    simp only [z₁, z₂, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re]
    ring
  have hG_prod : ‖Complex.Gamma z₁‖ ≠ 0 ∧ ‖Complex.Gamma z₂‖ ≠ 0 := by
    refine ⟨norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith)),
      norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))⟩
  have hnorm_eq : ‖Complex.Gamma z₁ / Complex.Gamma w‖ =
      ‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
        (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
    rw [hratio, norm_mul, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsin_div : Real.exp (Real.pi * α * s.im) / (4 * Real.pi) ≤
      ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi := by
    have := div_le_div_of_nonneg_right hsin_lower Real.pi_pos.le
    simpa [div_div] using this
  have hαs_pos : 0 < ‖(α : ℂ) * s‖ := by linarith
  have hrhs_pos : 0 < ‖(α : ℂ) * s‖ / (2 * Real.exp 1) := by positivity
  have hlog_rhs : Real.log (‖(α : ℂ) * s‖ / (2 * Real.exp 1)) =
      Real.log (‖(α : ℂ) * s‖ / 2) - 1 := by
    rw [show ‖(α : ℂ) * s‖ / (2 * Real.exp 1) = (‖(α : ℂ) * s‖ / 2) / Real.exp 1 by ring,
      Real.log_div hhalf_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_target : Real.log ((Real.exp (-5) / 2) *
      (‖(α : ℂ) * s‖ / (2 * Real.exp 1)) ^ (α * (2 * s.re - δ))) ≤
      Real.log ‖Complex.Gamma z₁ / Complex.Gamma w‖ := by
    have hsin_div_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi :=
      lt_of_lt_of_le (by positivity) hsin_div
    have hlog_eq : Real.log ‖Complex.Gamma z₁ / Complex.Gamma w‖ =
        Real.log ‖Complex.Gamma z₁‖ + Real.log ‖Complex.Gamma z₂‖ +
          Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
      rw [hnorm_eq, Real.log_mul (mul_ne_zero hG_prod.1 hG_prod.2) hsin_div_pos.ne',
        Real.log_mul hG_prod.1 hG_prod.2]
    have hlog_sin : Real.pi * α * s.im - Real.log (4 * Real.pi) ≤
        Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
      have hpos_sin : 0 < Real.exp (Real.pi * α * s.im) / (4 * Real.pi) := by positivity
      calc Real.pi * α * s.im - Real.log (4 * Real.pi)
          = Real.log (Real.exp (Real.pi * α * s.im) / (4 * Real.pi)) := by
              rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
        _ ≤ Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) :=
              Real.log_le_log hpos_sin hsin_div
    have harg_bd : z₁.im * z₁.arg + z₂.im * z₂.arg ≤ Real.pi * α * s.im := by
      have h1 : z₁.im * z₁.arg ≤ (α * s.im) * (Real.pi / 2) := by
        rw [hz₁_im]; exact mul_le_mul_of_nonneg_left harg1 (by positivity)
      have h2 : z₂.im * z₂.arg ≤ (α * s.im) * (Real.pi / 2) := by
        rw [hz₂_im]; exact mul_le_mul_of_nonneg_left harg2 (by positivity)
      linarith
    have hlog_left : Real.log ((Real.exp (-5) / 2) *
        (‖(α : ℂ) * s‖ / (2 * Real.exp 1)) ^ (α * (2 * s.re - δ))) =
        (-5 - Real.log 2) + α * (2 * s.re - δ) * (Real.log (‖(α : ℂ) * s‖ / 2) - 1) := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hrhs_pos _).ne',
        Real.log_div (Real.exp_pos (-5)).ne' two_ne_zero, Real.log_exp,
        Real.log_rpow hrhs_pos, hlog_rhs]
    have hlog_pi : Real.log (2 * Real.pi) - Real.log (4 * Real.pi) = -Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        show 2 * Real.pi / (4 * Real.pi) = (2 : ℝ)⁻¹ by field_simp; ring, Real.log_inv]
    have h1 := mul_le_mul_of_nonneg_left hlog_z₁ hz₁_half
    have h2 := mul_le_mul_of_nonneg_left hlog_z₂ hz₂_half
    have hsum_coeff : (z₁.re - 1 / 2) + (z₂.re - 1 / 2) = α * (2 * s.re - δ) := by
      linarith [hsum_re]
    have hcomb : α * (2 * s.re - δ) * (Real.log (‖(α : ℂ) * s‖ / 2) - 1) ≤
        (z₁.re - 1 / 2) * Real.log ‖z₁‖ + (z₂.re - 1 / 2) * Real.log ‖z₂‖ -
          (z₁.re + z₂.re) + 1 := by
      have hmul : α * (2 * s.re - δ) * Real.log (‖(α : ℂ) * s‖ / 2) ≤
          (z₁.re - 1 / 2) * Real.log ‖z₁‖ + (z₂.re - 1 / 2) * Real.log ‖z₂‖ := by
        rw [← hsum_coeff, add_mul]; linarith [h1, h2]
      linarith [hsum_re]
    rw [hlog_left, hlog_eq]
    linarith [hcomb, hG1, hG2, hlog_sin, harg_bd, hlog_pi]
  have hnorm_pos : 0 < ‖Complex.Gamma z₁ / Complex.Gamma w‖ := by
    rw [hnorm_eq]
    refine mul_pos (mul_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith)))
      (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith)))) ?_
    exact div_pos (by linarith [Real.exp_pos (Real.pi * α * s.im)]) Real.pi_pos
  rw [← Real.exp_log (by positivity : 0 < (Real.exp (-5) / 2) *
      (‖(α : ℂ) * s‖ / (2 * Real.exp 1)) ^ (α * (2 * s.re - δ))),
    ← Real.exp_log hnorm_pos]
  exact Real.exp_le_exp.mpr hlog_target

/-- Lower bound on `‖(d.G s)⁻¹‖` for large `s.re` and large `|s.im|`. -/
theorem exists_norm_inv_G_ge (d : GeneralDirichletSeries) :
    ∃ σ₀ t₀ c : ℝ, 0 < σ₀ ∧ 0 < t₀ ∧ 0 < c ∧
      ∀ s : ℂ, σ₀ ≤ s.re → t₀ ≤ |s.im| →
        c * d.lamFactor ^ (d.δ - 2 * s.re) *
          (∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
            (d.α i * (2 * s.re - d.δ))) ≤ ‖(d.G s)⁻¹‖ := by
  have : Nonempty (Fin d.k) := ⟨⟨0, d.k_pos⟩⟩
  let σBound : Fin d.k → ℝ := fun i ↦
    2 * (|d.β i| + |1 - d.α i * d.δ - d.β i| + 1) / d.α i
  let tBound : Fin d.k → ℝ := fun i ↦ Real.log 2 / (2 * Real.pi * d.α i)
  obtain ⟨iσ, _, hiσ⟩ := Finset.exists_max_image Finset.univ σBound Finset.univ_nonempty
  obtain ⟨it, _, hit⟩ := Finset.exists_max_image Finset.univ tBound Finset.univ_nonempty
  refine ⟨max (|d.δ| + 1) (σBound iσ), max 1 (tBound it), (Real.exp (-5) / 2) ^ d.k,
    by positivity, by positivity, by positivity, fun s hsre hsim ↦ ?_⟩
  have hpos_imp : ∀ s' : ℂ, max (|d.δ| + 1) (σBound iσ) ≤ s'.re →
      max 1 (tBound it) ≤ s'.im →
      (Real.exp (-5) / 2) ^ d.k * d.lamFactor ^ (d.δ - 2 * s'.re) *
        (∏ i : Fin d.k, (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
          (d.α i * (2 * s'.re - d.δ))) ≤ ‖(d.G s')⁻¹‖ := by
    intro s' hsre' hsim'
    have hre_pos : 0 < 2 * s'.re - d.δ := by
      have h := (le_max_left _ _).trans hsre'
      linarith [abs_nonneg d.δ, le_abs_self d.δ]
    have hsingle : ∀ i : Fin d.k,
        (Real.exp (-5) / 2) * (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
          (d.α i * (2 * s'.re - d.δ)) ≤
          ‖Complex.Gamma ((d.α i : ℂ) * s' + (d.β i : ℂ)) /
            Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s') + (d.β i : ℂ))‖ := by
      intro i
      refine single_gamma_ratio_lower (d.α_pos i) ?_ hre_pos ?_
      · have h1 := (hiσ i (Finset.mem_univ i)).trans ((le_max_right _ _).trans hsre')
        rw [div_le_iff₀ (d.α_pos i)] at h1
        linarith
      · have h1 := (hit i (Finset.mem_univ i)).trans ((le_max_right _ _).trans hsim')
        have hpos_den : 0 < 2 * Real.pi * d.α i := by positivity [Real.pi_pos, d.α_pos i]
        rw [div_le_iff₀ hpos_den] at h1
        linarith
    have hinv_eq : ‖(d.G s')⁻¹‖ = d.lamFactor ^ (d.δ - 2 * s'.re) *
        ∏ i : Fin d.k, ‖Complex.Gamma ((d.α i : ℂ) * s' + (d.β i : ℂ)) /
          Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s') + (d.β i : ℂ))‖ := by
      rw [d.G_def, norm_inv, norm_mul, norm_div, mul_inv, inv_div,
        d.Ω_def, d.Ω_def, norm_prod, norm_prod, ← Finset.prod_div_distrib]
      congr 1
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos d.lamFactor_pos,
          ← Real.rpow_neg d.lamFactor_pos.le]
        congr 1
        simp only [sub_re, mul_re, ofReal_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
        ring
      · simp_rw [← norm_div]
    rw [hinv_eq]
    have hprod_le : (Real.exp (-5) / 2) ^ d.k *
        (∏ i : Fin d.k, (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
          (d.α i * (2 * s'.re - d.δ))) ≤
        ∏ i : Fin d.k, ‖Complex.Gamma ((d.α i : ℂ) * s' + (d.β i : ℂ)) /
          Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s') + (d.β i : ℂ))‖ := by
      calc (Real.exp (-5) / 2) ^ d.k *
            (∏ i : Fin d.k, (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
              (d.α i * (2 * s'.re - d.δ)))
          = (∏ _i : Fin d.k, (Real.exp (-5) / 2)) *
              (∏ i : Fin d.k, (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
                (d.α i * (2 * s'.re - d.δ))) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ i : Fin d.k, ((Real.exp (-5) / 2) *
              (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^ (d.α i * (2 * s'.re - d.δ))) := by
              rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ i : Fin d.k, ‖Complex.Gamma ((d.α i : ℂ) * s' + (d.β i : ℂ)) /
              Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s') + (d.β i : ℂ))‖ :=
              Finset.prod_le_prod₀
                (fun i _ ↦ mul_nonneg (by positivity)
                  (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (by positivity)) _))
                (fun i _ ↦ hsingle i)
    calc (Real.exp (-5) / 2) ^ d.k * d.lamFactor ^ (d.δ - 2 * s'.re) *
          (∏ i : Fin d.k, (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
            (d.α i * (2 * s'.re - d.δ)))
        = d.lamFactor ^ (d.δ - 2 * s'.re) * ((Real.exp (-5) / 2) ^ d.k *
            (∏ i : Fin d.k, (‖(d.α i : ℂ) * s'‖ / (2 * Real.exp 1)) ^
              (d.α i * (2 * s'.re - d.δ)))) := by ring
      _ ≤ d.lamFactor ^ (d.δ - 2 * s'.re) *
            ∏ i : Fin d.k, ‖Complex.Gamma ((d.α i : ℂ) * s' + (d.β i : ℂ)) /
              Complex.Gamma ((d.α i : ℂ) * ((d.δ : ℂ) - s') + (d.β i : ℂ))‖ := by
            gcongr
            exact (Real.rpow_pos_of_pos d.lamFactor_pos _).le
  rcases le_or_gt 0 s.im with him | him
  · exact hpos_imp s hsre (by rwa [abs_of_nonneg him] at hsim)
  · have hre_eq : (starRingEnd ℂ s).re = s.re := by simp
    have him_eq : (starRingEnd ℂ s).im = |s.im| := by simp [abs_of_neg him]
    have h1 := hpos_imp (starRingEnd ℂ s) (by rwa [hre_eq]) (by rwa [him_eq])
    have hnorm_G : ‖(d.G (starRingEnd ℂ s))⁻¹‖ = ‖(d.G s)⁻¹‖ := by
      rw [d.G_conj, ← map_inv₀, Complex.norm_conj]
    have hnorm_mul : ∀ i : Fin d.k, ‖(d.α i : ℂ) * starRingEnd ℂ s‖ = ‖(d.α i : ℂ) * s‖ := by
      intro i
      rw [show (d.α i : ℂ) * starRingEnd ℂ s = starRingEnd ℂ ((d.α i : ℂ) * s) by
        simp [map_mul, Complex.conj_ofReal], Complex.norm_conj]
    simpa [hre_eq, hnorm_G, hnorm_mul] using h1

/-- Explicit-`γ` super-exponential decay bound for `d.G`: for any fixed `γ > 0` and `μ < 2 A γ`,
`‖d.G s‖ * N^(μ * s.re + ν) * c^(s.re) < ε` whenever `σ₀ * N^γ ≤ s.re` and `t₀ ≤ |s.im|`. -/
theorem exists_t0_for_G_decay (d : GeneralDirichletSeries) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (ε μ ν c γ : ℝ), 0 < ε → 0 < c → 0 < γ → μ < 2 * d.A * γ →
        ∃ σ₀ : ℝ, 0 < σ₀ ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, σ₀ * (N : ℝ) ^ γ ≤ s.re → t₀ ≤ |s.im| →
            ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re < ε := by
  have : Nonempty (Fin d.k) := ⟨⟨0, d.k_pos⟩⟩
  obtain ⟨σ₁, t₀, c₀, hσ₁, ht₀, hc₀, hinvG⟩ := d.exists_norm_inv_G_ge
  obtain ⟨iα, _, hiα⟩ := Finset.exists_min_image Finset.univ d.α Finset.univ_nonempty
  set αmin : ℝ := d.α iα
  have hαmin : 0 < αmin := d.α_pos iα
  refine ⟨t₀, ht₀, fun ε μ ν c γ hε hc hγ hμ ↦ ?_⟩
  set η : ℝ := 2 * d.A * γ - μ
  have hη : 0 < η := by linarith
  set θ : ℝ := min (1 / 2) (η / (4 * d.A * γ))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity [d.A_pos])
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_bound : 2 * d.A * γ * (1 - θ) - μ ≥ η / 2 := by
    have h1 : θ ≤ η / (4 * d.A * γ) := min_le_right _ _
    have hAγ : 0 < 4 * d.A * γ := by positivity [d.A_pos]
    have h2 : 2 * d.A * γ * θ ≤ η / 2 := by
      rw [le_div_iff₀ hAγ] at h1
      linarith
    linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  set L₀ : ℝ := Real.log (1 / (ε * c₀)) + |d.δ| * |Real.log d.lamFactor| +
    d.A * |d.δ| * Real.log (2 * Real.exp 1)
  set M₁ : ℝ := 2 * |Real.log d.lamFactor| + |Real.log c| +
    2 * d.A * Real.log (2 * Real.exp 1) + 2 * d.A * |d.δ| * Real.log (2 * Real.exp 1) + 1
  set R : ℝ := Real.exp (max ((2 * M₁ + 2) / (2 * d.A * θ)) 1)
  have hR_ge_one : 1 ≤ R := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (le_trans zero_le_one (le_max_right _ _))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  set B_N : ℝ := |ν| + d.A * |d.δ| * γ
  set σ₀ : ℝ := max (max σ₁ (|d.δ| + 1))
    (max (R / αmin) (max (|L₀| + 1) (max ((B_N + 1) / (η / 2))
      (Real.exp (2 * B_N / (2 * d.A * (1 - θ))) / αmin))))
  have hσ₀_pos : 0 < σ₀ :=
    lt_of_lt_of_le hσ₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨σ₀, hσ₀_pos, fun N hN s hsre hsim ↦ ?_⟩
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge
  have hNγ_ge : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge hγ.le
  have hsre_ge_σ₀ : σ₀ ≤ s.re := by
    have := mul_le_mul_of_nonneg_left hNγ_ge hσ₀_pos.le
    linarith
  have hsre_ge_σ₁ : σ₁ ≤ s.re := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hsre_ge_σ₀
  have hδ_le : |d.δ| + 1 ≤ s.re :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hsre_ge_σ₀
  have h2s_δ : 0 < 2 * s.re - d.δ := by linarith [le_abs_self d.δ]
  have h2s_δ_ge : s.re ≤ 2 * s.re - d.δ := by linarith [le_abs_self d.δ]
  have hG_inv := hinvG s hsre_ge_σ₁ hsim
  have hG_ne : d.G s ≠ 0 := d.G_ne_zero_of_im_ne_zero fun h0 ↦ by simp [h0] at hsim; linarith
  have hG_norm_pos : 0 < ‖d.G s‖ := norm_pos_iff.mpr hG_ne
  have hsre_pos : 0 < s.re := lt_of_lt_of_le hσ₁ hsre_ge_σ₁
  have hnorm_s : s.re ≤ ‖s‖ := (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
  have hR_le : R ≤ αmin * s.re := by
    have h1 : R / αmin ≤ s.re :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsre_ge_σ₀
    rwa [div_le_iff₀ hαmin, mul_comm] at h1
  have hαs_ge_R : ∀ i : Fin d.k, R ≤ ‖(d.α i : ℂ) * s‖ := fun i ↦ by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.α_pos i).le]
    have hαi : αmin ≤ d.α i := hiα i (Finset.mem_univ i)
    calc R ≤ αmin * s.re := hR_le
      _ ≤ d.α i * s.re := mul_le_mul_of_nonneg_right hαi hsre_pos.le
      _ ≤ d.α i * ‖s‖ := mul_le_mul_of_nonneg_left hnorm_s (d.α_pos i).le
  have hαs_ge_N : ∀ i : Fin d.k, αmin * σ₀ * (N : ℝ) ^ γ ≤ ‖(d.α i : ℂ) * s‖ := fun i ↦ by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.α_pos i).le]
    have hαi : αmin ≤ d.α i := hiα i (Finset.mem_univ i)
    calc αmin * σ₀ * (N : ℝ) ^ γ = αmin * (σ₀ * (N : ℝ) ^ γ) := by ring
      _ ≤ d.α i * (σ₀ * (N : ℝ) ^ γ) := mul_le_mul_of_nonneg_right hαi (by positivity)
      _ ≤ d.α i * ‖s‖ := mul_le_mul_of_nonneg_left (hsre.trans hnorm_s) (d.α_pos i).le
  have hlhs_pos : 0 < c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
      (∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
        (d.α i * (2 * s.re - d.δ))) := by
    refine mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos d.lamFactor_pos _))
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos ?_ _)
    exact div_pos (lt_of_lt_of_le hR_pos (hαs_ge_R i)) (by positivity)
  have htarget_pos : 0 < ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re := by positivity
  rw [← Real.exp_log htarget_pos, ← Real.exp_log hε]
  refine Real.exp_lt_exp.mpr ?_
  have hlogG_le : Real.log ‖d.G s‖ ≤ -Real.log c₀ - (d.δ - 2 * s.re) * Real.log d.lamFactor -
      ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) *
        (Real.log ‖(d.α i : ℂ) * s‖ - Real.log (2 * Real.exp 1)) := by
    have hlog_inv : Real.log (c₀ * d.lamFactor ^ (d.δ - 2 * s.re) *
        (∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
          (d.α i * (2 * s.re - d.δ)))) ≤ Real.log ‖(d.G s)⁻¹‖ :=
      Real.log_le_log hlhs_pos hG_inv
    rw [norm_inv, Real.log_inv] at hlog_inv
    have hlog_prod : Real.log (∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
        (d.α i * (2 * s.re - d.δ))) =
        ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) *
          (Real.log ‖(d.α i : ℂ) * s‖ - Real.log (2 * Real.exp 1)) := by
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnorm_αs_pos : 0 < ‖(d.α i : ℂ) * s‖ := lt_of_lt_of_le hR_pos (hαs_ge_R i)
        rw [Real.log_rpow (by positivity), Real.log_div hnorm_αs_pos.ne' (by positivity)]
      · intro i _
        have hpos_i : 0 < ‖(d.α i : ℂ) * s‖ := lt_of_lt_of_le hR_pos (hαs_ge_R i)
        exact (Real.rpow_pos_of_pos (div_pos hpos_i (by positivity)) _).ne'
    have hprod_pos : 0 < ∏ i : Fin d.k, (‖(d.α i : ℂ) * s‖ / (2 * Real.exp 1)) ^
        (d.α i * (2 * s.re - d.δ)) :=
      Finset.prod_pos fun i _ ↦
        Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le hR_pos (hαs_ge_R i)) (by positivity)) _
    rw [Real.log_mul (mul_pos hc₀ (Real.rpow_pos_of_pos d.lamFactor_pos _)).ne' hprod_pos.ne',
      Real.log_mul hc₀.ne' (Real.rpow_pos_of_pos d.lamFactor_pos _).ne',
      Real.log_rpow d.lamFactor_pos, hlog_prod] at hlog_inv
    linarith only [hlog_inv]
  have hlog_lhs : Real.log (‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re) =
      Real.log ‖d.G s‖ + (μ * s.re + ν) * Real.log N + s.re * Real.log c := by
    rw [Real.log_mul (mul_pos hG_norm_pos (Real.rpow_pos_of_pos hN_pos _)).ne'
        (Real.rpow_pos_of_pos hc _).ne',
      Real.log_mul hG_norm_pos.ne' (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_rpow hN_pos, Real.log_rpow hc]
  have hlog_αs_R : ∀ i : Fin d.k, Real.log R ≤ Real.log ‖(d.α i : ℂ) * s‖ := fun i ↦
    Real.log_le_log hR_pos (hαs_ge_R i)
  have hlog_αs_N : ∀ i : Fin d.k, Real.log (αmin * σ₀) + γ * Real.log N ≤
      Real.log ‖(d.α i : ℂ) * s‖ := fun i ↦ by
    calc Real.log (αmin * σ₀) + γ * Real.log N
        = Real.log (αmin * σ₀ * (N : ℝ) ^ γ) := by
            rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN_pos _).ne',
              Real.log_rpow hN_pos]
      _ ≤ Real.log ‖(d.α i : ℂ) * s‖ := Real.log_le_log (by positivity) (hαs_ge_N i)
  have hlogR_ge : (2 * M₁ + 2) / (2 * d.A * θ) ≤ Real.log R := by
    rw [Real.log_exp]; exact le_max_left _ _
  have hlog_ασ₀_ge : 2 * B_N / (2 * d.A * (1 - θ)) ≤ Real.log (αmin * σ₀) := by
    have h1 : Real.exp (2 * B_N / (2 * d.A * (1 - θ))) / αmin ≤ σ₀ :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _)))).trans le_rfl
    rw [div_le_iff₀ hαmin] at h1
    rw [← Real.log_exp (2 * B_N / (2 * d.A * (1 - θ)))]
    exact Real.log_le_log (Real.exp_pos _) (h1.trans_eq (mul_comm _ _))
  have hsum_αs_split :
      d.A * (2 * s.re - d.δ) *
        (θ * Real.log R + (1 - θ) * (Real.log (αmin * σ₀) + γ * Real.log N)) ≤
        ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) * Real.log ‖(d.α i : ℂ) * s‖ := by
    have hterm : ∀ i : Fin d.k,
        d.α i * (2 * s.re - d.δ) *
          (θ * Real.log R + (1 - θ) * (Real.log (αmin * σ₀) + γ * Real.log N)) ≤
          d.α i * (2 * s.re - d.δ) * Real.log ‖(d.α i : ℂ) * s‖ := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity [d.α_pos i, h2s_δ])
      calc θ * Real.log R + (1 - θ) * (Real.log (αmin * σ₀) + γ * Real.log N)
          ≤ θ * Real.log ‖(d.α i : ℂ) * s‖ + (1 - θ) * Real.log ‖(d.α i : ℂ) * s‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hlog_αs_R i) hθ_pos.le)
              (mul_le_mul_of_nonneg_left (hlog_αs_N i) h1θ_pos.le)
        _ = Real.log ‖(d.α i : ℂ) * s‖ := by ring
    calc d.A * (2 * s.re - d.δ) *
          (θ * Real.log R + (1 - θ) * (Real.log (αmin * σ₀) + γ * Real.log N))
        = ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) *
            (θ * Real.log R + (1 - θ) * (Real.log (αmin * σ₀) + γ * Real.log N)) := by
            rw [d.A_def, Finset.sum_mul, Finset.sum_mul]
      _ ≤ ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) * Real.log ‖(d.α i : ℂ) * s‖ :=
            Finset.sum_le_sum fun i _ ↦ hterm i
  have hsum_log2 : ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) =
      d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) := by
    rw [d.A_def, Finset.sum_mul, Finset.sum_mul]
  have hlog2e_nonneg : 0 ≤ Real.log (2 * Real.exp 1) := by
    apply Real.log_nonneg
    linarith [Real.add_one_le_exp 1]
  have h_R_bound : s.re * M₁ + (|L₀| + 1) ≤ d.A * (2 * s.re - d.δ) * (θ * Real.log R) := by
    have hlogR_pos : 0 < Real.log R := by
      have : 1 ≤ Real.log R := by rw [Real.log_exp]; exact le_max_right _ _
      linarith only [this]
    have h1 : |L₀| + 1 ≤ s.re :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans
        hsre_ge_σ₀
    have hAθR : M₁ + 1 ≤ d.A * θ * Real.log R := by
      have h2 := hlogR_ge
      rw [div_le_iff₀ (by positivity [d.A_pos])] at h2
      linarith only [h2]
    calc s.re * M₁ + (|L₀| + 1)
        ≤ s.re * M₁ + s.re := add_le_add_right h1 _
      _ = (M₁ + 1) * s.re := by ring
      _ ≤ (d.A * θ * Real.log R) * s.re := mul_le_mul_of_nonneg_right hAθR hsre_pos.le
      _ = d.A * s.re * (θ * Real.log R) := by ring
      _ ≤ d.A * (2 * s.re - d.δ) * (θ * Real.log R) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2s_δ_ge d.A_pos.le) (by positivity)
  have hlog_ασ₀_nonneg : 0 ≤ Real.log (αmin * σ₀) := by
    have hB_N_nonneg : 0 ≤ B_N := by positivity [d.A_pos]
    have h1 : 0 ≤ 2 * B_N / (2 * d.A * (1 - θ)) := by positivity [d.A_pos]
    exact h1.trans hlog_ασ₀_ge
  have h_tail_nonneg :
      0 ≤ d.A * (2 * s.re - d.δ) * (1 - θ) * Real.log (αmin * σ₀) := by
    positivity [d.A_pos]
  have h_logN_nonpos :
      ((μ * s.re + ν) - d.A * (2 * s.re - d.δ) * (1 - θ) * γ) * Real.log N ≤ 0 := by
    have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN_ge
    have hBN_le : B_N + 1 ≤ (η / 2) * s.re := by
      have h1 : (B_N + 1) / (η / 2) ≤ s.re :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hsre_ge_σ₀
      rw [div_le_iff₀ (by positivity)] at h1
      exact h1.trans_eq (mul_comm _ _)
    have hμ_le : (μ - 2 * d.A * γ * (1 - θ)) * s.re ≤ -(η / 2) * s.re := by
      have h1 : μ - 2 * d.A * γ * (1 - θ) ≤ -(η / 2) := by linarith only [hθ_bound]
      exact mul_le_mul_of_nonneg_right h1 hsre_pos.le
    have hδ_term : d.δ * (1 - θ) ≤ |d.δ| := by
      calc d.δ * (1 - θ) ≤ |d.δ * (1 - θ)| := le_abs_self _
        _ = |d.δ| * (1 - θ) := by rw [abs_mul, abs_of_pos h1θ_pos]
        _ ≤ |d.δ| * 1 := mul_le_mul_of_nonneg_left (by linarith only [hθ_pos]) (abs_nonneg _)
        _ = |d.δ| := mul_one _
    have hAγ_nonneg : 0 ≤ d.A * γ := by positivity [d.A_pos]
    have hδ_mul : d.A * γ * (d.δ * (1 - θ)) ≤ d.A * |d.δ| * γ := by
      calc d.A * γ * (d.δ * (1 - θ)) ≤ d.A * γ * |d.δ| :=
            mul_le_mul_of_nonneg_left hδ_term hAγ_nonneg
        _ = d.A * |d.δ| * γ := by ring
    have hcoeff_eq : (μ * s.re + ν) - d.A * (2 * s.re - d.δ) * (1 - θ) * γ =
        (μ - 2 * d.A * γ * (1 - θ)) * s.re + ν + d.A * γ * (d.δ * (1 - θ)) := by ring
    have hBN_eq : B_N = |ν| + d.A * |d.δ| * γ := rfl
    have hν : ν ≤ |ν| := le_abs_self ν
    have hcoeff : (μ * s.re + ν) - d.A * (2 * s.re - d.δ) * (1 - θ) * γ ≤ 0 := by
      linarith only [hBN_le, hμ_le, hδ_mul, hcoeff_eq, hBN_eq, hν]
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff hlogN_nonneg
  have hsum_split_sub :
      ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) *
          (Real.log ‖(d.α i : ℂ) * s‖ - Real.log (2 * Real.exp 1)) =
        (∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) * Real.log ‖(d.α i : ℂ) * s‖) -
          ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hlog_c₀_eq : -Real.log c₀ = Real.log (1 / (ε * c₀)) + Real.log ε := by
    rw [one_div, Real.log_inv, Real.log_mul hε.ne' hc₀.ne']
    ring
  have hlam_bd : -(d.δ - 2 * s.re) * Real.log d.lamFactor ≤
      s.re * (2 * |Real.log d.lamFactor|) + |d.δ| * |Real.log d.lamFactor| := by
    have h1 : 2 * s.re * Real.log d.lamFactor ≤ 2 * s.re * |Real.log d.lamFactor| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h2 : -(d.δ * Real.log d.lamFactor) ≤ |d.δ| * |Real.log d.lamFactor| :=
      (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul])
    linarith only [h1, h2, show -(d.δ - 2 * s.re) * Real.log d.lamFactor =
      2 * s.re * Real.log d.lamFactor + -(d.δ * Real.log d.lamFactor) by ring,
      show 2 * s.re * |Real.log d.lamFactor| = s.re * (2 * |Real.log d.lamFactor|) by ring]
  have hc_bd : s.re * Real.log c ≤ s.re * |Real.log c| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hsre_pos.le
  have h2e_bd : d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) ≤
      s.re * (2 * d.A * Real.log (2 * Real.exp 1)) +
        d.A * |d.δ| * Real.log (2 * Real.exp 1) := by
    have h1 : d.A * (-d.δ) * Real.log (2 * Real.exp 1) ≤
        d.A * |d.δ| * Real.log (2 * Real.exp 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (neg_le_abs d.δ) d.A_pos.le) hlog2e_nonneg
    linarith only [h1, show d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) =
      s.re * (2 * d.A * Real.log (2 * Real.exp 1)) +
        d.A * (-d.δ) * Real.log (2 * Real.exp 1) by ring]
  have hM₁_bd : s.re * (2 * |Real.log d.lamFactor| + |Real.log c| +
      2 * d.A * Real.log (2 * Real.exp 1)) ≤ s.re * M₁ := by
    have hextra : 0 ≤ 2 * d.A * |d.δ| * Real.log (2 * Real.exp 1) + 1 := by
      positivity [d.A_pos]
    have h1 : 2 * |Real.log d.lamFactor| + |Real.log c| +
        2 * d.A * Real.log (2 * Real.exp 1) ≤ M₁ := by
      dsimp [M₁]; linarith only [hextra]
    exact mul_le_mul_of_nonneg_left h1 hsre_pos.le
  have hL₀_bd : L₀ < |L₀| + 1 := lt_of_le_of_lt (le_abs_self L₀) (lt_add_one |L₀|)
  have hsplit_main :
      d.A * (2 * s.re - d.δ) *
        (θ * Real.log R + (1 - θ) * (Real.log (αmin * σ₀) + γ * Real.log N)) =
        d.A * (2 * s.re - d.δ) * (θ * Real.log R) +
          d.A * (2 * s.re - d.δ) * (1 - θ) * Real.log (αmin * σ₀) +
          d.A * (2 * s.re - d.δ) * (1 - θ) * γ * Real.log N := by ring
  have hlogN_eq :
      (μ * s.re + ν) * Real.log N - d.A * (2 * s.re - d.δ) * (1 - θ) * γ * Real.log N =
        ((μ * s.re + ν) - d.A * (2 * s.re - d.δ) * (1 - θ) * γ) * Real.log N := by ring
  have hcomb_M₁L₀ :
      (Real.log (1 / (ε * c₀)) + Real.log ε) +
        (s.re * (2 * |Real.log d.lamFactor|) + |d.δ| * |Real.log d.lamFactor|) +
        s.re * |Real.log c| +
        (s.re * (2 * d.A * Real.log (2 * Real.exp 1)) +
          d.A * |d.δ| * Real.log (2 * Real.exp 1)) =
        Real.log ε + L₀ +
          s.re * (2 * |Real.log d.lamFactor| + |Real.log c| +
            2 * d.A * Real.log (2 * Real.exp 1)) := by ring
  have hsum_ge :
      d.A * (2 * s.re - d.δ) * (θ * Real.log R) +
        d.A * (2 * s.re - d.δ) * (1 - θ) * Real.log (αmin * σ₀) +
        d.A * (2 * s.re - d.δ) * (1 - θ) * γ * Real.log N ≤
        ∑ i : Fin d.k, d.α i * (2 * s.re - d.δ) * Real.log ‖(d.α i : ℂ) * s‖ :=
    hsplit_main.symm.trans_le hsum_αs_split
  have hG_upper : Real.log ‖d.G s‖ ≤
      -Real.log c₀ - (d.δ - 2 * s.re) * Real.log d.lamFactor +
        d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) -
        d.A * (2 * s.re - d.δ) * (θ * Real.log R) -
        d.A * (2 * s.re - d.δ) * (1 - θ) * Real.log (αmin * σ₀) -
        d.A * (2 * s.re - d.δ) * (1 - θ) * γ * Real.log N := by
    rw [hsum_split_sub, hsum_log2] at hlogG_le
    have hsub := sub_le_sub_right hsum_ge (d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1))
    have h1 := hlogG_le.trans (sub_le_sub_left hsub _)
    linarith only [h1]
  have h_body :
      -Real.log c₀ - (d.δ - 2 * s.re) * Real.log d.lamFactor +
        d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) + s.re * Real.log c ≤
        Real.log ε + L₀ + s.re * M₁ := by
    calc -Real.log c₀ - (d.δ - 2 * s.re) * Real.log d.lamFactor +
          d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) + s.re * Real.log c
        = -Real.log c₀ + (-(d.δ - 2 * s.re) * Real.log d.lamFactor) +
            s.re * Real.log c + d.A * (2 * s.re - d.δ) * Real.log (2 * Real.exp 1) := by ring
      _ ≤ (Real.log (1 / (ε * c₀)) + Real.log ε) +
            (s.re * (2 * |Real.log d.lamFactor|) + |d.δ| * |Real.log d.lamFactor|) +
            s.re * |Real.log c| +
            (s.re * (2 * d.A * Real.log (2 * Real.exp 1)) +
              d.A * |d.δ| * Real.log (2 * Real.exp 1)) := by
            rw [hlog_c₀_eq]
            exact add_le_add (add_le_add (add_le_add (le_refl _) hlam_bd) hc_bd) h2e_bd
      _ = Real.log ε + L₀ +
            s.re * (2 * |Real.log d.lamFactor| + |Real.log c| +
              2 * d.A * Real.log (2 * Real.exp 1)) := hcomb_M₁L₀
      _ ≤ Real.log ε + L₀ + s.re * M₁ := add_le_add_right hM₁_bd _
  rw [hlog_lhs]
  linarith only [hG_upper, h_body, h_R_bound, h_tail_nonneg, h_logN_nonpos, hlogN_eq, hL₀_bd]

/-- Super-exponential horizontal decay of $|G(s)| N^{\mu\sigma+\nu} c^\sigma$ for large
$\mathrm{Im}(s)$ and $\sigma \ge \sigma_a N^\gamma$ (Lemma `\label{Inequality}`). -/
theorem exists_norm_G_mul_rpow_lt (d : GeneralDirichletSeries)
    {ε : ℝ} (hε : 0 < ε) (μ ν : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    ∃ t₀ σ_a γ : ℝ, 0 < t₀ ∧ 0 < σ_a ∧ 0 < γ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, σ_a * (N : ℝ) ^ γ ≤ s.re → t₀ ≤ s.im →
        ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re < ε := by
  obtain ⟨t₀, ht₀, hdecay⟩ := d.exists_t0_for_G_decay
  set γ : ℝ := max 1 ((|μ| + 1) / (2 * d.A))
  have hγ : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμ : μ < 2 * d.A * γ := by
    have h1 : (|μ| + 1) / (2 * d.A) ≤ γ := le_max_right _ _
    rw [div_le_iff₀ (by positivity [d.A_pos])] at h1
    have h2 : μ ≤ |μ| := le_abs_self μ
    linarith only [h1, h2]
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  obtain ⟨σ_a, hσ_a, hbound⟩ := hdecay ε μ ν c γ hε hc_pos hγ hμ
  exact ⟨t₀, σ_a, γ, ht₀, hσ_a, hγ, fun N hN s hsre hsim ↦
    hbound N hN s hsre (hsim.trans (le_abs_self s.im))⟩

private lemma log_gamma_ratio_term_le {α β δ w_re w_im : ℝ}
    (hα : 0 < α) (hb_ge_one : 1 ≤ α * w_im)
    (ht_i : 2 * (|δ| + |β| / α + 1) ≤ w_im) (hwre : 2 * |w_re| ≤ w_im) :
    Real.log ‖Complex.Gamma (((α * (δ - w_re) + β : ℝ) : ℂ) + ((α * w_im : ℝ) : ℂ) * I)‖ -
      Real.log ‖Complex.Gamma (((α * w_re + β : ℝ) : ℂ) + ((α * w_im : ℝ) : ℂ) * I)‖ ≤
      ((2 + |δ|) * α * |Real.log α| + 4 / (1 - Real.cos (Real.pi / 4)) ^ 3 +
        3 * (α + α * |δ| + |β|) + 1) * (|w_re| + 1) +
        α * (2 * |w_re| + |δ|) * Real.log w_im := by
  set a₁ : ℝ := α * (δ - w_re) + β
  set a₂ : ℝ := α * w_re + β
  set b : ℝ := α * w_im
  set K_cos : ℝ := 4 / (1 - Real.cos (Real.pi / 4)) ^ 3
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge_one
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hwim_pos : 0 < w_im := by
    have h0 := div_nonneg (abs_nonneg β) hα.le
    linarith only [ht_i, abs_nonneg δ, h0]
  have hαδβ : α * |δ| + |β| ≤ α * (w_im / 2) := by
    have h1 : |δ| + |β| / α ≤ w_im / 2 := by linarith only [ht_i]
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    rwa [mul_add, mul_div_cancel₀ _ hα.ne'] at h2
  have hαre : α * |w_re| ≤ α * (w_im / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hwre]) hα.le
  have ha₁_lin : |a₁| ≤ α * |w_re| + α * |δ| + |β| := by
    calc |a₁| = |α * (δ - w_re) + β| := rfl
      _ ≤ |α * (δ - w_re)| + |β| := abs_add_le _ _
      _ = α * |δ - w_re| + |β| := by rw [abs_mul, abs_of_pos hα]
      _ ≤ α * (|δ| + |w_re|) + |β| :=
            add_le_add_left (mul_le_mul_of_nonneg_left (abs_sub δ w_re) hα.le) _
      _ = α * |w_re| + α * |δ| + |β| := by ring
  have ha₂_lin : |a₂| ≤ α * |w_re| + α * |δ| + |β| := by
    have hnonneg : 0 ≤ α * |δ| := mul_nonneg hα.le (abs_nonneg δ)
    calc |a₂| = |α * w_re + β| := rfl
      _ ≤ |α * w_re| + |β| := abs_add_le _ _
      _ = α * |w_re| + |β| := by rw [abs_mul, abs_of_pos hα]
      _ ≤ α * |w_re| + α * |δ| + |β| := by linarith only [hnonneg]
  have hb_eq : α * (w_im / 2) + α * (w_im / 2) = b := by dsimp [b]; ring
  have ha₁_le : |a₁| ≤ b := by linarith only [ha₁_lin, hαre, hαδβ, hb_eq]
  have ha₂_le : |a₂| ≤ b := by linarith only [ha₂_lin, hαre, hαδβ, hb_eq]
  have hlin_bd : α * |w_re| + α * |δ| + |β| ≤ (α + α * |δ| + |β|) * (|w_re| + 1) := by
    have h1 : 0 ≤ (α * |δ| + |β|) * |w_re| :=
      mul_nonneg (add_nonneg (mul_nonneg hα.le (abs_nonneg δ)) (abs_nonneg β)) (abs_nonneg w_re)
    linarith only [h1, hα]
  have ha₁_bd : |a₁| ≤ (α + α * |δ| + |β|) * (|w_re| + 1) := ha₁_lin.trans hlin_bd
  have ha₂_bd : |a₂| ≤ (α + α * |δ| + |β|) * (|w_re| + 1) := ha₂_lin.trans hlin_bd
  have hst1 := Complex.abs_log_norm_Gamma_add_mul_I_sub_le (a := a₁) hb_ne
    (by rwa [abs_of_pos hb_pos])
  have hst2 := Complex.abs_log_norm_Gamma_add_mul_I_sub_le (a := a₂) hb_ne
    (by rwa [abs_of_pos hb_pos])
  rw [abs_of_pos hb_pos] at hst1 hst2
  have herr_bd : ∀ a : ℝ, |a| ≤ b → |a| ≤ (α + α * |δ| + |β|) * (|w_re| + 1) →
      2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * b) +
        |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) + |a| ^ 3 / b ^ 2 ≤
        (K_cos / 2 + 3 / 2 * (α + α * |δ| + |β|) + 1 / 2) * (|w_re| + 1) := by
    intro a ha_b ha_lin
    have hsq_le : a ^ 2 / b ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hb_pos), ← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg a) ha_b 2
    have hcos_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
      linarith only [this]
    have hterm1 : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * b) ≤ (K_cos / 2) * (|w_re| + 1) := by
      have h1 : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * b) ≤
          2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * 1) := by
        gcongr
      have h2 : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * 1) = K_cos / 2 := by
        simp only [K_cos]; ring
      have hK_nonneg : 0 ≤ K_cos := by positivity
      have h3 : K_cos / 2 ≤ (K_cos / 2) * (|w_re| + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg w_re])
      linarith only [h1, h2, h3]
    have hterm2 : |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) ≤ |a| / 2 + 1 / 4 := by
      have h1 : |a - 1 / 2| / 2 * (a ^ 2 / b ^ 2) ≤ |a - 1 / 2| / 2 * 1 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2 : |a - 1 / 2| ≤ |a| + 1 / 2 := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using abs_sub a (1 / 2 : ℝ)
      linarith only [h1, h2]
    have hterm3 : |a| ^ 3 / b ^ 2 ≤ |a| := by
      have h_eq : |a| ^ 3 / b ^ 2 = |a| * (a ^ 2 / b ^ 2) := by rw [← sq_abs a]; ring
      rw [h_eq]
      calc |a| * (a ^ 2 / b ^ 2) ≤ |a| * 1 := mul_le_mul_of_nonneg_left hsq_le (abs_nonneg a)
        _ = |a| := mul_one _
    have h_one_quarter : (1 / 4 : ℝ) ≤ (1 / 2) * (|w_re| + 1) := by
      linarith only [abs_nonneg w_re]
    linarith only [hterm1, hterm2, hterm3, ha_lin, h_one_quarter]
  have he1 := herr_bd a₁ ha₁_le ha₁_bd
  have he2 := herr_bd a₂ ha₂_le ha₂_bd
  have hst1_ub := (abs_le.mp hst1).2
  have hst2_lb := (abs_le.mp hst2).1
  have hmain_diff :
      ((a₁ - 1 / 2) * Real.log b - Real.pi * b / 2 + Real.log (2 * Real.pi) / 2) -
        ((a₂ - 1 / 2) * Real.log b - Real.pi * b / 2 + Real.log (2 * Real.pi) / 2) =
        α * (δ - 2 * w_re) * Real.log b := by
    change ((α * (δ - w_re) + β - 1 / 2) * Real.log b - Real.pi * b / 2 +
        Real.log (2 * Real.pi) / 2) -
        ((α * w_re + β - 1 / 2) * Real.log b - Real.pi * b / 2 +
        Real.log (2 * Real.pi) / 2) = _
    ring
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb_ge_one
  have hmain_bd : α * (δ - 2 * w_re) * Real.log b ≤
      (2 + |δ|) * α * |Real.log α| * (|w_re| + 1) + α * (2 * |w_re| + |δ|) * Real.log w_im := by
    have hδw : δ - 2 * w_re ≤ 2 * |w_re| + |δ| := by
      linarith only [le_abs_self δ, neg_le_abs w_re]
    have hlogb_eq : Real.log b = Real.log α + Real.log w_im :=
      Real.log_mul hα.ne' hwim_pos.ne'
    have hre_bd : 2 * |w_re| + |δ| ≤ (2 + |δ|) * (|w_re| + 1) := by
      have h0 : 0 ≤ |δ| * |w_re| := mul_nonneg (abs_nonneg δ) (abs_nonneg w_re)
      linarith only [h0]
    have hlogα_bd : α * (2 * |w_re| + |δ|) * Real.log α ≤
        (2 + |δ|) * α * |Real.log α| * (|w_re| + 1) := by
      have h2 : α * (2 * |w_re| + |δ|) * Real.log α ≤
          α * (2 * |w_re| + |δ|) * |Real.log α| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h3 : α * (2 * |w_re| + |δ|) * |Real.log α| ≤
          α * ((2 + |δ|) * (|w_re| + 1)) * |Real.log α| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_bd hα.le) (abs_nonneg _)
      have h4 : α * ((2 + |δ|) * (|w_re| + 1)) * |Real.log α| =
          (2 + |δ|) * α * |Real.log α| * (|w_re| + 1) := by ring
      exact h2.trans (h3.trans_eq h4)
    calc α * (δ - 2 * w_re) * Real.log b
        ≤ α * (2 * |w_re| + |δ|) * Real.log b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδw hα.le) hlogb_nonneg
      _ = α * (2 * |w_re| + |δ|) * Real.log α +
            α * (2 * |w_re| + |δ|) * Real.log w_im := by rw [hlogb_eq, mul_add]
      _ ≤ (2 + |δ|) * α * |Real.log α| * (|w_re| + 1) +
            α * (2 * |w_re| + |δ|) * Real.log w_im := add_le_add_left hlogα_bd _
  have hcollect_eq :
      (2 + |δ|) * α * |Real.log α| * (|w_re| + 1) +
        (K_cos / 2 + 3 / 2 * (α + α * |δ| + |β|) + 1 / 2) * (|w_re| + 1) +
        (K_cos / 2 + 3 / 2 * (α + α * |δ| + |β|) + 1 / 2) * (|w_re| + 1) =
        ((2 + |δ|) * α * |Real.log α| + K_cos + 3 * (α + α * |δ| + |β|) + 1) *
          (|w_re| + 1) := by
    ring
  linarith only [hst1_ub, hst2_lb, he1, he2, hmain_diff, hmain_bd, hcollect_eq]

/-- Sectorial logarithmic upper bound on $\log |G(w)|$ for $2|w.\mathrm{re}| \le |w.\mathrm{im}|$
and large $|w.\mathrm{im}|$ (`\eqref{ubdgn}`). -/
theorem exists_log_norm_G_le_of_im_ge (d : GeneralDirichletSeries) :
    ∃ t₀ C₀ : ℝ, 1 ≤ t₀ ∧ 0 < C₀ ∧
      ∀ w : ℂ, t₀ ≤ |w.im| → 2 * |w.re| ≤ |w.im| →
        Real.log ‖d.G w‖ ≤ C₀ * (|w.re| + 1) + d.A * (2 * |w.re| + |d.δ|) * Real.log |w.im| := by
  have : Nonempty (Fin d.k) := ⟨⟨0, d.k_pos⟩⟩
  let tBound : Fin d.k → ℝ := fun i ↦
    max (1 / d.α i) (2 * (|d.δ| + |d.β i| / d.α i + 1))
  obtain ⟨it, _, hit⟩ := Finset.exists_max_image Finset.univ tBound Finset.univ_nonempty
  set t₀ : ℝ := max 1 (tBound it)
  have ht₀_ge_one : 1 ≤ t₀ := le_max_left _ _
  set K_cos : ℝ := 4 / (1 - Real.cos (Real.pi / 4)) ^ 3
  have hcos_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    linarith only [this]
  have hK_cos_pos : 0 < K_cos := by positivity
  set C₀ : ℝ := (2 + |d.δ|) * |Real.log d.lamFactor| +
    ∑ i : Fin d.k, ((2 + |d.δ|) * d.α i * |Real.log (d.α i)| + K_cos +
      3 * (d.α i + d.α i * |d.δ| + |d.β i|) + 1)
  have hC₀_pos : 0 < C₀ := by
    have hterm_pos : ∀ i ∈ (Finset.univ : Finset (Fin d.k)),
        0 < (2 + |d.δ|) * d.α i * |Real.log (d.α i)| + K_cos +
          3 * (d.α i + d.α i * |d.δ| + |d.β i|) + 1 := fun i _ ↦ by
      have hαi := (d.α_pos i).le
      positivity
    have hsum_pos : 0 < ∑ i : Fin d.k, ((2 + |d.δ|) * d.α i * |Real.log (d.α i)| + K_cos +
        3 * (d.α i + d.α i * |d.δ| + |d.β i|) + 1) :=
      Finset.sum_pos hterm_pos Finset.univ_nonempty
    have hlam_nonneg : 0 ≤ (2 + |d.δ|) * |Real.log d.lamFactor| := by positivity
    exact add_pos_of_nonneg_of_pos hlam_nonneg hsum_pos
  have hpos_imp : ∀ w : ℂ, t₀ ≤ w.im → 2 * |w.re| ≤ w.im →
      Real.log ‖d.G w‖ ≤
        C₀ * (|w.re| + 1) + d.A * (2 * |w.re| + |d.δ|) * Real.log w.im := by
    intro w hwim hwre
    let a₁ : Fin d.k → ℝ := fun i ↦ d.α i * (d.δ - w.re) + d.β i
    let a₂ : Fin d.k → ℝ := fun i ↦ d.α i * w.re + d.β i
    let b : Fin d.k → ℝ := fun i ↦ d.α i * w.im
    have hb_ge_one : ∀ i : Fin d.k, 1 ≤ b i := fun i ↦ by
      have h1 : 1 / d.α i ≤ w.im := (le_max_left _ _).trans
        ((hit i (Finset.mem_univ i)).trans ((le_max_right _ _).trans hwim))
      rw [div_le_iff₀ (d.α_pos i)] at h1
      simpa [b, mul_comm] using h1
    have hb_pos : ∀ i : Fin d.k, 0 < b i := fun i ↦ lt_of_lt_of_le zero_lt_one (hb_ge_one i)
    have hb_ne : ∀ i : Fin d.k, b i ≠ 0 := fun i ↦ (hb_pos i).ne'
    have hGamma1_ne : ∀ i : Fin d.k, Complex.Gamma ((a₁ i : ℂ) + (b i : ℂ) * I) ≠ 0 :=
      fun i ↦ Complex.Gamma_add_mul_I_ne_zero (hb_ne i)
    have hGamma2_ne : ∀ i : Fin d.k, Complex.Gamma ((a₂ i : ℂ) + (b i : ℂ) * I) ≠ 0 :=
      fun i ↦ Complex.Gamma_add_mul_I_ne_zero (hb_ne i)
    have harg1_eq : ∀ i : Fin d.k,
        (d.α i : ℂ) * ((d.δ : ℂ) - w) + (d.β i : ℂ) = (a₁ i : ℂ) - (b i : ℂ) * I := fun i ↦ by
      apply Complex.ext <;> simp [a₁, b]
    have harg2_eq : ∀ i : Fin d.k,
        (d.α i : ℂ) * w + (d.β i : ℂ) = (a₂ i : ℂ) + (b i : ℂ) * I := fun i ↦ by
      apply Complex.ext <;> simp [a₂, b]
    have hG_norm : ‖d.G w‖ = d.lamFactor ^ (2 * w.re - d.δ) *
        ((∏ i : Fin d.k, ‖Complex.Gamma ((a₁ i : ℂ) + (b i : ℂ) * I)‖) /
          ∏ i : Fin d.k, ‖Complex.Gamma ((a₂ i : ℂ) + (b i : ℂ) * I)‖) := by
      rw [d.G_def, norm_mul, norm_div, d.Ω_def, d.Ω_def, norm_prod, norm_prod,
        Complex.norm_cpow_eq_rpow_re_of_pos d.lamFactor_pos]
      congr 1
      · congr 1; simp
      · congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [harg1_eq i, Complex.norm_Gamma_sub_mul_I]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [harg2_eq i]
    have hprod1_pos : 0 < ∏ i : Fin d.k, ‖Complex.Gamma ((a₁ i : ℂ) + (b i : ℂ) * I)‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hGamma1_ne i)
    have hprod2_pos : 0 < ∏ i : Fin d.k, ‖Complex.Gamma ((a₂ i : ℂ) + (b i : ℂ) * I)‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hGamma2_ne i)
    have hlog_G : Real.log ‖d.G w‖ = (2 * w.re - d.δ) * Real.log d.lamFactor +
        ∑ i : Fin d.k, (Real.log ‖Complex.Gamma ((a₁ i : ℂ) + (b i : ℂ) * I)‖ -
          Real.log ‖Complex.Gamma ((a₂ i : ℂ) + (b i : ℂ) * I)‖) := by
      rw [hG_norm, Real.log_mul (Real.rpow_pos_of_pos d.lamFactor_pos _).ne'
          (div_pos hprod1_pos hprod2_pos).ne',
        Real.log_rpow d.lamFactor_pos, Real.log_div hprod1_pos.ne' hprod2_pos.ne',
        Real.log_prod fun i _ ↦ norm_ne_zero_iff.mpr (hGamma1_ne i),
        Real.log_prod fun i _ ↦ norm_ne_zero_iff.mpr (hGamma2_ne i),
        ← Finset.sum_sub_distrib]
    have hterm_bd : ∀ i : Fin d.k,
        Real.log ‖Complex.Gamma ((a₁ i : ℂ) + (b i : ℂ) * I)‖ -
          Real.log ‖Complex.Gamma ((a₂ i : ℂ) + (b i : ℂ) * I)‖ ≤
          ((2 + |d.δ|) * d.α i * |Real.log (d.α i)| + K_cos +
            3 * (d.α i + d.α i * |d.δ| + |d.β i|) + 1) * (|w.re| + 1) +
            d.α i * (2 * |w.re| + |d.δ|) * Real.log w.im := fun i ↦ by
      have ht_i : 2 * (|d.δ| + |d.β i| / d.α i + 1) ≤ w.im :=
        (le_max_right _ _).trans
          ((hit i (Finset.mem_univ i)).trans ((le_max_right _ _).trans hwim))
      exact log_gamma_ratio_term_le (d.α_pos i) (hb_ge_one i) ht_i hwre
    have hlam_bd : (2 * w.re - d.δ) * Real.log d.lamFactor ≤
        (2 + |d.δ|) * |Real.log d.lamFactor| * (|w.re| + 1) := by
      have h1 : (2 * w.re - d.δ) * Real.log d.lamFactor ≤
          |2 * w.re - d.δ| * |Real.log d.lamFactor| := by
        calc (2 * w.re - d.δ) * Real.log d.lamFactor
            ≤ |(2 * w.re - d.δ) * Real.log d.lamFactor| := le_abs_self _
          _ = |2 * w.re - d.δ| * |Real.log d.lamFactor| := abs_mul _ _
      have h2 : |2 * w.re - d.δ| ≤ (2 + |d.δ|) * (|w.re| + 1) := by
        have h0 : 0 ≤ |d.δ| * |w.re| := mul_nonneg (abs_nonneg d.δ) (abs_nonneg w.re)
        calc |2 * w.re - d.δ| ≤ |2 * w.re| + |d.δ| := abs_sub _ _
          _ = 2 * |w.re| + |d.δ| := by rw [abs_mul, abs_of_pos two_pos]
          _ ≤ (2 + |d.δ|) * (|w.re| + 1) := by linarith only [h0]
      have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (Real.log d.lamFactor))
      have h4 : (2 + |d.δ|) * (|w.re| + 1) * |Real.log d.lamFactor| =
          (2 + |d.δ|) * |Real.log d.lamFactor| * (|w.re| + 1) := by ring
      exact h1.trans (h3.trans_eq h4)
    have hsum_bd := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_bd i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← d.A_def] at hsum_bd
    have hC₀_eq : C₀ * (|w.re| + 1) =
        (2 + |d.δ|) * |Real.log d.lamFactor| * (|w.re| + 1) +
          (∑ i : Fin d.k, ((2 + |d.δ|) * d.α i * |Real.log (d.α i)| + K_cos +
            3 * (d.α i + d.α i * |d.δ| + |d.β i|) + 1)) * (|w.re| + 1) := by ring
    rw [hlog_G]
    linarith only [hlam_bd, hsum_bd, hC₀_eq]
  refine ⟨t₀, C₀, ht₀_ge_one, hC₀_pos, fun w hwim hwre ↦ ?_⟩
  rcases le_or_gt 0 w.im with him | him
  · have hwim' : t₀ ≤ w.im := by rwa [abs_of_nonneg him] at hwim
    have hwre' : 2 * |w.re| ≤ w.im := by rwa [abs_of_nonneg him] at hwre
    simpa [abs_of_nonneg him] using hpos_imp w hwim' hwre'
  · have hre_eq : (starRingEnd ℂ w).re = w.re := by simp
    have him_eq : (starRingEnd ℂ w).im = |w.im| := by simp [abs_of_neg him]
    have hnorm_eq : ‖d.G (starRingEnd ℂ w)‖ = ‖d.G w‖ := by
      rw [d.G_conj, Complex.norm_conj]
    have h1 := hpos_imp (starRingEnd ℂ w) (by rwa [him_eq]) (by rwa [hre_eq, him_eq])
    simpa [hre_eq, him_eq, hnorm_eq] using h1

/-- Sectorial upper bound on $|G(w)|$ for $2|w.\mathrm{re}| \le |w.\mathrm{im}|$ and large
$|w.\mathrm{im}|$ (`\eqref{ubdgn}`). -/
theorem exists_norm_G_le_of_im_ge (d : GeneralDirichletSeries) :
    ∃ t₀ C₀ : ℝ, 1 ≤ t₀ ∧ 0 < C₀ ∧
      ∀ w : ℂ, t₀ ≤ |w.im| → 2 * |w.re| ≤ |w.im| →
        ‖d.G w‖ ≤ Real.exp (C₀ * (|w.re| + 1)) * |w.im| ^ (d.A * (2 * |w.re| + |d.δ|)) := by
  obtain ⟨t₀, C₀, ht₀, hC₀, hlog⟩ := d.exists_log_norm_G_le_of_im_ge
  refine ⟨t₀, C₀, ht₀, hC₀, fun w hwim hwre ↦ ?_⟩
  have hwim_pos : 0 < |w.im| := lt_of_lt_of_le zero_lt_one (ht₀.trans hwim)
  have hw_im_ne : w.im ≠ 0 := abs_pos.mp hwim_pos
  have hG_pos : 0 < ‖d.G w‖ := norm_pos_iff.mpr (d.G_ne_zero_of_im_ne_zero hw_im_ne)
  have hrhs_pos : 0 < Real.exp (C₀ * (|w.re| + 1)) *
      |w.im| ^ (d.A * (2 * |w.re| + |d.δ|)) := by positivity
  rw [← Real.exp_log hG_pos, ← Real.exp_log hrhs_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hwim_pos _).ne',
    Real.log_exp, Real.log_rpow hwim_pos]
  exact hlog w hwim hwre

end GeneralDirichletSeries

end Papers.arxiv_2411_08364
