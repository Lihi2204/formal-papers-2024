module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.PeriodFunction
public import Papers.arxiv_2405_04301.AndrewsMonotonicity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Monotonicity and Sharp Bounds for the Period Functions

Parameter monotonicity of the rescaled period integrals $\Theta_p\{\alpha, r\}$ and
$\Theta_{p,q}\{\alpha, r\}$ in $p$, $q$, and $\alpha$, zero-$\alpha$ identification with the
Euclidean limiting period integrals $\hat{\Theta}_p(r)$ and $\hat{\Theta}_{p,q}(r)$, and sharp
two-sided period bounds on $D_2$, $D_1$, and $\bar{D}_1$ for `arXiv:2405.04301v1` under standard
Lean axioms.

## Main declarations

* `radicandFPQ_zero_eq_hatRadicandPQ`, `periodThetaPQBrace_zero_eq_hatThetaPQ`,
  `radicandFP_zero_eq_hatRadicandP`, `periodThetaPBrace_zero_eq_hatThetaP`: zero-$\alpha$ bridges
  $\Theta_{p,q}\{0, r\} = \hat{\Theta}_{p,q}(r)$ and $\Theta_p\{0, r\} = \hat{\Theta}_p(r)$.
* `hRatio`, `hRatio_mem_Ioo`, `lemma_4_1`, `strictAntiOn_radicandFPQ_p`, `theorem_6_5`,
  `theorem_4_2`, `corollary_4_3`: strict decreasing monotonicity of $H(p)$ for $p < 0$, strict
  increasing monotonicity of $\Theta_{p,q}\{\alpha, r\}$ and $\Theta_p\{\alpha, r\}$ in
  $p \le -1$, and the upper bound $\Theta_p\{\alpha, r\} < \pi / 2$ for $p < -1$.
* `powerMeanK`, `monotoneOn_powerMeanK`, `strictMonoOn_powerMeanK`, `lemma_6_6`, `theorem_6_7`:
  power-mean monotonicity in $q > 0$ and strict decreasing monotonicity of
  $\Theta_{p,q}\{\alpha, r\}$ in $q \ge 1$.
* `eq_4_4`, `eq_4_5`, `eq_6_18`, `strictAntiOn_radicandFPQ_alpha_Icc`, `lemma_6_8`,
  `strictMonoOn_periodThetaPQBrace_alpha_Ico`, `theorem_6_9`, `theorem_4_4`: radicand and period
  monotonicity in $\alpha$.
* `corollary_6_12`, `periodThetaPQ_mem_Ioo`, `corollary_4_7`, `periodThetaP_mem_Ioo`: sharp
  two-sided period bounds $\pi / \sqrt{2q - 2p} < \hat{\Theta}_{p,q}(r) <
  \Theta_{p,q}\{\alpha, r\} < \pi / 2$ and their $(\gamma, E)$ counterparts on $\bar{D}_1$ and
  $D_1$.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`) — Section 4 lines 623–706:
  `\label{Lem4.1}` (`lemma_4_1`), `\label{Thm4.2}` (`theorem_4_2`), `\label{Cor4.3}`
  (`corollary_4_3`), Eqs. (4.4)–(4.5) (`eq_4_4`, `eq_4_5`), `\label{Thm4.4}` (`theorem_4_4`,
  `strictMonoOn_periodThetaPBrace_alpha`), $\hat{\Theta}_p(r) = \Theta_p\{0, r\}$
  (`periodThetaPBrace_zero_eq_hatThetaP`), `\label{Cor4.7}` (`corollary_4_7`).
* `main.tex` (`arXiv:2405.04301v1`) — Section 6.3 lines 1012–1128:
  `\label{Thm6.5}` (`theorem_6_5`), `\label{Lem6.6}` (`lemma_6_6`, `strictMonoOn_powerMeanK`),
  `\label{Thm6.7}` (`theorem_6_7`), Eq. (6.18) (`eq_6_18`), `\label{Lem6.8}` (`lemma_6_8`,
  `strictAntiOn_radicandFPQ_alpha_Icc`), `\label{Thm6.9}` (`theorem_6_9`,
  `strictMonoOn_periodThetaPQBrace_alpha_Ico`), $\hat{\Theta}_{p,q}(r) = \Theta_{p,q}\{0, r\}$
  (`periodThetaPQBrace_zero_eq_hatThetaPQ`), `\label{Cor6.12}` and Eq. (6.21) (`corollary_6_12`,
  `periodThetaPQ_mem_Ioo`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2405_04301

/-! ### Part 1: Integral Comparison Helper and Zero-`α` Bridges -/

private lemma integral_inv_sqrt_lt_of_gt_on_Ioo {r : ℝ} {f g : ℝ → ℝ} (hr : 1 < r)
    (hf : IntervalIntegrable (fun s ↦ (Real.sqrt (f s))⁻¹) volume 1 r)
    (hg : IntervalIntegrable (fun s ↦ (Real.sqrt (g s))⁻¹) volume 1 r)
    (hg_pos : ∀ s ∈ Ioo 1 r, 0 < g s) (hfg : ∀ s ∈ Ioo 1 r, g s < f s) :
    ∫ s in (1 : ℝ)..r, (Real.sqrt (f s))⁻¹ < ∫ s in (1 : ℝ)..r, (Real.sqrt (g s))⁻¹ := by
  have hner : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp [measure_singleton r]
  have hoo_lt : ∀ s ∈ Ioo 1 r, (Real.sqrt (f s))⁻¹ < (Real.sqrt (g s))⁻¹ := fun s hs ↦
    inv_strictAnti₀ (Real.sqrt_pos.mpr (hg_pos s hs))
      (Real.sqrt_lt_sqrt (hg_pos s hs).le (hfg s hs))
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    hr.le hf hg ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hner] with s hsr hs
    exact (hoo_lt s ⟨hs.1, lt_of_le_of_ne hs.2 hsr⟩).le
  · rw [Measure.restrict_apply' measurableSet_Ioc]
    have hpos : 0 < volume (Ioo 1 r) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)
    have hsub : Ioo 1 r ⊆
        {s | (Real.sqrt (f s))⁻¹ < (Real.sqrt (g s))⁻¹} ∩ Ioc 1 r :=
      fun s hs ↦ ⟨hoo_lt s hs, Ioo_subset_Ioc_self hs⟩
    exact (hpos.trans_le (measure_mono hsub)).ne'

/-- At $\alpha = 0$ and $0 \le r$, `radicandFPQ p q s 0 r` coincides with
`hatRadicandPQ p q r s`. -/
theorem radicandFPQ_zero_eq_hatRadicandPQ {p q s r : ℝ} (hr : 0 ≤ r) :
    radicandFPQ p q s 0 r = hatRadicandPQ p q r s := by
  have hr2q : (r ^ 2) ^ q = r ^ (2 * q) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; push_cast; rfl
  rw [radicandFPQ_def, hatRadicandPQ_def, zero_pow two_ne_zero, add_zero, zero_mul, add_zero,
    Real.one_rpow, mul_one, zero_mul, sub_zero, hr2q]

/-- At $\alpha = 0$ and $0 \le r$, $\Theta_{p,q}\{0, r\}$ coincides with
$\hat{\Theta}_{p,q}(r)$. -/
theorem periodThetaPQBrace_zero_eq_hatThetaPQ {p q r : ℝ} (hr : 0 ≤ r) :
    periodThetaPQBrace p q 0 r = hatThetaPQ p q r := by
  rw [periodThetaPQBrace_def, hatThetaPQ_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [radicandFPQ_zero_eq_hatRadicandPQ hr]

/-- At $\alpha = 0$, `radicandFP p s 0 r` coincides with `hatRadicandP p r s` when $p < 0$ and
$1 < r$. -/
theorem radicandFP_zero_eq_hatRadicandP {p s r : ℝ} (hp : p < 0) (hr : 1 < r) :
    radicandFP p s 0 r = hatRadicandP p r s := by
  rw [radicandFP_eq_split hp hr, hatRadicandP_def, zero_pow two_ne_zero, zero_mul, sub_zero]

/-- At $\alpha = 0$, $\Theta_p\{0, r\}$ coincides with $\hat{\Theta}_p(r)$ when $p < 0$ and
$1 < r$. -/
theorem periodThetaPBrace_zero_eq_hatThetaP {p r : ℝ} (hp : p < 0) (hr : 1 < r) :
    periodThetaPBrace p 0 r = hatThetaP p r := by
  rw [periodThetaPBrace_def, hatThetaP_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [radicandFP_zero_eq_hatRadicandP hp hr]

/-! ### Part 2: Monotonicity in `p` -/

/-- Auxiliary power-difference ratio $H(p) = (s^{2p} - 1) / (r^{2p} - 1)$. -/
noncomputable def hRatio (s r p : ℝ) : ℝ :=
  (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1)

/-- Unfolding equation for `hRatio`. -/
theorem hRatio_def (s r p : ℝ) : hRatio s r p = (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) := rfl

/-- Negated-numerator-and-denominator representation of `hRatio`. -/
theorem hRatio_eq_one_sub_div (s r p : ℝ) :
    hRatio s r p = (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := by
  rw [hRatio_def, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- For $1 < s < r$ and $p < 0$, the ratio `hRatio s r p` lies strictly in $(0, 1)$. -/
theorem hRatio_mem_Ioo {s r p : ℝ} (hs : 1 < s) (hsr : s < r) (hp : p < 0) :
    hRatio s r p ∈ Ioo (0 : ℝ) 1 := by
  have hr : 1 < r := hs.trans hsr
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hr2p_lt_s2p : r ^ (2 * p) < s ^ (2 * p) :=
    Real.rpow_lt_rpow_of_neg hs_pos hsr (by linarith)
  have hs2p_lt1 : s ^ (2 * p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs (by linarith)
  have hden : 0 < 1 - r ^ (2 * p) := by linarith
  rw [hRatio_eq_one_sub_div]
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private noncomputable def auxLogRatio (t : ℝ) : ℝ :=
  t * Real.log t / (t - 1)

private lemma strictMonoOn_auxLogRatio : StrictMonoOn auxLogRatio (Ioo (0 : ℝ) 1) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt auxLogRatio ((t - 1 - Real.log t) / (t - 1) ^ 2) t := fun t ht ↦ by
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
    have hmul : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne')
    have hmul' : HasDerivAt (fun x ↦ x * Real.log x) (Real.log t + 1) t :=
      hmul.congr_deriv (by rw [one_mul, mul_inv_cancel₀ ht.1.ne'])
    exact (hmul'.div ((hasDerivAt_id' t).sub_const 1) ht1).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]
  exact div_pos (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht.1 ht.2.ne))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne))

private lemma hasDerivAt_hRatio {s r p : ℝ} (hs : 1 < s) (hsr : s < r) (hp : p < 0) :
    let u := s ^ (2 * p)
    let v := r ^ (2 * p)
    HasDerivAt (hRatio s r) ((u - 1) / (p * (v - 1)) * (auxLogRatio u - auxLogRatio v)) p := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hr_pos : 0 < r := hs_pos.trans hsr
  set u := s ^ (2 * p)
  set v := r ^ (2 * p)
  have hu_lt1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs (by linarith)
  have hv_lt1 : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (hs.trans hsr) (by linarith)
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu_lt1.ne
  have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv_lt1.ne
  have hdu : HasDerivAt (fun x : ℝ ↦ s ^ (2 * x)) (Real.log s * 2 * u) p :=
    ((hasDerivAt_id' p).const_mul 2).const_rpow hs_pos |>.congr_deriv (by dsimp [u]; ring)
  have hdv : HasDerivAt (fun x : ℝ ↦ r ^ (2 * x)) (Real.log r * 2 * v) p :=
    ((hasDerivAt_id' p).const_mul 2).const_rpow hr_pos |>.congr_deriv (by dsimp [v]; ring)
  have hlog_u : Real.log u = 2 * p * Real.log s := Real.log_rpow hs_pos (2 * p)
  have hlog_v : Real.log v = 2 * p * Real.log r := Real.log_rpow hr_pos (2 * p)
  unfold hRatio
  refine ((hdu.sub_const 1).div (hdv.sub_const 1) hv1).congr_deriv ?_
  change (Real.log s * 2 * u * (v - 1) - (u - 1) * (Real.log r * 2 * v)) / (v - 1) ^ 2 = _
  dsimp only [auxLogRatio]
  rw [hlog_u, hlog_v]
  field_simp [hp.ne, hu1, hv1]

/-- Negative derivative $H'(p) < 0$ for $1 < s < r$ and $p < 0$. -/
theorem deriv_hRatio_neg {s r p : ℝ} (hs : 1 < s) (hsr : s < r) (hp : p < 0) :
    deriv (hRatio s r) p < 0 := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hr_pos : 0 < r := hs_pos.trans hsr
  set u := s ^ (2 * p)
  set v := r ^ (2 * p)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hr_pos _
  have hv_lt_u : v < u := Real.rpow_lt_rpow_of_neg hs_pos hsr (by linarith)
  have hu_lt1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs (by linarith)
  have hv_mem : v ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, hv_lt_u.trans hu_lt1⟩
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos.trans hv_lt_u, hu_lt1⟩
  have hdiff_pos : 0 < auxLogRatio u - auxLogRatio v :=
    sub_pos.mpr (strictMonoOn_auxLogRatio hv_mem hu_mem hv_lt_u)
  have hpref_neg : (u - 1) / (p * (v - 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg hp (by linarith [hv_mem.2]))
  rw [(hasDerivAt_hRatio hs hsr hp).deriv]
  exact mul_neg_of_neg_of_pos hpref_neg hdiff_pos

/-- Strict decreasing monotonicity of $p \mapsto H(p) = (s^{2p} - 1) / (r^{2p} - 1)$ on
$(-\infty, 0)$ for $1 < s < r$. -/
theorem lemma_4_1 {s r : ℝ} (hs : 1 < s) (hsr : s < r) :
    StrictAntiOn (hRatio s r) (Iio 0) :=
  strictAntiOn_of_deriv_neg (convex_Iio 0)
    (fun _ hp ↦ (hasDerivAt_hRatio hs hsr hp).continuousAt.continuousWithinAt)
    fun _ hp ↦ deriv_hRatio_neg hs hsr (by simpa [interior_Iio] using hp)

private lemma one_sub_hRatio_eq {s r p : ℝ} (hp : p < 0) (hr : 1 < r) :
    1 - hRatio s r p = (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) := by
  have hden : 1 - r ^ (2 * p) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)).ne'
  rw [hRatio_eq_one_sub_div]
  field_simp [hden]
  ring

/-- Strict decreasing monotonicity of $p \mapsto F_{p,q}(s, \alpha, r)$ on $(-\infty, 0)$ for
$1 \le q$, $0 \le \alpha < 1$, and $1 < s < r$. -/
theorem strictAntiOn_radicandFPQ_p {q s α r : ℝ}
    (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α < 1) (hs : 1 < s) (hsr : s < r) :
    StrictAntiOn (fun p ↦ radicandFPQ p q s α r) (Iio 0) := by
  have hr : 1 < r := hs.trans hsr
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  set A : ℝ := r ^ 2 + α ^ 2
  set B : ℝ := 1 + α ^ 2 * r ^ 2
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBA : B < A := by
    have : 0 < (r ^ 2 - 1) * (1 - α ^ 2) := mul_pos (by nlinarith) (by nlinarith)
    dsimp [A, B]; linarith
  have hBq_pos : 0 < B ^ q := Real.rpow_pos_of_pos hB_pos q
  have hBq_lt_Aq : B ^ q < A ^ q := Real.rpow_lt_rpow hB_pos.le hBA hq_pos
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  have hw_lt : hRatio s r p₂ < hRatio s r p₁ := lemma_4_1 hs hsr hp₁ hp₂ hp₁₂
  have hw₂_pos : 0 < hRatio s r p₂ := (hRatio_mem_Ioo hs hsr hp₂).1
  have hrew : ∀ p < 0, (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * A ^ q +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * B ^ q =
      B ^ q + hRatio s r p * (A ^ q - B ^ q) := fun p hp ↦ by
    rw [← hRatio_eq_one_sub_div, ← one_sub_hRatio_eq hp hr]; ring
  have hU₂_pos : 0 < B ^ q + hRatio s r p₂ * (A ^ q - B ^ q) :=
    add_pos hBq_pos (mul_pos hw₂_pos (sub_pos.mpr hBq_lt_Aq))
  have hU_lt : B ^ q + hRatio s r p₂ * (A ^ q - B ^ q) <
      B ^ q + hRatio s r p₁ * (A ^ q - B ^ q) := by
    linarith [mul_lt_mul_of_pos_right hw_lt (sub_pos.mpr hBq_lt_Aq)]
  have hpow_lt := Real.rpow_lt_rpow hU₂_pos.le hU_lt (one_div_pos.mpr hq_pos)
  rw [radicandFPQ_def, radicandFPQ_def]
  change ((1 - s ^ (2 * p₂)) / (1 - r ^ (2 * p₂)) * A ^ q +
        (s ^ (2 * p₂) - r ^ (2 * p₂)) / (1 - r ^ (2 * p₂)) * B ^ q) ^ (1 / q) -
      s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) <
    ((1 - s ^ (2 * p₁)) / (1 - r ^ (2 * p₁)) * A ^ q +
        (s ^ (2 * p₁) - r ^ (2 * p₁)) / (1 - r ^ (2 * p₁)) * B ^ q) ^ (1 / q) -
      s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ)
  rw [hrew p₂ hp₂, hrew p₁ hp₁]
  linarith

/-- Strict decreasing monotonicity of $p \mapsto F_p(s, \alpha, r)$ on $(-\infty, 0)$ for
$0 \le \alpha < 1$ and $1 < s < r$. -/
theorem strictAntiOn_radicandFP_p {s α r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hs : 1 < s) (hsr : s < r) :
    StrictAntiOn (fun p ↦ radicandFP p s α r) (Iio 0) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  rw [← radicandFPQ_one_eq_radicandFP, ← radicandFPQ_one_eq_radicandFP]
  exact strictAntiOn_radicandFPQ_p le_rfl hα0 hα1 hs hsr hp₁ hp₂ hp₁₂

/-- Strict increasing monotonicity of $p \mapsto \Theta_{p,q}\{\alpha, r\}$ on $(-\infty, -1]$ for
$1 \le q$ and $0 < \alpha < 1 < r$. -/
theorem theorem_6_5 {q α r : ℝ} (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    StrictMonoOn (fun p ↦ periodThetaPQBrace p q α r) (Iic (-1)) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  rw [periodThetaPQBrace_def, periodThetaPQBrace_def]
  exact integral_inv_sqrt_lt_of_gt_on_Ioo hr
    (intervalIntegrable_inv_sqrt_radicandFPQ hp₁ hq hα0.le hα1.le hr)
    (intervalIntegrable_inv_sqrt_radicandFPQ hp₂ hq hα0.le hα1.le hr)
    (fun s hs ↦ radicandFPQ_pos hp₂ hq hα0.le hα1.le hr hs)
    (fun s hs ↦ strictAntiOn_radicandFPQ_p hq hα0.le hα1 hs.1 hs.2
      (hp₁.trans_lt (by norm_num)) (hp₂.trans_lt (by norm_num)) hp₁₂)

/-- Increasing monotonicity of $p \mapsto \Theta_{p,q}\{\alpha, r\}$ on $(-\infty, -1]$ for
$1 \le q$ and $0 < \alpha < 1 < r$. -/
theorem monotoneOn_periodThetaPQBrace_p {q α r : ℝ}
    (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    MonotoneOn (fun p ↦ periodThetaPQBrace p q α r) (Iic (-1)) :=
  (theorem_6_5 hq hα0 hα1 hr).monotoneOn

/-- Strict increasing monotonicity of $p \mapsto \Theta_p\{\alpha, r\}$ on $(-\infty, -1]$ for
$0 < \alpha < 1 < r$. -/
theorem theorem_4_2 {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    StrictMonoOn (fun p ↦ periodThetaPBrace p α r) (Iic (-1)) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  rw [← periodThetaPQBrace_one, ← periodThetaPQBrace_one]
  exact theorem_6_5 le_rfl hα0 hα1 hr hp₁ hp₂ hp₁₂

/-- Increasing monotonicity of $p \mapsto \Theta_p\{\alpha, r\}$ on $(-\infty, -1]$ for
$0 < \alpha < 1 < r$. -/
theorem monotoneOn_periodThetaPBrace_p {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    MonotoneOn (fun p ↦ periodThetaPBrace p α r) (Iic (-1)) :=
  (theorem_4_2 hα0 hα1 hr).monotoneOn

/-- Strict upper bound $\Theta_p\{\alpha, r\} < \pi / 2$ for $p < -1$ and $0 < \alpha < 1 < r$. -/
theorem corollary_4_3 {p α r : ℝ} (hp : p < -1) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    periodThetaPBrace p α r < Real.pi / 2 := by
  calc periodThetaPBrace p α r
      < periodThetaPBrace (-1) α r := theorem_4_2 hα0 hα1 hr hp.le le_rfl hp
    _ = Real.pi / 2 := periodThetaPBrace_neg_one α hr

/-! ### Part 3: Monotonicity in `q` -/

/-- Weighted $q$-power mean $K(q) = (\lambda A^q + (1 - \lambda) B^q)^{1 / q}$. -/
noncomputable def powerMeanK (A B lam q : ℝ) : ℝ :=
  (lam * A ^ q + (1 - lam) * B ^ q) ^ (1 / q)

/-- Unfolding equation for `powerMeanK`. -/
theorem powerMeanK_def (A B lam q : ℝ) :
    powerMeanK A B lam q = (lam * A ^ q + (1 - lam) * B ^ q) ^ (1 / q) := rfl

/-- Representation of `radicandFPQ` in terms of `powerMeanK` and `hRatio` when $p < 0$ and
$1 < r$. -/
theorem radicandFPQ_eq_powerMeanK_sub {p q s α r : ℝ} (hp : p < 0) (hr : 1 < r) :
    radicandFPQ p q s α r =
      powerMeanK (r ^ 2 + α ^ 2) (1 + α ^ 2 * r ^ 2) (hRatio s r p) q -
        s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) := by
  rw [radicandFPQ_def, powerMeanK_def, one_sub_hRatio_eq hp hr, hRatio_eq_one_sub_div]

/-- Increasing monotonicity of $q \mapsto (\lambda A^q + (1 - \lambda) B^q)^{1 / q}$ on
$(0, \infty)$ for $0 \le A, B$ and $0 \le \lambda \le 1$. -/
theorem monotoneOn_powerMeanK {A B lam : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    MonotoneOn (powerMeanK A B lam) (Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
  set ρ : ℝ := q₂ / q₁
  have hρ_gt1 : 1 < ρ := (one_lt_div hq₁).mpr hlt
  set x : ℝ := A ^ q₁
  set y : ℝ := B ^ q₁
  have hx_nn : 0 ≤ x := Real.rpow_nonneg hA q₁
  have hy_nn : 0 ≤ y := Real.rpow_nonneg hB q₁
  have hxr : x ^ ρ = A ^ q₂ := by
    dsimp [x, ρ]; rw [← Real.rpow_mul hA, mul_div_cancel₀ _ hq₁.ne']
  have hyr : y ^ ρ = B ^ q₂ := by
    dsimp [y, ρ]; rw [← Real.rpow_mul hB, mul_div_cancel₀ _ hq₁.ne']
  have hjensen := (convexOn_rpow hρ_gt1.le).2 hx_nn hy_nn hlam0 (sub_nonneg.mpr hlam1)
    (add_sub_cancel lam 1)
  simp only [smul_eq_mul, hxr, hyr] at hjensen
  have hcomb_nn : 0 ≤ lam * x + (1 - lam) * y :=
    add_nonneg (mul_nonneg hlam0 hx_nn) (mul_nonneg (sub_nonneg.mpr hlam1) hy_nn)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hcomb_nn ρ) hjensen (one_div_pos.mpr hq₂).le
  rw [← Real.rpow_mul hcomb_nn, show ρ * (1 / q₂) = 1 / q₁ by
    dsimp [ρ]; field_simp [hq₁.ne', hq₂.ne']] at hpow
  exact hpow

/-- Strict increasing monotonicity of $q \mapsto (\lambda A^q + (1 - \lambda) B^q)^{1 / q}$ on
$(0, \infty)$ for $0 < A, B$, $A \neq B$, and $0 < \lambda < 1$. -/
theorem strictMonoOn_powerMeanK {A B lam : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictMonoOn (powerMeanK A B lam) (Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  set ρ : ℝ := q₂ / q₁
  have hρ_gt1 : 1 < ρ := (one_lt_div hq₁).mpr hlt
  set x : ℝ := A ^ q₁
  set y : ℝ := B ^ q₁
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hA q₁
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hB q₁
  have hx_ne_y : x ≠ y := fun hxy ↦ hne (Real.rpow_left_injOn hq₁.ne' hA.le hB.le hxy)
  have hxr : x ^ ρ = A ^ q₂ := by
    dsimp [x, ρ]; rw [← Real.rpow_mul hA.le, mul_div_cancel₀ _ hq₁.ne']
  have hyr : y ^ ρ = B ^ q₂ := by
    dsimp [y, ρ]; rw [← Real.rpow_mul hB.le, mul_div_cancel₀ _ hq₁.ne']
  have hjensen := (strictConvexOn_rpow hρ_gt1).2 hx_pos.le hy_pos.le hx_ne_y hlam0
    (sub_pos.mpr hlam1) (add_sub_cancel lam 1)
  simp only [smul_eq_mul, hxr, hyr] at hjensen
  have hcomb_pos : 0 < lam * x + (1 - lam) * y :=
    add_pos (mul_pos hlam0 hx_pos) (mul_pos (sub_pos.mpr hlam1) hy_pos)
  have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hcomb_pos ρ).le hjensen
    (one_div_pos.mpr hq₂)
  rw [← Real.rpow_mul hcomb_pos.le, show ρ * (1 / q₂) = 1 / q₁ by
    dsimp [ρ]; field_simp [hq₁.ne', hq₂.ne']] at hpow
  exact hpow

/-- Increasing monotonicity of $K(q) = (\lambda A^q + (1 - \lambda) B^q)^{1 / q}$ on $(0, \infty)$
for $1 < A, B$ and $0 < \lambda < 1$, with strict increasing monotonicity whenever $A \neq B$. -/
theorem lemma_6_6 {A B lam : ℝ} (hA : 1 < A) (hB : 1 < B) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    MonotoneOn (powerMeanK A B lam) (Ioi 0) ∧
      (A ≠ B → StrictMonoOn (powerMeanK A B lam) (Ioi 0)) :=
  ⟨monotoneOn_powerMeanK (zero_lt_one.trans hA).le (zero_lt_one.trans hB).le hlam0.le hlam1.le,
    fun hne ↦ strictMonoOn_powerMeanK (zero_lt_one.trans hA) (zero_lt_one.trans hB) hne
      hlam0 hlam1⟩

/-- Strict increasing monotonicity of $q \mapsto F_{p,q}(s, \alpha, r)$ on $(0, \infty)$ for
$p < 0$, $0 \le \alpha < 1$, and $1 < s < r$. -/
theorem strictMonoOn_radicandFPQ_q {p s α r : ℝ}
    (hp : p < 0) (hα0 : 0 ≤ α) (hα1 : α < 1) (hs : 1 < s) (hsr : s < r) :
    StrictMonoOn (fun q ↦ radicandFPQ p q s α r) (Ioi 0) := by
  have hr : 1 < r := hs.trans hsr
  set A : ℝ := r ^ 2 + α ^ 2
  set B : ℝ := 1 + α ^ 2 * r ^ 2
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBA : B < A := by
    have : 0 < (r ^ 2 - 1) * (1 - α ^ 2) := mul_pos (by nlinarith) (by nlinarith)
    dsimp [A, B]; linarith
  obtain ⟨hlam0, hlam1⟩ := hRatio_mem_Ioo hs hsr hp
  intro q₁ hq₁ q₂ hq₂ hlt; dsimp only
  rw [radicandFPQ_eq_powerMeanK_sub hp hr, radicandFPQ_eq_powerMeanK_sub hp hr]
  have hlt_K := strictMonoOn_powerMeanK (hB_pos.trans hBA) hB_pos hBA.ne' hlam0 hlam1 hq₁ hq₂ hlt
  linarith

/-- Strict decreasing monotonicity of $q \mapsto \Theta_{p,q}\{\alpha, r\}$ on $[1, \infty)$ for
$p \le -1$ and $0 < \alpha < 1 < r$. -/
theorem theorem_6_7 {p α r : ℝ} (hp : p ≤ -1) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    StrictAntiOn (fun q ↦ periodThetaPQBrace p q α r) (Ici 1) := by
  have hp_neg : p < 0 := hp.trans_lt (by norm_num)
  intro q₁ hq₁ q₂ hq₂ hq₁₂; dsimp only
  rw [periodThetaPQBrace_def, periodThetaPQBrace_def]
  exact integral_inv_sqrt_lt_of_gt_on_Ioo hr
    (intervalIntegrable_inv_sqrt_radicandFPQ hp hq₂ hα0.le hα1.le hr)
    (intervalIntegrable_inv_sqrt_radicandFPQ hp hq₁ hα0.le hα1.le hr)
    (fun s hs ↦ radicandFPQ_pos hp hq₁ hα0.le hα1.le hr hs)
    (fun s hs ↦ strictMonoOn_radicandFPQ_q hp_neg hα0.le hα1 hs.1 hs.2
      (zero_lt_one.trans_le hq₁) (zero_lt_one.trans_le hq₂) hq₁₂)

/-- Decreasing monotonicity of $q \mapsto \Theta_{p,q}\{\alpha, r\}$ on $[1, \infty)$ for
$p \le -1$ and $0 < \alpha < 1 < r$. -/
theorem antitoneOn_periodThetaPQBrace_q {p α r : ℝ}
    (hp : p ≤ -1) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    AntitoneOn (fun q ↦ periodThetaPQBrace p q α r) (Ici 1) :=
  (theorem_6_7 hp hα0 hα1 hr).antitoneOn

/-! ### Part 4: Monotonicity in `α` and Sharp Two-Sided Period Bounds -/

private lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Strict positivity of $((s^{2p} - 1) / (r^{2p} - 1)) (r^2 - 1) - r^2 (1 - s^{-2})$ for
$p < -1$ and $1 < s < r$. -/
theorem eq_4_5 {p s r : ℝ} (hp : p < -1) (hs : 1 < s) (hsr : s < r) :
    0 < (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) - r ^ 2 * (1 - s ^ (-2 : ℝ)) := by
  have hr : 1 < r := hs.trans hsr
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr2_sub : 0 < r ^ 2 - 1 := by nlinarith
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by linarith
  have hlt : hRatio s r (-1) < hRatio s r p :=
    lemma_4_1 hs hsr (hp.trans (by norm_num)) (by norm_num : (-1 : ℝ) < 0) hp
  have hm1 : hRatio s r (-1) * (r ^ 2 - 1) = r ^ 2 * (1 - s ^ (-2 : ℝ)) := by
    rw [hRatio_def, show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num, rpow_neg_two_eq_inv_sq hr_pos]
    field_simp [hr_pos.ne', h1r2_ne]
    ring
  have hmul := mul_lt_mul_of_pos_right hlt hr2_sub
  rw [hm1, hRatio_def] at hmul
  linarith

/-- Strict positivity of $((s^{2p} - 1) / (r^{2p} - 1)) (r^2 - 1) - (s^2 - 1)$ for $p < -1$ and
$1 < s < r$. -/
theorem eq_4_4 {p s r : ℝ} (hp : p < -1) (hs : 1 < s) (hsr : s < r) :
    0 < (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) - (s ^ 2 - 1) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hgap : s ^ 2 - 1 < r ^ 2 * (1 - s ^ (-2 : ℝ)) := by
    have hdiff : r ^ 2 * (1 - s ^ (-2 : ℝ)) - (s ^ 2 - 1) =
        (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 := by
      rw [rpow_neg_two_eq_inv_sq hs_pos]; field_simp [hs_pos.ne']
    have hs2_lt_r2 : s ^ 2 < r ^ 2 := pow_lt_pow_left₀ hsr hs_pos.le two_ne_zero
    have hs2_gt1 : 1 < s ^ 2 := one_lt_pow₀ hs two_ne_zero
    have hpos : 0 < (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 :=
      div_pos (mul_pos (sub_pos.mpr hs2_lt_r2) (sub_pos.mpr hs2_gt1)) (sq_pos_of_pos hs_pos)
    linarith
  linarith [eq_4_5 hp hs hsr]

/-- Convex-combination bound $\lambda r^{-2} + (1 - \lambda) < s^{-2}$ with
$\lambda = \mathrm{hRatio}(s, r, p)$ for $p < -1$ and $1 < s < r$. -/
theorem eq_6_18 {p s r : ℝ} (hp : p < -1) (hs : 1 < s) (hsr : s < r) :
    hRatio s r p * r ^ (-2 : ℝ) + (1 - hRatio s r p) < s ^ (-2 : ℝ) := by
  have hr_pos : 0 < r := zero_lt_one.trans (hs.trans hsr)
  have hdiff : s ^ (-2 : ℝ) - (hRatio s r p * r ^ (-2 : ℝ) + (1 - hRatio s r p)) =
      ((s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) -
        r ^ 2 * (1 - s ^ (-2 : ℝ))) / r ^ 2 := by
    rw [hRatio_def, rpow_neg_two_eq_inv_sq hr_pos]
    field_simp [hr_pos.ne']
    ring
  linarith [div_pos (eq_4_5 hp hs hsr) (sq_pos_of_pos hr_pos)]

private lemma hasDerivAt_radicandFPQ_alpha {p q s r α : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hs : 1 < s) (hsr : s < r) :
    let lam := hRatio s r p
    let A := r ^ 2 + α ^ 2
    let B := 1 + α ^ 2 * r ^ 2
    let U := lam * A ^ q + (1 - lam) * B ^ q
    HasDerivAt (fun t ↦ radicandFPQ p q s t r)
      (2 * α * r ^ 2 * (U ^ ((1 - q) / q) *
        (lam * r ^ (-2 : ℝ) * A ^ (q - 1) + (1 - lam) * B ^ (q - 1)) - s ^ (-2 : ℝ))) α := by
  have hr : 1 < r := hs.trans hsr
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hlam0, hlam1⟩ := hRatio_mem_Ioo hs hsr hp
  set lam := hRatio s r p
  set A : ℝ → ℝ := fun t ↦ r ^ 2 + t ^ 2
  set B : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * r ^ 2
  have hA_pos : 0 < A α := by dsimp [A]; positivity
  have hB_pos : 0 < B α := by dsimp [B]; positivity
  have hr2_inv : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
    rw [rpow_neg_two_eq_inv_sq hr_pos, mul_inv_cancel₀ (sq_pos_of_pos hr_pos).ne']
  have hdA : HasDerivAt A (2 * α * r ^ 2 * r ^ (-2 : ℝ)) α :=
    ((hasDerivAt_const α (r ^ 2)).fun_add (hasDerivAt_pow 2 α)).congr_deriv
      (by rw [mul_assoc (2 * α), hr2_inv]; ring)
  have hdB : HasDerivAt B (2 * α * r ^ 2) α :=
    ((hasDerivAt_const α 1).fun_add ((hasDerivAt_pow 2 α).mul_const (r ^ 2))).congr_deriv
      (by ring)
  have hdAq : HasDerivAt (fun t ↦ A t ^ q)
      (q * A α ^ (q - 1) * (2 * α * r ^ 2 * r ^ (-2 : ℝ))) α :=
    (hdA.rpow_const (p := q) (Or.inl hA_pos.ne')).congr_deriv (by ring)
  have hdBq : HasDerivAt (fun t ↦ B t ^ q) (q * B α ^ (q - 1) * (2 * α * r ^ 2)) α :=
    (hdB.rpow_const (p := q) (Or.inl hB_pos.ne')).congr_deriv (by ring)
  set U : ℝ → ℝ := fun t ↦ lam * A t ^ q + (1 - lam) * B t ^ q
  have hU_pos : 0 < U α :=
    add_pos (mul_pos hlam0 (Real.rpow_pos_of_pos hA_pos q))
      (mul_pos (sub_pos.mpr hlam1) (Real.rpow_pos_of_pos hB_pos q))
  have hdU : HasDerivAt U
      (lam * (q * A α ^ (q - 1) * (2 * α * r ^ 2 * r ^ (-2 : ℝ))) +
        (1 - lam) * (q * B α ^ (q - 1) * (2 * α * r ^ 2))) α :=
    (hdAq.const_mul lam).fun_add (hdBq.const_mul (1 - lam))
  have hdU_pow := hdU.rpow_const (p := 1 / q) (Or.inl hU_pos.ne')
  have hd_tail : HasDerivAt (fun t ↦ t ^ 2 * r ^ 2 * s ^ (-2 : ℝ))
      (2 * α * r ^ 2 * s ^ (-2 : ℝ)) α :=
    (((hasDerivAt_pow 2 α).mul_const (r ^ 2)).mul_const (s ^ (-2 : ℝ))).congr_deriv (by ring)
  have hrew : ∀ t : ℝ,
      radicandFPQ p q s t r = U t ^ (1 / q) - s ^ 2 - t ^ 2 * r ^ 2 * s ^ (-2 : ℝ) :=
    fun t ↦ radicandFPQ_eq_powerMeanK_sub hp hr
  have hexp : 1 / q - 1 = (1 - q) / q := by field_simp [hq_pos.ne']
  refine (((hdU_pow.sub_const (s ^ 2)).fun_sub hd_tail).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hrew)).congr_deriv ?_
  rw [hexp]
  field_simp [hq_pos.ne']
  dsimp only [U, A, B]
  ring

/-- Strict decreasing monotonicity of $\alpha \mapsto F_{p,q}(s, \alpha, r)$ on $[0, 1]$ for
$p < -1$, $1 \le q$, and $1 < s < r$. -/
theorem strictAntiOn_radicandFPQ_alpha_Icc {p q s r : ℝ}
    (hp : p < -1) (hq : 1 ≤ q) (hs : 1 < s) (hsr : s < r) :
    StrictAntiOn (fun α ↦ radicandFPQ p q s α r) (Icc 0 1) := by
  have hp_neg : p < 0 := hp.trans (by norm_num)
  have hr : 1 < r := hs.trans hsr
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hr_pos : 0 < r := hs_pos.trans hsr
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hlam0, hlam1⟩ := hRatio_mem_Ioo hs hsr hp_neg
  set lam := hRatio s r p
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun α _ ↦ (hasDerivAt_radicandFPQ_alpha hp_neg hq hs hsr).continuousAt.continuousWithinAt)
    fun α hα ↦ ?_
  rw [interior_Icc] at hα
  rw [(hasDerivAt_radicandFPQ_alpha hp_neg hq hs hsr).deriv]
  set A : ℝ := r ^ 2 + α ^ 2
  set B : ℝ := 1 + α ^ 2 * r ^ 2
  set U : ℝ := lam * A ^ q + (1 - lam) * B ^ q
  set D : ℝ := lam * A ^ (q - 1) + (1 - lam) * B ^ (q - 1)
  set N : ℝ := lam * r ^ (-2 : ℝ) * A ^ (q - 1) + (1 - lam) * B ^ (q - 1)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBA : B < A := by
    have : 0 < (r ^ 2 - 1) * (1 - α ^ 2) := mul_pos (by nlinarith) (by nlinarith [hα.1, hα.2])
    dsimp [A, B]; linarith
  have hA_pos : 0 < A := hB_pos.trans hBA
  have hU_pos : 0 < U := add_pos (mul_pos hlam0 (Real.rpow_pos_of_pos hA_pos q))
    (mul_pos (sub_pos.mpr hlam1) (Real.rpow_pos_of_pos hB_pos q))
  have hD_pos : 0 < D := add_pos (mul_pos hlam0 (Real.rpow_pos_of_pos hA_pos _))
    (mul_pos (sub_pos.mpr hlam1) (Real.rpow_pos_of_pos hB_pos _))
  have hN_nn : 0 ≤ N := add_nonneg
    (mul_nonneg (mul_nonneg hlam0.le (Real.rpow_nonneg hr_pos.le _))
      (Real.rpow_nonneg hA_pos.le _))
    (mul_nonneg (sub_nonneg.mpr hlam1.le) (Real.rpow_nonneg hB_pos.le _))
  have hD_le_U : D ≤ U ^ ((q - 1) / q) := by
    rcases eq_or_lt_of_le hq with rfl | hq_gt1
    · dsimp [D]; simp only [sub_self, zero_div, Real.rpow_zero, mul_one]; linarith
    · have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
      have hm := monotoneOn_powerMeanK hA_pos.le hB_pos.le hlam0.le hlam1.le hq1_pos hq_pos
        (by linarith)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hD_pos.le _) hm hq1_pos.le
      change (D ^ (1 / (q - 1))) ^ (q - 1) ≤ (U ^ (1 / q)) ^ (q - 1) at hpow
      rw [← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hU_pos.le,
        one_div_mul_cancel hq1_pos.ne', Real.rpow_one, one_div_mul_eq_div] at hpow
      exact hpow
  have hU_inv_le : U ^ ((1 - q) / q) ≤ D⁻¹ := by
    rw [show (1 - q) / q = -((q - 1) / q) by ring, Real.rpow_neg hU_pos.le]
    exact inv_anti₀ hD_pos hD_le_U
  have hstep1 : U ^ ((1 - q) / q) * N - s ^ (-2 : ℝ) ≤
      (lam * A ^ (q - 1) * (r ^ (-2 : ℝ) - s ^ (-2 : ℝ)) +
        (1 - lam) * B ^ (q - 1) * (1 - s ^ (-2 : ℝ))) / D := by
    have hmul := mul_le_mul_of_nonneg_right hU_inv_le hN_nn
    have hrew : D⁻¹ * N - s ^ (-2 : ℝ) =
        (lam * A ^ (q - 1) * (r ^ (-2 : ℝ) - s ^ (-2 : ℝ)) +
          (1 - lam) * B ^ (q - 1) * (1 - s ^ (-2 : ℝ))) / D := by
      dsimp [N, D]; field_simp [hD_pos.ne']; ring
    linarith
  have hrs_inv_neg : r ^ (-2 : ℝ) - s ^ (-2 : ℝ) < 0 :=
    sub_neg.mpr (Real.rpow_lt_rpow_of_neg hs_pos hsr (by norm_num))
  have hBA_pow : B ^ (q - 1) ≤ A ^ (q - 1) :=
    Real.rpow_le_rpow hB_pos.le hBA.le (sub_nonneg.mpr hq)
  have hnum_le : lam * A ^ (q - 1) * (r ^ (-2 : ℝ) - s ^ (-2 : ℝ)) +
        (1 - lam) * B ^ (q - 1) * (1 - s ^ (-2 : ℝ)) ≤
      B ^ (q - 1) * (lam * r ^ (-2 : ℝ) + (1 - lam) - s ^ (-2 : ℝ)) := by
    have h1 : A ^ (q - 1) * (r ^ (-2 : ℝ) - s ^ (-2 : ℝ)) ≤
        B ^ (q - 1) * (r ^ (-2 : ℝ) - s ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonpos_right hBA_pow hrs_inv_neg.le
    have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
    linarith
  have hnum_neg : B ^ (q - 1) * (lam * r ^ (-2 : ℝ) + (1 - lam) - s ^ (-2 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hB_pos _) (sub_neg.mpr (eq_6_18 hp hs hsr))
  have hbracket_neg : U ^ ((1 - q) / q) * N - s ^ (-2 : ℝ) < 0 :=
    hstep1.trans_lt (div_neg_of_neg_of_pos (hnum_le.trans_lt hnum_neg) hD_pos)
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos hα.1) (sq_pos_of_pos hr_pos))
    hbracket_neg

/-- Strict decreasing monotonicity of $\alpha \mapsto F_{p,q}(s, \alpha, r)$ on $(0, 1)$ for
$p < -1$, $1 \le q$, and $1 < s < r$. -/
theorem lemma_6_8 {p q s r : ℝ} (hp : p < -1) (hq : 1 ≤ q) (hs : 1 < s) (hsr : s < r) :
    StrictAntiOn (fun α ↦ radicandFPQ p q s α r) (Ioo 0 1) :=
  (strictAntiOn_radicandFPQ_alpha_Icc hp hq hs hsr).mono Ioo_subset_Icc_self

/-- Strict decreasing monotonicity of $\alpha \mapsto F_p(s, \alpha, r)$ on $(0, 1)$ for
$p < -1$ and $1 < s < r$. -/
theorem strictAntiOn_radicandFP_alpha {p s r : ℝ} (hp : p < -1) (hs : 1 < s) (hsr : s < r) :
    StrictAntiOn (fun α ↦ radicandFP p s α r) (Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hα₁₂; dsimp only
  rw [← radicandFPQ_one_eq_radicandFP, ← radicandFPQ_one_eq_radicandFP]
  exact lemma_6_8 hp le_rfl hs hsr hα₁ hα₂ hα₁₂

/-- Strict increasing monotonicity of $\alpha \mapsto \Theta_{p,q}\{\alpha, r\}$ on $[0, 1]$ for
$p < -1$, $1 \le q$, and $1 < r$. -/
theorem strictMonoOn_periodThetaPQBrace_alpha_Icc {p q r : ℝ}
    (hp : p < -1) (hq : 1 ≤ q) (hr : 1 < r) :
    StrictMonoOn (fun α ↦ periodThetaPQBrace p q α r) (Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hα₁₂; dsimp only
  rw [periodThetaPQBrace_def, periodThetaPQBrace_def]
  exact integral_inv_sqrt_lt_of_gt_on_Ioo hr
    (intervalIntegrable_inv_sqrt_radicandFPQ hp.le hq hα₁.1 hα₁.2 hr)
    (intervalIntegrable_inv_sqrt_radicandFPQ hp.le hq hα₂.1 hα₂.2 hr)
    (fun s hs ↦ radicandFPQ_pos hp.le hq hα₂.1 hα₂.2 hr hs)
    (fun s hs ↦ strictAntiOn_radicandFPQ_alpha_Icc hp hq hs.1 hs.2 hα₁ hα₂ hα₁₂)

/-- Strict increasing monotonicity of $\alpha \mapsto \Theta_{p,q}\{\alpha, r\}$ on $[0, 1)$ for
$p < -1$, $1 \le q$, and $1 < r$. -/
theorem strictMonoOn_periodThetaPQBrace_alpha_Ico {p q r : ℝ}
    (hp : p < -1) (hq : 1 ≤ q) (hr : 1 < r) :
    StrictMonoOn (fun α ↦ periodThetaPQBrace p q α r) (Ico 0 1) :=
  (strictMonoOn_periodThetaPQBrace_alpha_Icc hp hq hr).mono Ico_subset_Icc_self

/-- Strict increasing monotonicity of $\alpha \mapsto \Theta_{p,q}\{\alpha, r\}$ on $(0, 1)$ for
$p < -1$, $1 \le q$, and $1 < r$. -/
theorem theorem_6_9 {p q r : ℝ} (hp : p < -1) (hq : 1 ≤ q) (hr : 1 < r) :
    StrictMonoOn (fun α ↦ periodThetaPQBrace p q α r) (Ioo 0 1) :=
  (strictMonoOn_periodThetaPQBrace_alpha_Icc hp hq hr).mono Ioo_subset_Icc_self

/-- Strict increasing monotonicity of $\alpha \mapsto \Theta_p\{\alpha, r\}$ on $[0, 1)$ for
$p < -1$ and $1 < r$. -/
theorem strictMonoOn_periodThetaPBrace_alpha_Ico {p r : ℝ} (hp : p < -1) (hr : 1 < r) :
    StrictMonoOn (fun α ↦ periodThetaPBrace p α r) (Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hα₁₂; dsimp only
  rw [← periodThetaPQBrace_one, ← periodThetaPQBrace_one]
  exact strictMonoOn_periodThetaPQBrace_alpha_Ico hp le_rfl hr hα₁ hα₂ hα₁₂

/-- Strict increasing monotonicity of $\alpha \mapsto \Theta_p\{\alpha, r\}$ on $(0, 1)$ for
$p < -1$ and $1 < r$. -/
theorem strictMonoOn_periodThetaPBrace_alpha {p r : ℝ} (hp : p < -1) (hr : 1 < r) :
    StrictMonoOn (fun α ↦ periodThetaPBrace p α r) (Ioo 0 1) :=
  (strictMonoOn_periodThetaPBrace_alpha_Ico hp hr).mono Ioo_subset_Ico_self

/-- Increasing monotonicity of $\alpha \mapsto \Theta_p\{\alpha, r\}$ on $(0, 1)$ for $p \le -1$
and $1 < r$. -/
theorem theorem_4_4 {p r : ℝ} (hp : p ≤ -1) (hr : 1 < r) :
    MonotoneOn (fun α ↦ periodThetaPBrace p α r) (Ioo 0 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · intro α₁ _ α₂ _ _; dsimp only
    rw [periodThetaPBrace_neg_one α₁ hr, periodThetaPBrace_neg_one α₂ hr]
  · exact (strictMonoOn_periodThetaPBrace_alpha hp_lt hr).monotoneOn

/-- Strict lower bound $\pi / \sqrt{2q - 2p} < \hat{\Theta}_{p,q}(r)$ for $p < -1$, $1 \le q$,
and $1 < r$. -/
theorem pi_div_sqrt_lt_hatThetaPQ {p q r : ℝ} (hp : p < -1) (hq : 1 ≤ q) (hr : 1 < r) :
    Real.pi / Real.sqrt (2 * q - 2 * p) < hatThetaPQ p q r := by
  set r' : ℝ := (1 + r) / 2
  have hr'_gt1 : 1 < r' := by dsimp [r']; linarith
  have hr'_ltr : r' < r := by dsimp [r']; linarith
  have hneBot : NeBot (𝓝[>] (1 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨r, hr⟩
  have hle : Real.pi / Real.sqrt (2 * q - 2 * p) ≤ hatThetaPQ p q r' :=
    le_of_tendsto (tendsto_hatThetaPQ_nhdsGT_one hp.le hq)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT hr'_gt1) fun x hx ↦
        (strictMonoOn_hatThetaPQ hp hq hx.1 hr'_gt1 hx.2).le)
  exact hle.trans_lt (strictMonoOn_hatThetaPQ hp hq hr'_gt1 hr hr'_ltr)

/-- Strict lower bound $\pi / \sqrt{2 - 2p} < \hat{\Theta}_p(r)$ for $p < -1$ and $1 < r$. -/
theorem pi_div_sqrt_lt_hatThetaP {p r : ℝ} (hp : p < -1) (hr : 1 < r) :
    Real.pi / Real.sqrt (2 - 2 * p) < hatThetaP p r := by
  have h := pi_div_sqrt_lt_hatThetaPQ hp le_rfl hr
  rwa [mul_one, hatThetaPQ_one hp.le hr] at h

/-- Strict upper bound $\Theta_{p,q}\{\alpha, r\} < \pi / 2$ for $p < -1$, $1 \le q$, and
$0 < \alpha < 1 < r$. -/
theorem periodThetaPQBrace_lt_pi_div_two {p q α r : ℝ}
    (hp : p < -1) (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    periodThetaPQBrace p q α r < Real.pi / 2 := by
  calc periodThetaPQBrace p q α r
      ≤ periodThetaPQBrace p 1 α r :=
        antitoneOn_periodThetaPQBrace_q hp.le hα0 hα1 hr le_rfl hq hq
    _ = periodThetaPBrace p α r := periodThetaPQBrace_one p α r
    _ < Real.pi / 2 := corollary_4_3 hp hα0 hα1 hr

/-- Sharp chain of inequalities
$\pi / \sqrt{2q - 2p} < \hat{\Theta}_{p,q}(r) < \Theta_{p,q}\{\alpha, r\} < \pi / 2$ for $p < -1$,
$1 \le q$, and $0 < \alpha < 1 < r$. -/
theorem corollary_6_12 {p q α r : ℝ}
    (hp : p < -1) (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    Real.pi / Real.sqrt (2 * q - 2 * p) < hatThetaPQ p q r ∧
      hatThetaPQ p q r < periodThetaPQBrace p q α r ∧
      periodThetaPQBrace p q α r < Real.pi / 2 := by
  refine ⟨pi_div_sqrt_lt_hatThetaPQ hp hq hr, ?_,
    periodThetaPQBrace_lt_pi_div_two hp hq hα0 hα1 hr⟩
  rw [← periodThetaPQBrace_zero_eq_hatThetaPQ (zero_lt_one.trans hr).le]
  exact strictMonoOn_periodThetaPQBrace_alpha_Ico hp hq hr ⟨le_rfl, zero_lt_one⟩ ⟨hα0.le, hα1⟩ hα0

/-- Sharp two-sided period bounds
$\pi / \sqrt{2q - 2p} < \Theta_{p,q}(\gamma, E) < \pi / 2$ for $p < -1$, $1 \le q$, and
$(\gamma, E) \in \bar{D}_1$. -/
theorem periodThetaPQ_mem_Ioo {p q γ E : ℝ}
    (hp : p < -1) (hq : 1 ≤ q) (h : (γ, E) ∈ periodDomainBarD1 p q) :
    Real.pi / Real.sqrt (2 * q - 2 * p) < periodThetaPQ p q γ E ∧
      periodThetaPQ p q γ E < Real.pi / 2 := by
  have hp_neg : p < 0 := hp.trans (by norm_num)
  obtain ⟨⟨hα0, hα1, hr⟩, _, _⟩ := alpha_r_mem_periodDomainD2_and_inv hp_neg hq h
  rw [periodThetaPQ_eq_periodThetaPQBrace hp_neg hq h]
  obtain ⟨h1, h2, h3⟩ := corollary_6_12 hp hq hα0 hα1 hr
  exact ⟨h1.trans h2, h3⟩

/-- Sharp lower bounds $\pi / \sqrt{2 - 2p} < \hat{\Theta}_p(r) < \Theta_p\{\alpha, r\}$ for
$p < -1$ and $0 < \alpha < 1 < r$. -/
theorem corollary_4_7 {p α r : ℝ} (hp : p < -1) (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 < r) :
    Real.pi / Real.sqrt (2 - 2 * p) < hatThetaP p r ∧
      hatThetaP p r < periodThetaPBrace p α r := by
  obtain ⟨h1, h2, _⟩ := corollary_6_12 hp le_rfl hα0 hα1 hr
  rw [mul_one, hatThetaPQ_one hp.le hr] at h1
  rw [hatThetaPQ_one hp.le hr, periodThetaPQBrace_one] at h2
  exact ⟨h1, h2⟩

/-- Sharp two-sided period bounds $\pi / \sqrt{2 - 2p} < \Theta_p(\gamma, E) < \pi / 2$ for
$p < -1$ and $(\gamma, E) \in D_1$. -/
theorem periodThetaP_mem_Ioo {p γ E : ℝ} (hp : p < -1) (h : (γ, E) ∈ periodDomainD1 p) :
    Real.pi / Real.sqrt (2 - 2 * p) < periodThetaP p γ E ∧ periodThetaP p γ E < Real.pi / 2 := by
  have hbar : (γ, E) ∈ periodDomainBarD1 p 1 := by rwa [periodDomainBarD1_one]
  obtain ⟨h1, h2⟩ := periodThetaPQ_mem_Ioo hp le_rfl hbar
  rw [mul_one, periodThetaPQ_one] at h1
  rw [periodThetaPQ_one] at h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2405_04301
