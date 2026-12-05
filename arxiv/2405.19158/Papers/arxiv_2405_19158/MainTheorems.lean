module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "On reverse
   Markov-Nikol'skii inequalities for polynomials with restricted zeros", arXiv:2405.19158,
   https://arxiv.org/abs/2405.19158, DOI: https://doi.org/10.1016/j.jat.2024.106097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19158.Defs
public import Papers.arxiv_2405_19158.NikolskiiLemma
public import PaperLib.Analysis.Polynomial.RestrictedZeros.WeightedTuran

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Reverse Markov–Nikol'skii Inequalities (`arXiv:2405.19158v1`)

Formalization of Theorems 1–2, Corollaries 1–2, the $p = 1, q = \infty$ second-derivative
specialization, the mixed-derivative quasi-Turán estimate, the $q = 1$ logarithmic bound, and
intended-domain non-vacuity witnesses from M. A. Komarov, *On reverse Markov-Nikol'skii
inequalities for polynomials with restricted zeros* (`arXiv:2405.19158v1`).

## Main declarations

- `lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass`,
  `lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_ofReal`,
  `weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass`,
  `weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass_ofReal`.
- `weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass`,
  `weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass_ofReal`,
  `weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass`,
  `weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass_ofReal`,
  `lpNorm_second_derivative_one_gt_of_mem_unitIntervalZeroClass`.
- `quasi_turan_lpNorm_ge_of_mem_unitIntervalZeroClass`,
  `lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one`,
  `mul_integral_norm_lt_two_add_seventy_exp_mul_log`,
  `two_add_seventy_exp_mul_log_lt_thirtyFive_exp`,
  `not_two_add_seventy_exp_mul_log_lt_thirty_exp`.

## Source correspondence

- `main.tex` (`arXiv:2405.19158v1`):
  - `\label{Theorem 1}` (`\label{Theorem D+}`, lines 113–119):
    `lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass`, `..._ofReal`.
  - `\label{Theorem 2}` (`\label{Theorem [-1,1]}`, lines 123–133):
    `weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass`, `..._ofReal`.
  - `\label{Cor 1}` (lines 135–139) & `\label{Cor 2}` (lines 149–158):
    `weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass`,
    `weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass`,
    `lpNorm_second_derivative_one_gt_of_mem_unitIntervalZeroClass`.
  - Remarks (lines 209–215, 262–273): `quasi_turan_lpNorm_ge_of_mem_unitIntervalZeroClass`,
    `lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one`,
    `mul_integral_norm_lt_two_add_seventy_exp_mul_log`,
    `two_add_seventy_exp_mul_log_lt_thirtyFive_exp`,
    `not_two_add_seventy_exp_mul_log_lt_thirty_exp`.

## Formalization notes

- `main.tex` (`arXiv:2405.19158v1`, lines 271–272):
  `lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one` proves line 266 unconditionally via
  $2 + 15\pi\ln(\sqrt{n}/A) < 30 e (9 + \ln n)$; the $70 e$ expression at line 272 satisfies
  `< 35 e (9 + \ln n)` (`two_add_seventy_exp_mul_log_lt_thirtyFive_exp`) and exceeds
  `30 e (9 + \ln n)` at $n = 32768$ (`not_two_add_seventy_exp_mul_log_lt_thirty_exp`).
-/

public section

namespace Papers.arxiv_2405_19158

open Polynomial MeasureTheory Asymptotics Filter Real Set
open scoped Polynomial ENNReal Topology

/-! ### Shared $L^q$ Interpolation and Weight Comparison Helpers -/

private lemma one_lt_ofReal {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hq

private lemma rpow_eq_sqrt_rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : x ^ s = (√x) ^ (2 * s) := by
  conv_lhs => rw [show x = (√x) ^ (2 : ℝ) by rw [Real.rpow_two, Real.sq_sqrt hx]]
  rw [← Real.rpow_mul (Real.sqrt_nonneg _)]

private lemma lpNorm_rpow_interp_le {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X]) {r K B W₁ W₂ : ℝ}
    (hr : 1 < r) (hK : 0 < K) (hB : 0 < B) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hint : ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ r ≤
      K * (r / (r - 1)) * (W₂ * (W₁ / B) ^ (r - 1) / (n : ℝ))) :
    (K⁻¹ * (1 - r⁻¹)) ^ r⁻¹ * (n : ℝ) ^ r⁻¹ * B ^ (1 - r⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) (ENNReal.ofReal r)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      W₁ ^ (1 - r⁻¹) * W₂ ^ r⁻¹ := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr; have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have h1r_pos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let C : ℝ := (K⁻¹ * (1 - r⁻¹)) ^ r⁻¹ * (n : ℝ) ^ r⁻¹ * B ^ (1 - r⁻¹)
  have hC_pos : 0 < C := by positivity
  have hnum_nn : 0 ≤ W₁ ^ (1 - r⁻¹) * W₂ ^ r⁻¹ := by positivity
  have halg : K * (r / (r - 1)) * (W₂ * (W₁ / B) ^ (r - 1) / (n : ℝ)) =
      (W₁ ^ (1 - r⁻¹) * W₂ ^ r⁻¹ / C) ^ r := by
    have hK1_nn : 0 ≤ K⁻¹ * (1 - r⁻¹) := by positivity
    rw [Real.div_rpow hnum_nn hC_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hW₁ _) (Real.rpow_nonneg hW₂ _),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hK1_nn _) (Real.rpow_nonneg hn_pos.le _))
        (Real.rpow_nonneg hB.le _),
      Real.mul_rpow (Real.rpow_nonneg hK1_nn _) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hK1_nn, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hW₁, ← Real.rpow_mul hW₂, inv_mul_cancel₀ hr0.ne', Real.rpow_one,
      Real.rpow_one, Real.rpow_one, Real.div_rpow hW₁ hB.le,
      show (1 - r⁻¹) * r = r - 1 by field_simp [hr0.ne'],
      show r / (r - 1) = (1 - r⁻¹)⁻¹ by field_simp [hr0.ne', hr1_pos.ne']]
    field_simp [hK.ne', h1r_pos.ne', hB.ne', hn_pos.ne']
  rw [halg] at hint
  have hrpow := Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint
    (inv_pos.mpr hr0).le
  rw [← Real.rpow_mul (div_nonneg hnum_nn hC_pos.le), mul_inv_cancel₀ hr0.ne',
    Real.rpow_one, le_div_iff₀' hC_pos, inv_eq_one_div r,
    ← lpNorm_restrict_Icc_ofReal_eq hr0 (by fun_prop)] at hrpow
  simpa only [← inv_eq_one_div r] using hrpow

private lemma unitInterval_lpNorm_interp {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) {q : ℝ≥0∞} (hq_gt : 1 < q) (hq_top : q ≠ ⊤)
    {B W₁ W₂ : ℝ} (hB : 0 < B) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hM_le : lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      W₁ / B)
    (hW₂_ge : lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤ W₂) :
    nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ * B ^ (1 - q.toReal⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      W₁ ^ (1 - q.toReal⁻¹) * W₂ ^ q.toReal⁻¹ := by
  have hr1 : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
  set r : ℝ := q.toReal
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
  have h1r_pos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (n : ℝ) * (2⁻¹ * (1 - r⁻¹)) := by positivity
  have hlem := mul_integral_norm_rpow_le_of_mem_unitIntervalZeroClass hn hP hr1
  have hint : ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ r ≤
      2 * (r / (r - 1)) * (W₂ * (W₁ / B) ^ (r - 1) / (n : ℝ)) := by
    have hnum := mul_le_mul hW₂_ge (Real.rpow_le_rpow lpNorm_nonneg hM_le hr1_pos.le)
      (Real.rpow_nonneg lpNorm_nonneg _) hW₂
    have hdiv := div_le_div_of_nonneg_right (hlem.trans hnum) hc_pos.le
    rw [mul_assoc (n : ℝ), mul_div_cancel_left₀ _ hc_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_; field_simp [hn_pos.ne', hr0.ne', hr1_pos.ne', h1r_pos.ne']
  have hinterp := lpNorm_rpow_interp_le hn P hr1 zero_lt_two hB hW₁ hW₂ hint
  have hnik : (2⁻¹ * (1 - r⁻¹)) ^ r⁻¹ = nikolskiiConst (ENNReal.ofReal r) := by
    rw [nikolskiiConst_ofReal hr0.le, Real.mul_rpow (by norm_num) h1r_pos.le,
      ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two, neg_one_mul]
  rwa [hnik, ENNReal.ofReal_toReal hq_top] at hinterp

private lemma lpNorm_restrict_Icc_top_le_of_pointwise {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : ℝ → E} {g : ℝ → F} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm g ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hf, lpNorm_restrict_Icc_top_eq_sSup hab hg]
  refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hpt x hx).trans (le_csSup (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
    ⟨x, hx, rfl⟩)

private lemma lpNorm_derivative_mul_one_sub_sq_le_sqrt (P : ℂ[X]) :
    lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  refine lpNorm_restrict_Icc_top_le_of_pointwise (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h1x),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x]))
    (norm_nonneg _)

private lemma lpNorm_derivative_mul_sqrt_le_top (P : ℂ[X]) :
    lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  refine lpNorm_restrict_Icc_top_le_of_pointwise (by fun_prop) (by fun_prop) fun x _ ↦ ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x]))
    (norm_nonneg _)).trans_eq (mul_one _)

private lemma lpNorm_derivative_mul_one_sub_sq_le_top (P : ℂ[X]) :
    lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  (lpNorm_derivative_mul_one_sub_sq_le_sqrt P).trans (lpNorm_derivative_mul_sqrt_le_top P)

private lemma weighted_prod_le_of_le {W₁ W₂ B : ℝ} (hW₁_nn : 0 ≤ W₁) (hW₂_nn : 0 ≤ W₂)
    (h1 : W₁ ≤ B) (h2 : W₂ ≤ B) {q : ℝ≥0∞} (hq : 1 < q) :
    W₁ ^ (1 - q.toReal⁻¹) * W₂ ^ q.toReal⁻¹ ≤ B := by
  obtain ⟨_, hinv_lt⟩ := inv_toReal_nonneg_and_lt_one hq
  rcases eq_or_lt_of_le (le_trans hW₁_nn h1) with rfl | hB_pos
  · simp [le_antisymm h1 hW₁_nn, Real.zero_rpow (sub_pos.mpr hinv_lt).ne']
  · exact (mul_le_mul (Real.rpow_le_rpow hW₁_nn h1 (sub_nonneg.mpr hinv_lt.le))
      (Real.rpow_le_rpow hW₂_nn h2 (by positivity)) (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hB_pos, sub_add_cancel, Real.rpow_one])

/-! ### Theorem 1 (`main.tex` eq. (7), $\Pi_n(D^+)$) -/

/-- **Komarov's Reverse Markov–Nikol'skii Inequality on $\Pi_n(D^+)$**: for every $n \ge 1$,
$P \in \Pi_n(D^+)$, and $1 < q \le \infty$,
$\|P'\|_{L^\infty[-1, 1]} > 6^{1/q}(1 - q^{-1})^{1/q}(A\sqrt{n})^{1 + 1/q}\|P\|_{L^q[-1, 1]}$,
where $A = \frac{2}{3\sqrt{210 e}}$. -/
theorem lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) {q : ℝ≥0∞} (hq : 1 < q) :
    6 ^ q.toReal⁻¹ * (1 - q.toReal⁻¹) ^ q.toReal⁻¹ *
        (komarovHalfDiskConst * √(n : ℝ)) ^ (1 + q.toReal⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, sub_zero, Real.rpow_one, add_zero,
      one_mul]
    exact Polynomial.lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass hn hP
  · have hr1 : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq
    set r : ℝ := q.toReal
    have hr0 : 0 < r := lt_trans zero_lt_one hr1
    have h1r_pos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
    have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
    have hPq_pos : 0 < lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      lpNorm_eval_Icc_pos (by norm_num) (lt_trans zero_lt_one hq).ne' hP0
    let M : ℝ := lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
    let W : ℝ := lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1))
    let B : ℝ := komarovHalfDiskConst * √(n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : 0 < M := lpNorm_eval_Icc_pos (by norm_num) ENNReal.top_ne_zero hP0
    have hB_pos : 0 < B := mul_pos komarovHalfDiskConst_pos (Real.sqrt_pos.mpr hn_pos)
    have hBM_lt : B * M < W :=
      Polynomial.lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass hn hP
    have hW_pos : 0 < W := lt_trans (mul_pos hB_pos hM_pos) hBM_lt
    have hint : ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ r ≤
        70 * Real.exp 1 * (r / (r - 1)) * (W * M ^ (r - 1) / (n : ℝ)) :=
      integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_rescaled hn hP hr1
    rw [← show W / (W / M) = M by field_simp [hW_pos.ne', hM_pos.ne']] at hint
    have hinterp := lpNorm_rpow_interp_le hn P hr1 (by positivity : 0 < 70 * Real.exp 1)
      (div_pos hW_pos hM_pos) hW_pos.le hW_pos.le hint
    rw [ENNReal.ofReal_toReal hq_top,
      ← Real.rpow_add hW_pos, sub_add_cancel, Real.rpow_one] at hinterp
    have hK_lt : 6 * komarovHalfDiskConst ^ 2 < (70 * Real.exp 1)⁻¹ := by
      have h70e := seventy_exp_lt_one_div_six_komarovHalfDiskConst_sq; rw [one_div] at h70e
      exact (lt_inv_comm₀ (by positivity : (0 : ℝ) < 70 * Real.exp 1)
        (mul_pos (by norm_num) (sq_pos_of_pos komarovHalfDiskConst_pos))).mp h70e
    have hlhs_eq : 6 ^ r⁻¹ * (1 - r⁻¹) ^ r⁻¹ * B ^ (1 + r⁻¹) =
        (6 * komarovHalfDiskConst ^ 2 * (1 - r⁻¹)) ^ r⁻¹ * (n : ℝ) ^ r⁻¹ * B ^ (1 - r⁻¹) := by
      have h6A_nn : 0 ≤ 6 * komarovHalfDiskConst ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      rw [Real.mul_rpow h6A_nn h1r_pos.le, Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_two komarovHalfDiskConst, ← Real.rpow_mul komarovHalfDiskConst_pos.le,
        rpow_eq_sqrt_rpow_two_mul hn_pos.le,
        Real.mul_rpow komarovHalfDiskConst_pos.le (Real.sqrt_nonneg _),
        Real.mul_rpow komarovHalfDiskConst_pos.le (Real.sqrt_nonneg _),
        show komarovHalfDiskConst ^ (1 + r⁻¹) = komarovHalfDiskConst ^ ((2 : ℝ) * r⁻¹) *
          komarovHalfDiskConst ^ (1 - r⁻¹) by
          rw [← Real.rpow_add komarovHalfDiskConst_pos]; congr 1; ring,
        show (√(n : ℝ)) ^ (1 + r⁻¹) = (√(n : ℝ)) ^ (2 * r⁻¹) * (√(n : ℝ)) ^ (1 - r⁻¹) by
          rw [← Real.rpow_add (Real.sqrt_pos.mpr hn_pos)]; congr 1; ring]; ring
    have hconst_lt : 6 ^ r⁻¹ * (1 - r⁻¹) ^ r⁻¹ * B ^ (1 + r⁻¹) <
        ((70 * Real.exp 1)⁻¹ * (1 - r⁻¹)) ^ r⁻¹ * (n : ℝ) ^ r⁻¹ * (W / M) ^ (1 - r⁻¹) := by
      rw [hlhs_eq]
      exact mul_lt_mul'' (mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow (by positivity) (mul_lt_mul_of_pos_right hK_lt h1r_pos)
          (inv_pos.mpr hr0)) (Real.rpow_pos_of_pos hn_pos _))
        (Real.rpow_lt_rpow hB_pos.le ((lt_div_iff₀ hM_pos).mpr hBM_lt) h1r_pos)
        (by positivity) (by positivity)
    exact (mul_lt_mul_of_pos_right hconst_lt hPq_pos).trans_le hinterp

/-- Finite-exponent reverse Markov–Nikol'skii inequality on $\Pi_n(D^+)$ for real $q > 1$. -/
theorem lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_ofReal {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ upperHalfDiskZeroClass n) {q : ℝ} (hq : 1 < q) :
    6 ^ (1 / q) * (1 - q⁻¹) ^ (1 / q) * (komarovHalfDiskConst * √(n : ℝ)) ^ (1 + 1 / q) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have h := lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass hn hP (one_lt_ofReal hq)
  rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hq).le] at h; simpa only [one_div] using h

/-! ### Theorem 2 (`main.tex` eq. (8), $\Pi_n$) -/

/-- **Komarov's Weighted Reverse Markov–Nikol'skii Inequality on $\Pi_n$**: for every $n \ge 1$,
$P \in \Pi_n$, and $1 < q \le \infty$,
$c_q\,n^{1/q}\,\{A_\infty(n)\}^{1 - 1/q}\,\|P\|_{L^q[-1, 1]} \le
 \|P'(x)\sqrt{1 - x^2}\|_{L^\infty[-1, 1]}^{1 - 1/q}\,
 \|P'(x)(1 - x^2)\|_{L^\infty[-1, 1]}^{1/q}$. -/
theorem weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) {q : ℝ≥0∞} (hq : 1 < q) :
    nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ * (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      (lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ (1 - q.toReal⁻¹) *
        (lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ q.toReal⁻¹ := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp only [nikolskiiConst_top, ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul,
      sub_zero, Real.rpow_one, mul_one]
    exact Polynomial.babenkoPichugov_weighted_lpNorm_top_ge hn hP
  · have hA_pos : 0 < babenkoPichugovConst n := babenkoPichugovConst_pos hn
    exact unitInterval_lpNorm_interp hn hP hq hq_top hA_pos lpNorm_nonneg lpNorm_nonneg
      ((le_div_iff₀' hA_pos).mpr (Polynomial.babenkoPichugov_weighted_lpNorm_top_ge hn hP))
      le_rfl

/-- Finite-exponent weighted reverse Markov–Nikol'skii inequality on $\Pi_n$ for real $q > 1$. -/
theorem weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass_ofReal {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) {q : ℝ} (hq : 1 < q) :
    nikolskiiConst (ENNReal.ofReal q) * (n : ℝ) ^ (1 / q) *
        (babenkoPichugovConst n) ^ (1 - q⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      (lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ (1 - q⁻¹) *
        (lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ (1 / q) := by
  have h := weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass hn hP (one_lt_ofReal hq)
  rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hq).le] at h
  simpa only [one_div] using h

/-! ### Corollary 1 (`main.tex` lines 135–139) -/

/-- **Komarov's Exponential-Constant Weighted Reverse Markov–Nikol'skii Inequality on $\Pi_n$**:
for every $n \ge 1$, $P \in \Pi_n$, and $1 < q \le \infty$,
$\|P'(x)\sqrt{1 - x^2}\|_{L^\infty[-1, 1]} >
 c_q\,(\sqrt{2e})^{-1 + 1/q}\,(\sqrt{n})^{1 + 1/q}\,\|P\|_{L^q[-1, 1]}$. -/
theorem weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) {q : ℝ≥0∞} (hq : 1 < q) :
    nikolskiiConst q * (√(2 * Real.exp 1)) ^ (-1 + q.toReal⁻¹) *
        (√(n : ℝ)) ^ (1 + q.toReal⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
  obtain ⟨_, hinv_lt⟩ := inv_toReal_nonneg_and_lt_one hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    lpNorm_eval_Icc_pos (by norm_num) (lt_trans zero_lt_one hq).ne' hP0
  have hrhs_le := weighted_prod_le_of_le lpNorm_nonneg lpNorm_nonneg le_rfl
    (lpNorm_derivative_mul_one_sub_sq_le_sqrt P) hq
  have hconst_lt :
      nikolskiiConst q * (√(2 * Real.exp 1)) ^ (-1 + q.toReal⁻¹) * (√(n : ℝ)) ^ (1 + q.toReal⁻¹) <
        nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ * (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) := by
    have hrpow_lt := Real.rpow_lt_rpow (by positivity)
      (Polynomial.sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst hn) (sub_pos.mpr hinv_lt)
    have hid : (√(2 * Real.exp 1)) ^ (-1 + q.toReal⁻¹) * (√(n : ℝ)) ^ (1 + q.toReal⁻¹) =
        (n : ℝ) ^ q.toReal⁻¹ * (√(n : ℝ) / √(2 * Real.exp 1)) ^ (1 - q.toReal⁻¹) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
        Real.inv_rpow (Real.sqrt_nonneg _), ← Real.rpow_neg (Real.sqrt_nonneg _),
        rpow_eq_sqrt_rpow_two_mul hn_pos.le,
        ← mul_assoc, ← Real.rpow_add (Real.sqrt_pos.mpr hn_pos),
        show 2 * q.toReal⁻¹ + (1 - q.toReal⁻¹) = 1 + q.toReal⁻¹ by ring,
        show -(1 - q.toReal⁻¹) = -1 + q.toReal⁻¹ by ring, mul_comm]
    rw [mul_assoc (nikolskiiConst q), hid, ← mul_assoc]
    have hpref_pos : 0 < nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ :=
      mul_pos (nikolskiiConst_pos hq) (Real.rpow_pos_of_pos hn_pos _)
    nlinarith
  exact (mul_lt_mul_of_pos_right hconst_lt hP_pos).trans_le
    ((weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass hn hP hq).trans hrhs_le)

/-- Finite-exponent Chebyshev-weighted reverse Markov–Nikol'skii inequality on $\Pi_n$ for real
$q > 1$. -/
theorem weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass_ofReal {n : ℕ}
    (hn : 1 ≤ n) {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) {q : ℝ} (hq : 1 < q) :
    nikolskiiConst (ENNReal.ofReal q) * (√(2 * Real.exp 1)) ^ (-1 + 1 / q) *
        (√(n : ℝ)) ^ (1 + 1 / q) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have h := weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass hn hP
    (one_lt_ofReal hq)
  rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hq).le] at h
  simpa only [one_div] using h

/-! ### Corollary 2 (`main.tex` lines 149–158, Second Derivative) -/

/-- **Komarov's Second-Derivative Reverse Markov–Nikol'skii Inequality on $\Pi_n$**: for every
$n \ge 2$, $P \in \Pi_n$, $1 \le p \le \infty$, and $1 < q \le \infty$,
$\|P''(x)(1 - x^2)^{(1 - p^{-1})/2}\|_{L^p[-1, 1]} \ge C_{p,q}(n)\,\|P\|_{L^q[-1, 1]}$. -/
theorem weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) :
    secondDerivConst p q n *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.derivative.eval (x : ℂ)‖ *
          (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have htyr := Polynomial.tyrygin_weighted_lpNorm_ge hp (by omega : 1 ≤ n - 1)
    (Polynomial.derivative_mem_unitIntervalZeroClass hn hP)
  have hthm2 := weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass (by omega) hP hq
  have hW_prod_le := weighted_prod_le_of_le lpNorm_nonneg lpNorm_nonneg
    (lpNorm_derivative_mul_sqrt_le_top P) (lpNorm_derivative_mul_one_sub_sq_le_top P) hq
  have hBp_pos : 0 < tyryginConst p (n - 1) := tyryginConst_pos hp (by omega)
  rw [secondDerivConst_def, mul_right_comm _ (tyryginConst p (n - 1)),
    mul_comm _ (tyryginConst p (n - 1))]
  exact (mul_le_mul_of_nonneg_left (hthm2.trans hW_prod_le) hBp_pos.le).trans htyr

/-- Finite-exponent weighted second-derivative reverse Markov–Nikol'skii inequality on $\Pi_n$ for
real $p \ge 1$ and $q > 1$. -/
theorem weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass_ofReal {p q : ℝ}
    (hp : 1 ≤ p) (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) :
    secondDerivConst (ENNReal.ofReal p) (ENNReal.ofReal q) n *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) (ENNReal.ofReal q)
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.derivative.eval (x : ℂ)‖ *
          (1 - x ^ 2) ^ ((p - 1) / (2 * p))) (ENNReal.ofReal p)
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_le_ofReal_iff hp0.le).mpr hp
  have h := weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass
    hp_enn (one_lt_ofReal hq) hn hP
  rwa [show (1 - (ENNReal.ofReal p).toReal⁻¹) / 2 = (p - 1) / (2 * p) by
    rw [ENNReal.toReal_ofReal hp0.le]; field_simp [hp0.ne']] at h

/-- Second-derivative $L^1$–$L^\infty$ inequality on $\Pi_n$: for every $n \ge 2$ and $P \in \Pi_n$,
$\|P''\|_{L^1[-1, 1]} > (\sqrt{n}/\sqrt{2e})\|P\|_{L^\infty[-1, 1]}$. -/
theorem lpNorm_second_derivative_one_gt_of_mem_unitIntervalZeroClass {n : ℕ} (hn : 2 ≤ n)
    {P : ℂ[X]} (hP : P ∈ unitIntervalZeroClass n) :
    (√(n : ℝ) / √(2 * Real.exp 1)) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.derivative.eval (x : ℂ)) 1
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hM_pos : 0 < lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    lpNorm_eval_Icc_pos (by norm_num) ENNReal.top_ne_zero (ne_zero_of_mem_restrictedZeroClass hP)
  have hcor2 := weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass
    (le_rfl : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_lt_top hn hP
  rw [secondDerivConst_one_top hn] at hcor2
  have hrhs_eq : lpNorm (fun x : ℝ ↦ ‖P.derivative.derivative.eval (x : ℂ)‖ *
      (1 - x ^ 2) ^ ((1 - (1 : ℝ≥0∞).toReal⁻¹) / 2)) 1 (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      lpNorm (fun x : ℝ ↦ P.derivative.derivative.eval (x : ℂ)) 1
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    simp only [ENNReal.toReal_one, inv_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    exact lpNorm_norm (by fun_prop) 1
  rw [hrhs_eq] at hcor2
  exact (mul_lt_mul_of_pos_right (sqrt_div_sqrt_two_exp_lt_babenkoPichugovConst (by omega))
    hM_pos).trans_le hcor2

/-! ### Remark 1 (`main.tex` lines 209–215, "Quasi" Turán Estimate) -/

/-- **Mixed-Derivative Quasi-Turán Estimate on $\Pi_n$**: for every $n \ge 1$, $P \in \Pi_n$,
$1 \le p \le \infty$, and $1 < q \le \infty$,
$c_q\,n^{1/q}\,\{A_p(n)\}^{1 - 1/q}\,\|P\|_{L^q[-1, 1]} \le
 \|P'\|_{L^\infty[-1, 1]}^{1/q}\,\|P'\|_{L^p[-1, 1]}^{1 - 1/q}$. -/
theorem quasi_turan_lpNorm_ge_of_mem_unitIntervalZeroClass {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 < q) :
    nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ * (tyryginConst p n) ^ (1 - q.toReal⁻¹) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) q (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      (lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ q.toReal⁻¹ *
        (lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) p
          (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ (1 - q.toReal⁻¹) := by
  have hp_exp_nn : 0 ≤ (1 - p.toReal⁻¹) / 2 := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · norm_num
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      linarith [inv_le_one_of_one_le₀ hp1]
  have hmemD : MemLp (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) p
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    memLp_restrict_Icc_of_continuousOn (by fun_prop) p
  have htyr_unweighted : tyryginConst p n *
      lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) p (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have hmono : eLpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ *
        (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        eLpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) p
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
      rw [← eLpNorm_norm (fun x : ℝ ↦ P.derivative.eval (x : ℂ))]
      · refine eLpNorm_mono_ae (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg h1x _)), norm_norm]
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_one h1x (by nlinarith [sq_nonneg x]) hp_exp_nn)
          (norm_nonneg _)).trans_eq (mul_one _)
      · exact hmemD.aestronglyMeasurable
    exact (Polynomial.tyrygin_weighted_lpNorm_ge hp hn hP).trans
      (ENNReal.toReal_mono hmemD.eLpNorm_lt_top.ne hmono)
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simpa only [nikolskiiConst_top, ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul,
      sub_zero, Real.rpow_one] using htyr_unweighted
  · have hA_pos : 0 < tyryginConst p n := tyryginConst_pos hp hn
    have h := unitInterval_lpNorm_interp hn hP hq hq_top hA_pos lpNorm_nonneg lpNorm_nonneg
      ((le_div_iff₀' hA_pos).mpr htyr_unweighted) (lpNorm_derivative_mul_one_sub_sq_le_top P)
    rwa [mul_comm (_ ^ (1 - q.toReal⁻¹)) (_ ^ q.toReal⁻¹)] at h

/-! ### Remark 2 (`main.tex` lines 262–273, $q = 1$ Logarithmic Bound) -/

private lemma exp_nat_eq_pow (k : ℕ) : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Real.exp_add, ih, pow_succ]

private lemma log_sqrt_div_komarovHalfDiskConst {x : ℝ} (hx : 0 < x) :
    Real.log (√x / komarovHalfDiskConst) =
      (1 / 2 : ℝ) * Real.log x + Real.log (1 / komarovHalfDiskConst) := by
  rw [div_eq_mul_inv, Real.log_mul (Real.sqrt_pos.mpr hx).ne'
    (inv_ne_zero komarovHalfDiskConst_pos.ne'), Real.sqrt_eq_rpow,
    Real.log_rpow hx, inv_eq_one_div]

private lemma one_lt_sqrt_div_komarovHalfDiskConst {n : ℕ} (hn : 1 ≤ n) :
    1 < √(n : ℝ) / komarovHalfDiskConst := by
  have hsqrt_n : 1 ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hsqrt_e : (2 : ℝ) < √(210 * Real.exp 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith [Real.exp_one_gt_d9])
  have hA_lt_one : komarovHalfDiskConst < 1 := by
    rw [komarovHalfDiskConst_def, div_lt_one (by positivity)]; linarith
  rw [one_lt_div komarovHalfDiskConst_pos]; linarith

private lemma log_inv_komarovHalfDiskConst_bounds :
    (7 / 2 : ℝ) < Real.log (1 / komarovHalfDiskConst) ∧
      Real.log (1 / komarovHalfDiskConst) < 4 := by
  have hinv_eq : 1 / komarovHalfDiskConst = (3 / 2 : ℝ) * √(210 * Real.exp 1) := by
    rw [komarovHalfDiskConst_def]; field_simp
  have hsqrt_lo : (23 : ℝ) < √(210 * Real.exp 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith [Real.exp_one_gt_d9])
  have hsqrt_hi : √(210 * Real.exp 1) < 24 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith [Real.exp_one_lt_d9]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  have hexp_35 : Real.exp (7 / 2 : ℝ) < 1 / komarovHalfDiskConst := by
    rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.exp_add,
      exp_nat_eq_pow, hinv_eq]
    have he3 : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_4 : 1 / komarovHalfDiskConst < Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, exp_nat_eq_pow, hinv_eq]
    have he4 : (271 / 100 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by positivity) (by norm_num)
    nlinarith
  exact ⟨(Real.log_exp (7 / 2 : ℝ)) ▸ Real.log_lt_log (Real.exp_pos _) hexp_35,
    (Real.log_exp 4) ▸ Real.log_lt_log (one_div_pos.mpr komarovHalfDiskConst_pos) hexp_4⟩

private lemma intervalIntegrable_superlevelMeasure (n : ℕ) (Q : ℂ[X]) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (superlevelMeasure n Q) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (C := (2 : ℝ)) (by simp [Real.volume_Ioc])).mono'
    (antitone_superlevelMeasure n Q).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ _
  rw [Real.norm_eq_abs, abs_of_nonneg (superlevelMeasure_nonneg n Q δ)]
  exact superlevelMeasure_le_two n Q δ

private lemma mul_integral_norm_lt_two_add_mul_log {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ upperHalfDiskZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      = 1)
    {K : ℝ} (hK_pos : 0 < K)
    (hh : ∀ δ : ℝ, 0 < δ → superlevelMeasure n Q δ < K / δ) :
    (n : ℝ) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ <
      2 + K * Real.log (√(n : ℝ) / komarovHalfDiskConst) := by
  let M : ℝ := lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let T : ℝ := (n : ℝ) * M
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := lpNorm_eval_Icc_pos (by norm_num) ENNReal.top_ne_zero
    (ne_zero_of_mem_restrictedZeroClass hQ)
  have hBM : komarovHalfDiskConst * √(n : ℝ) * M < 1 := by
    simpa [M, hQ'] using Polynomial.lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass hn hQ
  have hT_lt : T < √(n : ℝ) / komarovHalfDiskConst := by
    have hB_pos : 0 < komarovHalfDiskConst * √(n : ℝ) :=
      mul_pos komarovHalfDiskConst_pos (Real.sqrt_pos.mpr hn_pos)
    have hM_lt : M < (komarovHalfDiskConst * √(n : ℝ))⁻¹ := by
      rw [lt_inv_comm₀ hM_pos hB_pos, ← one_div]; exact (lt_div_iff₀ hM_pos).mpr hBM
    refine (mul_lt_mul_of_pos_left hM_lt hn_pos).trans_eq ?_
    conv_lhs => lhs; rw [← Real.mul_self_sqrt hn_pos.le]
    field_simp [komarovHalfDiskConst_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rcases le_or_gt T 1 with hT_le | hT_gt
  · have hsmall := integral_norm_rpow_le_of_mul_lpNorm_top_le_one le_rfl hn Q hT_le
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at hsmall
    have hint_le := (mul_le_mul_of_nonneg_left hsmall hn_pos.le).trans_eq
      (mul_div_cancel₀ _ hn_pos.ne')
    have hlog_pos := Real.log_pos (one_lt_sqrt_div_komarovHalfDiskConst hn)
    nlinarith
  · have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt
    have hsplit := integral_scaled_norm_rpow_le_two_add n Q le_rfl hT_gt.le
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul,
      MeasureTheory.integral_const_mul] at hsplit
    let c : ℝ := superlevelMeasure n Q 1
    have hc_nn : 0 ≤ c := superlevelMeasure_nonneg n Q 1
    have hc_lt_K : c < K := by simpa [c] using hh 1 zero_lt_one
    let b : ℝ := if c = 0 then T else min T ((1 + K / c) / 2)
    have hb_gt_one : 1 < b := by
      dsimp only [b]; split_ifs with hc0; · exact hT_gt
      · exact lt_min hT_gt
          (by linarith [(one_lt_div (lt_of_le_of_ne hc_nn (Ne.symm hc0))).mpr hc_lt_K])
    have hb_pos : 0 < b := lt_trans zero_lt_one hb_gt_one
    have hb_le_T : b ≤ T := by
      dsimp only [b]; split_ifs with hc0; · exact le_rfl
      · exact min_le_left _ _
    have hint_inv {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
        IntervalIntegrable (fun δ : ℝ ↦ K * δ⁻¹) volume u v :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun δ hδ ↦ by
        rw [Set.uIcc_of_le huv] at hδ; dsimp only [id]; linarith [hδ.1])).intervalIntegrable
    have h1b_lt : ∫ δ in (1 : ℝ)..b, superlevelMeasure n Q δ < ∫ δ in (1 : ℝ)..b, K * δ⁻¹ := by
      have hl_le := (intervalIntegral.integral_mono_on hb_gt_one.le
        (intervalIntegrable_superlevelMeasure n Q hb_gt_one.le)
        (continuous_const.intervalIntegrable _ _) fun _ hδ ↦ antitone_superlevelMeasure n Q hδ.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hl_le
      have hr_ge := intervalIntegral.integral_mono_on hb_gt_one.le
        (continuous_const.intervalIntegrable _ _) (hint_inv zero_lt_one hb_gt_one.le)
        fun δ hδ ↦ mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ hb_pos (lt_of_lt_of_le zero_lt_one hδ.1)).mpr hδ.2) hK_pos.le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hr_ge
      have hc_lt_kb : c < K * b⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hb_pos]; dsimp only [b]; split_ifs with hc0
        · rw [hc0, zero_mul]; exact hK_pos
        · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
          have hb_lt : min T ((1 + K / c) / 2) < K / c :=
            (min_le_right _ _).trans_lt (by linarith [(one_lt_div hc_pos).mpr hc_lt_K])
          rw [lt_div_iff₀ hc_pos] at hb_lt; linarith
      nlinarith [sub_pos.mpr hb_gt_one]
    have hbT_le : ∫ δ in b..T, superlevelMeasure n Q δ ≤ ∫ δ in b..T, K * δ⁻¹ :=
      intervalIntegral.integral_mono_on hb_le_T
        (intervalIntegrable_superlevelMeasure n Q hb_le_T) (hint_inv hb_pos hb_le_T) fun δ hδ ↦
        (div_eq_mul_inv K δ) ▸ (hh δ (lt_of_lt_of_le hb_pos hδ.1)).le
    have hlogT : ∫ δ in (1 : ℝ)..T, K * δ⁻¹ = K * Real.log T := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hT_pos, div_one]
    have htot_lt : ∫ δ in (1 : ℝ)..T, superlevelMeasure n Q δ < K * Real.log T := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_superlevelMeasure n Q hb_gt_one.le)
        (intervalIntegrable_superlevelMeasure n Q hb_le_T), ← hlogT,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_inv zero_lt_one hb_gt_one.le) (hint_inv hb_pos hb_le_T)]
      linarith
    have hlog_lt : Real.log T < Real.log (√(n : ℝ) / komarovHalfDiskConst) :=
      Real.log_lt_log hT_pos hT_lt
    nlinarith

/-- Intermediate logarithmic integral bound for normalized polynomials on $\Pi_n(D^+)$: for every
$n \ge 1$ and $Q \in \Pi_n(D^+)$ with $\|Q'\|_{L^\infty[-1, 1]} = 1$,
$n\int_{-1}^1 \|Q(x)\|\,dx < 2 + 70 e \ln(\sqrt{n}/A)$. -/
theorem mul_integral_norm_lt_two_add_seventy_exp_mul_log {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ upperHalfDiskZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      = 1) :
    (n : ℝ) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ <
      2 + 70 * Real.exp 1 * Real.log (√(n : ℝ) / komarovHalfDiskConst) :=
  mul_integral_norm_lt_two_add_mul_log hn hQ hQ' (by positivity) fun _ hδ ↦
    superlevelMeasure_lt_seventy_exp_div hn hQ hQ'.le hδ

private lemma lpNorm_const_mul_restrict_Icc_top {c : ℂ} (hc : 0 < ‖c‖) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    lpNorm (fun x : ℝ ↦ c * f x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      ‖c‖ * lpNorm f ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcf : ContinuousOn (fun x : ℝ ↦ c * f x) (Set.Icc (-1 : ℝ) 1) := continuousOn_const.mul hf
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hcf, lpNorm_restrict_Icc_top_eq_sSup hab hf]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨x, hx, rfl⟩) hc.le
  · rw [← le_div_iff₀' hc]
    refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [le_div_iff₀' hc, ← norm_mul]
    exact le_csSup (isCompact_Icc.image_of_continuousOn hcf.norm).bddAbove ⟨x, hx, rfl⟩

/-- Unconditional $q = 1$ reverse Markov–Nikol'skii inequality on $\Pi_n(D^+)$: for every
$n \ge 1$ and $P \in \Pi_n(D^+)$,
$\|P'\|_{L^\infty[-1, 1]} > (30 e)^{-1}\,\frac{n}{9 + \ln n}\,\|P\|_{L^1[-1, 1]}$. -/
theorem lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ upperHalfDiskZeroClass n) :
    (30 * Real.exp 1)⁻¹ * ((n : ℝ) / (9 + Real.log (n : ℝ))) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) 1 (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hdeg : 1 ≤ P.degree := by rw [hP.1]; exact_mod_cast hn
  let W : ℝ := lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
    (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hW_pos : 0 < W := by
    have h1 := Polynomial.lpNorm_derivative_mul_one_sub_sq_rpow_pos (P := P)
      ENNReal.top_ne_zero le_rfl hdeg
    have h2 : W = lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (P.derivative.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        ⊤).symm
    rw [h2]; simpa using h1
  let Q : ℂ[X] := C ((W⁻¹ : ℝ) : ℂ) * P
  have hQ_mem : Q ∈ upperHalfDiskZeroClass n :=
    Polynomial.C_mul_mem_upperHalfDiskZeroClass
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hW_pos.ne')) hP
  have hnorm_c : ‖((W⁻¹ : ℝ) : ℂ)‖ = W⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW_pos)]
  have hQ'_norm : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = 1 := by
    have h := lpNorm_const_mul_restrict_Icc_top (by rw [hnorm_c]; exact inv_pos.mpr hW_pos)
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1))
    simp only [Q, derivative_C_mul, eval_mul, eval_C]
    rw [h, hnorm_c, inv_mul_cancel₀ hW_pos.ne']
  have hpi_int := mul_integral_norm_lt_two_add_mul_log hn hQ_mem hQ'_norm (by positivity)
    fun _ hδ ↦ superlevelMeasure_lt_fifteen_pi_div hn hQ_mem hQ'_norm.le hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hscalar_lt : 2 + 15 * Real.pi * Real.log (√(n : ℝ) / komarovHalfDiskConst) <
      30 * Real.exp 1 * (9 + Real.log (n : ℝ)) := by
    have hlog_hi := log_inv_komarovHalfDiskConst_bounds.2
    have hpi_hi := Real.pi_lt_d4
    have he_lo := Real.exp_one_gt_d9
    have hdiff_nn : 0 ≤ (30 * Real.exp 1 - (15 / 2 : ℝ) * Real.pi) * Real.log (n : ℝ) :=
      mul_nonneg (by linarith) hlog_n_nn
    have hprod_lt : 15 * Real.pi * Real.log (1 / komarovHalfDiskConst) < 15 * 3.1416 * 4 := by
      nlinarith [Real.pi_pos]
    rw [log_sqrt_div_komarovHalfDiskConst hn_pos]; linarith
  have hQ_scale : ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ =
      W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    simp only [Q, eval_mul, eval_C, norm_mul, hnorm_c]
  have hQ_int_lt := hpi_int.trans hscalar_lt
  rw [hQ_scale] at hQ_int_lt
  rw [lpNorm_restrict_Icc_one_eq
    (by fun_prop : ContinuousOn (fun x : ℝ ↦ P.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1))]
  have hmul_W := mul_lt_mul_of_pos_left hQ_int_lt hW_pos
  rw [show W * ((n : ℝ) * (W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖)) =
      (n : ℝ) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ by field_simp [hW_pos.ne']] at hmul_W
  have hdiv1 :=
    (div_lt_iff₀ (by positivity : 0 < 30 * Real.exp 1 * (9 + Real.log (n : ℝ)))).mpr hmul_W
  convert hdiv1 using 1
  field_simp [(by positivity : (30 * Real.exp 1 : ℝ) ≠ 0), (by linarith : 9 + Real.log (n : ℝ) ≠ 0)]

/-- Repaired scalar logarithmic comparison for the $70 e$ sublevel constant: for every $n \ge 1$,
$2 + 70 e \ln(\sqrt{n}/A) < 35 e (9 + \ln n)$. -/
theorem two_add_seventy_exp_mul_log_lt_thirtyFive_exp {n : ℕ} (hn : 1 ≤ n) :
    2 + 70 * Real.exp 1 * Real.log (√(n : ℝ) / komarovHalfDiskConst) <
      35 * Real.exp 1 * (9 + Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_hi := log_inv_komarovHalfDiskConst_bounds.2; have he_lo := Real.exp_one_gt_d9
  rw [log_sqrt_div_komarovHalfDiskConst hn_pos]; nlinarith

/-- Counterexample showing that $2 + 70 e \ln(\sqrt{n}/A) < 30 e (9 + \ln n)$ fails at
$n = 32768 = 2^{15}$. -/
theorem not_two_add_seventy_exp_mul_log_lt_thirty_exp :
    ¬ (2 + 70 * Real.exp 1 * Real.log (√((32768 : ℕ) : ℝ) / komarovHalfDiskConst) <
      30 * Real.exp 1 * (9 + Real.log ((32768 : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < ((32768 : ℕ) : ℝ) := by positivity
  have hlog_n : Real.log ((32768 : ℕ) : ℝ) = 15 * Real.log 2 := by
    rw [show ((32768 : ℕ) : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_lo := log_inv_komarovHalfDiskConst_bounds.1; have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9; have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [log_sqrt_div_komarovHalfDiskConst hn_pos, hlog_n]; nlinarith

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain witness for the half-disk reverse Markov–Nikol'skii inequality:
$(X - i)^n \in \Pi_n(D^+) \setminus \Pi_n$ strictly satisfies the inequality for all $n \ge 1$
and $1 < q \le \infty$. -/
theorem X_sub_I_pow_theorem1_witness {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} (hq : 1 < q) :
    (X - C Complex.I) ^ n ∈ upperHalfDiskZeroClass n ∧
      (X - C Complex.I) ^ n ∉ unitIntervalZeroClass n ∧
      6 ^ q.toReal⁻¹ * (1 - q.toReal⁻¹) ^ q.toReal⁻¹ *
          (komarovHalfDiskConst * √(n : ℝ)) ^ (1 + q.toReal⁻¹) *
          lpNorm (fun x : ℝ ↦ ((X - C Complex.I) ^ n).eval (x : ℂ)) q
            (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
        lpNorm (fun x : ℝ ↦ ((X - C Complex.I) ^ n).derivative.eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmem := X_sub_I_pow_mem_upperHalfDiskZeroClass n
  exact ⟨hmem, X_sub_I_pow_notMem_unitIntervalZeroClass hn,
    lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass hn hmem hq⟩

/-- Intended-domain witness for the $q = 1$ half-disk logarithmic inequality:
$(X - i)^n \in \Pi_n(D^+) \setminus \Pi_n$ strictly satisfies the bound for all $n \ge 1$. -/
theorem X_sub_I_pow_remark2_witness {n : ℕ} (hn : 1 ≤ n) :
    (X - C Complex.I) ^ n ∈ upperHalfDiskZeroClass n ∧
      (X - C Complex.I) ^ n ∉ unitIntervalZeroClass n ∧
      (30 * Real.exp 1)⁻¹ * ((n : ℝ) / (9 + Real.log (n : ℝ))) *
          lpNorm (fun x : ℝ ↦ ((X - C Complex.I) ^ n).eval (x : ℂ)) 1
            (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
        lpNorm (fun x : ℝ ↦ ((X - C Complex.I) ^ n).derivative.eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmem := X_sub_I_pow_mem_upperHalfDiskZeroClass n
  exact ⟨hmem, X_sub_I_pow_notMem_unitIntervalZeroClass hn,
    lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one hn hmem⟩

/-- Intended-domain witness for the first- and second-derivative weighted reverse
Markov–Nikol'skii inequalities on $\Pi_n$: $(X + 1)^n \in \Pi_n$ satisfies both inequalities for
all $n \ge 2$, $1 \le p \le \infty$, and $1 < q \le \infty$. -/
theorem X_add_one_pow_theorem2_and_cor2_witness {n : ℕ} (hn : 2 ≤ n) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 < q) :
    ((X + 1 : ℂ[X]) ^ n) ∈ unitIntervalZeroClass n ∧
      nikolskiiConst q * (n : ℝ) ^ q.toReal⁻¹ * (babenkoPichugovConst n) ^ (1 - q.toReal⁻¹) *
          lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ)) q
            (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        (lpNorm (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * √(1 - x ^ 2)) ⊤
            (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ (1 - q.toReal⁻¹) *
          (lpNorm (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
            (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ q.toReal⁻¹ ∧
      secondDerivConst p q n *
          lpNorm (fun x : ℝ ↦ ((X + 1 : ℂ[X]) ^ n).eval (x : ℂ)) q
            (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        lpNorm (fun x : ℝ ↦ ‖((X + 1 : ℂ[X]) ^ n).derivative.derivative.eval (x : ℂ)‖ *
            (1 - x ^ 2) ^ ((1 - p.toReal⁻¹) / 2)) p (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmem := X_add_one_pow_mem_unitIntervalZeroClass n
  exact ⟨hmem, weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass (by omega) hmem hq,
    weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass hp hq hn hmem⟩

end Papers.arxiv_2405_19158
