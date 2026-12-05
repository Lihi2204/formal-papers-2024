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
public import PaperLib.Analysis.Polynomial.RestrictedZeros.BorweinBoole
public import PaperLib.Analysis.Polynomial.RestrictedZeros.HalfDisk

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Komarov's Reverse Nikol'skii Lemma (`arXiv:2405.19158v1`, `\label{Lem}`)

Formalization of Lemma 1 and its superlevel and rescaled consequences from M. A. Komarov,
*On reverse Markov-Nikol'skii inequalities for polynomials with restricted zeros*
(`arXiv:2405.19158v1`):

- Small-norm bound (`main.tex` lines 218–220): for $n\|Q\|_{L^\infty[-1,1]} \le 1$ and $q \ge 1$,
  $\int_{-1}^1 \|Q(x)\|^q\,dx \le \frac{2}{n}\|Q\|_{L^\infty[-1,1]}^{q-1}$.
- Superlevel set inclusions (`main.tex` eq. (12), lines 235–238) and distribution bounds
  $h(\delta) \le 2/\delta$ on $\Pi_n$ (line 246, via P. Borwein's identity) and
  $h(\delta) < 15\pi/\delta < 70 e/\delta$ on $\Pi_n(D^+)$ (lines 252–257, via the
  Govorov–Lapenko metric estimate).
- Lemma 1 (`main.tex` eqs. (9)–(10), lines 181–192): for $1 < q < \infty$,
  $\int_{-1}^1 \|Q(x)\|^q\,dx \le K\frac{q}{q-1}\frac{\|Q\|_{L^\infty[-1,1]}^{q-1}}{n}$
  with $K = 70 e$ (and refined $K = 15\pi$) on $\Pi_n(D^+)$ normalized by
  $\|Q'\|_{L^\infty[-1,1]} = 1$, and with $K = 2$ on $\Pi_n$ normalized by
  $\|Q'(x)(1 - x^2)\|_{L^\infty[-1,1]} = 1$.
- Homogeneous rescaled inequalities (`main.tex` eq. (11), lines 194–199, and half-disk analogue).

## Main declarations

- `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mul_lpNorm_top_le_one`
- `Papers.«arxiv-2405.19158».superlevelSet_subset_weighted_sublevel`
- `Papers.«arxiv-2405.19158».superlevelSet_subset_weighted_quotient_sublevel`
- `Papers.«arxiv-2405.19158».superlevelMeasure_le_two_div`
- `Papers.«arxiv-2405.19158».superlevelMeasure_lt_fifteen_pi_div`
- `Papers.«arxiv-2405.19158».superlevelMeasure_lt_seventy_exp_div`
- `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass`
- `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_pi`
- `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_unitIntervalZeroClass`
- `Papers.«arxiv-2405.19158».mul_integral_norm_rpow_le_of_mem_unitIntervalZeroClass`
- `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_rescaled`

## Source correspondence

- `main.tex` (`arXiv:2405.19158v1`):
  - Lines 218–220 (small-norm case $n\|Q\|_\infty \le 1$):
    `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mul_lpNorm_top_le_one`.
  - Lines 235–246 (eq. (12) inclusion and $h(\delta) \le 2/\delta$):
    `Papers.«arxiv-2405.19158».superlevelSet_subset_weighted_sublevel`,
    `Papers.«arxiv-2405.19158».superlevelSet_subset_weighted_quotient_sublevel`,
    `Papers.«arxiv-2405.19158».superlevelMeasure_le_two_div`.
  - Lines 252–257 ($h(\delta) < 15\pi/\delta$ and $h(\delta) < 70 e/\delta$):
    `Papers.«arxiv-2405.19158».superlevelMeasure_lt_fifteen_pi_div`,
    `Papers.«arxiv-2405.19158».superlevelMeasure_lt_seventy_exp_div`.
  - Lines 181–192 (Lemma 1, eqs. (9)–(10)):
    `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass`,
    `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_pi`,
    `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_unitIntervalZeroClass`.
  - Lines 194–199 (eq. (11) homogeneous rescaled inequality and half-disk analogue):
    `Papers.«arxiv-2405.19158».mul_integral_norm_rpow_le_of_mem_unitIntervalZeroClass`,
    `Papers.«arxiv-2405.19158».integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_rescaled`.
-/

public section

namespace Papers.arxiv_2405_19158

open Polynomial MeasureTheory Asymptotics Filter Real Set
open scoped Polynomial ENNReal Topology

/-! ### Small-Norm Bound ($n\|Q\|_{L^\infty[-1, 1]} \le 1$) -/

/-- Small-norm regime: if $q \ge 1$, $n \ge 1$, and $n\|Q\|_{L^\infty[-1, 1]} \le 1$, then
$\int_{-1}^1 \|Q(x)\|^q\,dx \le \frac{2}{n}\|Q\|_{L^\infty[-1, 1]}^{q - 1}$. -/
theorem integral_norm_rpow_le_of_mul_lpNorm_top_le_one {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n)
    (Q : ℂ[X])
    (hT : (n : ℝ) * lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      ≤ 1) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q ≤
      2 * (lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
        (q - 1) / (n : ℝ) := by
  let M : ℝ := lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hM_nn : 0 ≤ M := lpNorm_nonneg
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : ContinuousOn (fun x : ℝ ↦ Q.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (Q.continuous.comp Complex.continuous_ofReal).continuousOn
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖ ^ q) (Set.Icc (-1 : ℝ) 1) :=
    (hcont.norm).rpow_const fun _ _ ↦ Or.inr hq0.le
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖ ^ q) (Set.Icc (-1 : ℝ) 1) :=
    hcont_pow.integrableOn_Icc
  have hint_rhs : IntegrableOn (fun _ : ℝ ↦ M ^ q) (Set.Icc (-1 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hint_le : ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q ≤ 2 * M ^ q := by
    calc
      ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q
          ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, M ^ q := by
            refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun x hx ↦ ?_
            exact Real.rpow_le_rpow (norm_nonneg _)
              (norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont hx) hq0.le
      _ = 2 * M ^ q := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
            ring
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hMq0 : M ^ q = 0 := by rw [← hM0, Real.zero_rpow hq0.ne']
    have hrhs_nn : 0 ≤ 2 * M ^ (q - 1) / (n : ℝ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hM_nn _)) hn_pos.le
    linarith
  · have hM_le_inv : M ≤ (n : ℝ)⁻¹ := by
      rw [le_inv_comm₀ hM_pos hn_pos]
      calc
        (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ = (n : ℝ) * (M * M⁻¹) := by rw [mul_inv_cancel₀ hM_pos.ne']
        _ = ((n : ℝ) * M) * M⁻¹ := by ring
        _ ≤ 1 * M⁻¹ := mul_le_mul_of_nonneg_right hT (inv_nonneg.mpr hM_pos.le)
        _ = M⁻¹ := one_mul _
    have hMq_eq : M ^ q = M ^ (q - 1) * M := by
      rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel]
    calc
      ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q
          ≤ 2 * M ^ q := hint_le
      _ = 2 * M ^ (q - 1) * M := by rw [hMq_eq]; ring
      _ ≤ 2 * M ^ (q - 1) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hM_le_inv
              (mul_nonneg zero_le_two (Real.rpow_nonneg hM_nn _))
      _ = 2 * M ^ (q - 1) / (n : ℝ) := by rw [div_eq_mul_inv]

/-! ### Superlevel Set Inclusions and Distribution Bounds -/

/-- Superlevel inclusion (cleared-denominator form): if
$\|Q'(x)(1 - x^2)\|_{L^\infty[-1, 1]} \le 1$ and $\delta > 0$, then every $x \in E(\delta)$
satisfies $(1 - x^2)\|Q'(x)\| < \delta^{-1} n \|Q(x)\|$. -/
theorem superlevelSet_subset_weighted_sublevel (n : ℕ) (Q : ℂ[X])
    (hQ' : lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    superlevelSet n Q δ ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖Q.derivative.eval (x : ℂ)‖ < δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖} := by
  intro x hx
  rw [mem_superlevelSet] at hx
  refine ⟨hx.1, ?_⟩
  have hcont : ContinuousOn (fun y : ℝ ↦ ‖Q.derivative.eval (y : ℂ)‖ * (1 - y ^ 2))
      (Set.Icc (-1 : ℝ) 1) :=
    (Q.derivative.continuous.comp Complex.continuous_ofReal).norm.continuousOn.mul
      (continuous_const.sub (continuous_pow 2)).continuousOn
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1.1, hx.1.2]
  have hpt_le : (1 - x ^ 2) * ‖Q.derivative.eval (x : ℂ)‖ ≤ 1 := by
    have hnorm := (norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont hx.1).trans hQ'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h1x)] at hnorm
    linarith
  have hlt : 1 < δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖ := by
    have hmul := mul_lt_mul_of_pos_left hx.2 (inv_pos.mpr hδ)
    rwa [inv_mul_cancel₀ hδ.ne', ← mul_assoc] at hmul
  exact hpt_le.trans_lt hlt

/-- Superlevel inclusion (quotient form): if $\|Q'(x)(1 - x^2)\|_{L^\infty[-1, 1]} \le 1$ and
$\delta > 0$, then
$E(\delta) \subseteq \{x \in [-1, 1] :
\frac{(1 - x^2)\|Q'(x)\|}{n\|Q(x)\|} < \frac{1}{\delta}\}$. -/
theorem superlevelSet_subset_weighted_quotient_sublevel (n : ℕ) (Q : ℂ[X])
    (hQ' : lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    superlevelSet n Q δ ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖Q.derivative.eval (x : ℂ)‖ / ((n : ℝ) * ‖Q.eval (x : ℂ)‖) < δ⁻¹} := by
  intro x hx
  have hx_sub := superlevelSet_subset_weighted_sublevel n Q hQ' hδ hx
  rw [mem_superlevelSet] at hx
  have hdenom : 0 < (n : ℝ) * ‖Q.eval (x : ℂ)‖ := lt_trans hδ hx.2
  refine ⟨hx.1, (div_lt_iff₀ hdenom).mpr ?_⟩
  linarith [hx_sub.2]

/-- Unit-interval superlevel distribution bound: for $n \ge 1$, $Q \in \Pi_n$ with
$\|Q'(x)(1 - x^2)\|_{L^\infty[-1, 1]} \le 1$, and $\delta > 0$,
$h(\delta) = m(E(\delta)) \le 2 / \delta$. -/
theorem superlevelMeasure_le_two_div {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ unitIntervalZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    superlevelMeasure n Q δ ≤ 2 / δ := by
  have hsub : superlevelSet n Q δ ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖Q.derivative.eval (x : ℂ)‖ ≤ δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖} :=
    (superlevelSet_subset_weighted_sublevel n Q hQ' hδ).trans fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hvol : volume (superlevelSet n Q δ) ≤ ENNReal.ofReal (2 * δ⁻¹) :=
    (measure_mono hsub).trans (Polynomial.volume_Icc_one_sub_sq_mul_norm_derivative_le hn hQ
      (inv_pos.mpr hδ))
  rw [volume_superlevelSet_eq_ofReal] at hvol
  rw [div_eq_mul_inv]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

private lemma superlevelSet_subset_sublevel (n : ℕ) (Q : ℂ[X])
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    superlevelSet n Q δ ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
      ‖Q.derivative.eval (x : ℂ)‖ < δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖} := by
  intro x hx
  rw [mem_superlevelSet] at hx
  refine ⟨hx.1, ?_⟩
  have hcont : ContinuousOn (fun y : ℝ ↦ Q.derivative.eval (y : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (Q.derivative.continuous.comp Complex.continuous_ofReal).continuousOn
  have hpt_le : ‖Q.derivative.eval (x : ℂ)‖ ≤ 1 :=
    (norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont hx.1).trans hQ'
  have hlt : 1 < δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖ := by
    have hmul := mul_lt_mul_of_pos_left hx.2 (inv_pos.mpr hδ)
    rwa [inv_mul_cancel₀ hδ.ne', ← mul_assoc] at hmul
  exact hpt_le.trans_lt hlt

/-- Half-disk superlevel distribution bound (refined $15\pi/\delta$ form): for $n \ge 1$,
$Q \in \Pi_n(D^+)$ with $\|Q'\|_{L^\infty[-1, 1]} \le 1$, and $\delta > 0$,
$h(\delta) = m(E(\delta)) < 15\pi / \delta$. -/
theorem superlevelMeasure_lt_fifteen_pi_div {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ upperHalfDiskZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    superlevelMeasure n Q δ < 15 * Real.pi / δ := by
  have hsub : superlevelSet n Q δ ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
      ‖Q.derivative.eval (x : ℂ)‖ ≤ δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖} :=
    (superlevelSet_subset_sublevel n Q hQ' hδ).trans fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hvol : volume (superlevelSet n Q δ) < ENNReal.ofReal (15 * Real.pi * δ⁻¹) :=
    (measure_mono hsub).trans_lt (Polynomial.volume_Icc_norm_derivative_le_lt_fifteen_pi hn hQ
      (inv_pos.mpr hδ))
  rw [volume_superlevelSet_eq_ofReal] at hvol
  rw [div_eq_mul_inv]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hvol

/-- Half-disk superlevel distribution bound ($70 e / \delta$ form): for $n \ge 1$,
$Q \in \Pi_n(D^+)$ with $\|Q'\|_{L^\infty[-1, 1]} \le 1$, and $\delta > 0$,
$h(\delta) = m(E(\delta)) < 70 e / \delta$. -/
theorem superlevelMeasure_lt_seventy_exp_div {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQ : Q ∈ upperHalfDiskZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    superlevelMeasure n Q δ < 70 * Real.exp 1 / δ := by
  have hsub : superlevelSet n Q δ ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
      ‖Q.derivative.eval (x : ℂ)‖ ≤ δ⁻¹ * (n : ℝ) * ‖Q.eval (x : ℂ)‖} :=
    (superlevelSet_subset_sublevel n Q hQ' hδ).trans fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hvol : volume (superlevelSet n Q δ) < ENNReal.ofReal (70 * Real.exp 1 * δ⁻¹) :=
    (measure_mono hsub).trans_lt (Polynomial.volume_Icc_norm_derivative_le_lt_seventy_exp hn hQ
      (inv_pos.mpr hδ))
  rw [volume_superlevelSet_eq_ofReal] at hvol
  rw [div_eq_mul_inv]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hvol

/-! ### Lemma 1 (`main.tex` eqs. (9)–(10)) -/

private lemma integral_norm_rpow_le_of_superlevelMeasure_le {q K : ℝ} (hq : 1 < q) (hK : 2 ≤ K)
    {n : ℕ} (hn : 1 ≤ n) (Q : ℂ[X])
    (hh : ∀ δ : ℝ, 0 < δ → superlevelMeasure n Q δ ≤ K / δ) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q ≤
      K * (q / (q - 1)) *
        ((lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
          (q - 1) / (n : ℝ)) := by
  let M : ℝ := lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let T : ℝ := (n : ℝ) * M
  have hM_nn : 0 ≤ M := lpNorm_nonneg
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_two hK
  rcases le_or_gt T 1 with hT_le | hT_gt
  · have hsmall := integral_norm_rpow_le_of_mul_lpNorm_top_le_one hq.le hn Q hT_le
    have h1_le_frac : 1 ≤ q / (q - 1) := (one_le_div hq1_pos).mpr (by linarith)
    have h2_le : 2 ≤ K * (q / (q - 1)) := by nlinarith
    have hterm_nn : 0 ≤ M ^ (q - 1) / (n : ℝ) :=
      div_nonneg (Real.rpow_nonneg hM_nn _) hn_pos.le
    calc
      ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q
          ≤ 2 * (M ^ (q - 1) / (n : ℝ)) := by simpa [mul_div_assoc] using hsmall
      _ ≤ K * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2_le hterm_nn
  · have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt
    have hsplit := integral_scaled_norm_rpow_le_two_add n Q hq.le hT_gt.le
    have hint_lhs : IntervalIntegrable (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ)
        volume 1 T := by
      have hmeas : AEStronglyMeasurable (fun δ : ℝ ↦ δ ^ (q - 1) * superlevelMeasure n Q δ)
          (volume.restrict (Set.Ioc 1 T)) :=
        ((measurable_id.pow_const (q - 1)).mul
          (antitone_superlevelMeasure n Q).measurable).aestronglyMeasurable
      have hdom : IntegrableOn (fun δ : ℝ ↦ 2 * δ ^ (q - 1)) (Set.Ioc 1 T) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_gt.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1)).const_mul 2))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_gt.le]
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
      have hδ0 : 0 < δ := lt_trans zero_lt_one hδ.1
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hδ0.le _) (superlevelMeasure_nonneg n Q δ)), mul_comm]
      exact mul_le_mul_of_nonneg_right (superlevelMeasure_le_two n Q δ)
        (Real.rpow_nonneg hδ0.le _)
    have hint_rhs : IntervalIntegrable (fun δ : ℝ ↦ K * δ ^ (q - 2)) volume 1 T :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)).const_mul K
    have hint_mono : ∫ δ in (1 : ℝ)..T, δ ^ (q - 1) * superlevelMeasure n Q δ ≤
        ∫ δ in (1 : ℝ)..T, K * δ ^ (q - 2) := by
      refine intervalIntegral.integral_mono_on hT_gt.le hint_lhs hint_rhs fun δ hδ ↦ ?_
      have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_one hδ.1
      calc
        δ ^ (q - 1) * superlevelMeasure n Q δ
            ≤ δ ^ (q - 1) * (K / δ) :=
              mul_le_mul_of_nonneg_left (hh δ hδ0) (Real.rpow_nonneg hδ0.le _)
        _ = K * (δ ^ (q - 1) * δ ^ (-1 : ℝ)) := by
              rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
        _ = K * δ ^ (q - 2) := by
              rw [← Real.rpow_add hδ0]
              congr 2; ring
    have heval_rhs : ∫ δ in (1 : ℝ)..T, K * δ ^ (q - 2) =
        K * ((T ^ (q - 1) - 1) / (q - 1)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < q - 2))]
      have hq_sub : q - 2 + 1 = q - 1 := by ring
      rw [hq_sub, Real.one_rpow]
    have hscaled_le : ∫ x in Set.Icc (-1 : ℝ) 1, ((n : ℝ) * ‖Q.eval (x : ℂ)‖) ^ q ≤
        K * (q / (q - 1)) * T ^ (q - 1) := by
      have h2_lt : 2 * (q - 1) < K * q := by nlinarith
      have hrem_neg : (2 * (q - 1) - K * q) / (q - 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hq1_pos
      have hstep : 2 + q * (K * ((T ^ (q - 1) - 1) / (q - 1))) =
          (2 * (q - 1) - K * q) / (q - 1) + K * (q / (q - 1)) * T ^ (q - 1) := by
        field_simp [hq1_pos.ne']
        ring
      have hmul_mono := mul_le_mul_of_nonneg_left (hint_mono.trans_eq heval_rhs) hq0.le
      linarith
    have hlhs_eq : ∫ x in Set.Icc (-1 : ℝ) 1, ((n : ℝ) * ‖Q.eval (x : ℂ)‖) ^ q =
        (n : ℝ) ^ q * ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [Real.mul_rpow hn_pos.le (norm_nonneg _)]
    have hrhs_eq : K * (q / (q - 1)) * T ^ (q - 1) =
        (n : ℝ) ^ q * (K * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ))) := by
      dsimp only [T]
      rw [Real.mul_rpow hn_pos.le hM_nn]
      have hnq : (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * (n : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
      rw [hnq]
      field_simp [hn_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hscaled_le
    exact le_of_mul_le_mul_left hscaled_le (Real.rpow_pos_of_pos hn_pos q)

/-- **Komarov's Reverse Nikol'skii Lemma on $\Pi_n(D^+)$** ($K = 70 e$ form): for $1 < q < \infty$,
$n \ge 1$, and $Q \in \Pi_n(D^+)$ with $\|Q'\|_{L^\infty[-1, 1]} = 1$,
$\int_{-1}^1 \|Q(x)\|^q\,dx \le
  70 e\,\frac{q}{q - 1}\,\frac{\|Q\|_{L^\infty[-1, 1]}^{q - 1}}{n}$. -/
theorem integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass {q : ℝ} (hq : 1 < q) {n : ℕ}
    (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q ∈ upperHalfDiskZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      = 1) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q ≤
      70 * Real.exp 1 * (q / (q - 1)) *
        ((lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
          (q - 1) / (n : ℝ)) :=
  integral_norm_rpow_le_of_superlevelMeasure_le hq
    (by linarith [Real.add_one_le_exp (1 : ℝ)]) hn Q fun _ hδ ↦
      (superlevelMeasure_lt_seventy_exp_div hn hQ hQ'.le hδ).le

/-- Refined $15\pi$ form of Komarov's Reverse Nikol'skii Lemma on $\Pi_n(D^+)$: for
$1 < q < \infty$, $n \ge 1$, and $Q \in \Pi_n(D^+)$ with $\|Q'\|_{L^\infty[-1, 1]} = 1$,
$\int_{-1}^1 \|Q(x)\|^q\,dx \le
  15\pi\,\frac{q}{q - 1}\,\frac{\|Q\|_{L^\infty[-1, 1]}^{q - 1}}{n}$. -/
theorem integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_pi {q : ℝ} (hq : 1 < q) {n : ℕ}
    (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q ∈ upperHalfDiskZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
      = 1) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q ≤
      15 * Real.pi * (q / (q - 1)) *
        ((lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
          (q - 1) / (n : ℝ)) :=
  integral_norm_rpow_le_of_superlevelMeasure_le hq
    (by linarith [Real.two_le_pi]) hn Q fun _ hδ ↦
      (superlevelMeasure_lt_fifteen_pi_div hn hQ hQ'.le hδ).le

/-- **Komarov's Reverse Nikol'skii Lemma on $\Pi_n$** ($K = 2$ form): for $1 < q < \infty$,
$n \ge 1$, and $Q \in \Pi_n$ with $\|Q'(x)(1 - x^2)\|_{L^\infty[-1, 1]} = 1$,
$\int_{-1}^1 \|Q(x)\|^q\,dx \le
  2\,\frac{q}{q - 1}\,\frac{\|Q\|_{L^\infty[-1, 1]}^{q - 1}}{n}$. -/
theorem integral_norm_rpow_le_of_mem_unitIntervalZeroClass {q : ℝ} (hq : 1 < q) {n : ℕ}
    (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q ∈ unitIntervalZeroClass n)
    (hQ' : lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = 1) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q ≤
      2 * (q / (q - 1)) *
        ((lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
          (q - 1) / (n : ℝ)) :=
  integral_norm_rpow_le_of_superlevelMeasure_le hq le_rfl hn Q fun _ hδ ↦
    superlevelMeasure_le_two_div hn hQ hQ'.le hδ

/-! ### Homogeneous Rescaled Inequalities (`main.tex` eq. (11) and Half-Disk Analogue) -/

private lemma lpNorm_restrict_Icc_top_const_mul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hf_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f x) :
    lpNorm (fun x : ℝ ↦ c * f x) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      c * lpNorm f ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcf : ContinuousOn (fun x : ℝ ↦ c * f x) (Set.Icc (-1 : ℝ) 1) := continuousOn_const.mul hf
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hcf, lpNorm_restrict_Icc_top_eq_sSup hab hf]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hf_nn x hx))]
    have hpt : f x ≤ sSup ((fun y : ℝ ↦ ‖f y‖) '' Set.Icc (-1 : ℝ) 1) := by
      have hmem := le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨x, hx, rfl⟩
      dsimp only at hmem
      rwa [Real.norm_eq_abs, abs_of_nonneg (hf_nn x hx)] at hmem
    exact mul_le_mul_of_nonneg_left hpt hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc_pos, Real.norm_eq_abs, abs_of_nonneg (hf_nn x hx)]
      have hmem := le_csSup (isCompact_Icc.image_of_continuousOn hcf.norm).bddAbove ⟨x, hx, rfl⟩
      dsimp only at hmem
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hf_nn x hx))] at hmem

/-- Homogeneous rescaled reverse Nikol'skii inequality on $\Pi_n$: for every $n \ge 1$,
$P \in \Pi_n$, and $q > 1$,
$n\,2^{-1}(1 - q^{-1})\int_{-1}^1 \|P(x)\|^q\,dx \le
  \|P'(x)(1 - x^2)\|_{L^\infty[-1, 1]}\,\|P\|_{L^\infty[-1, 1]}^{q - 1}$. -/
theorem mul_integral_norm_rpow_le_of_mem_unitIntervalZeroClass {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) {q : ℝ} (hq : 1 < q) :
    (n : ℝ) * 2⁻¹ * (1 - q⁻¹) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q ≤
      lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) *
        (lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
          (q - 1) := by
  let W : ℝ := lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
    (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let M : ℝ := lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hdeg : 1 ≤ P.degree := by
    rw [hP.1]
    exact_mod_cast hn
  have hW_pos : 0 < W := by
    have h1 := Polynomial.lpNorm_derivative_mul_one_sub_sq_rpow_pos (P := P)
      ENNReal.top_ne_zero zero_le_one hdeg
    simpa [W, Real.rpow_one] using h1
  have hc_ne : ((W⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hW_pos.ne')
  let Q : ℂ[X] := C ((W⁻¹ : ℝ) : ℂ) * P
  have hQ_mem : Q ∈ unitIntervalZeroClass n := Polynomial.C_mul_mem_unitIntervalZeroClass hc_ne hP
  have hcont_P : ContinuousOn (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) (Set.Icc (-1 : ℝ) 1) :=
    (P.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  have hcont_W : ContinuousOn (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2))
      (Set.Icc (-1 : ℝ) 1) :=
    (P.derivative.continuous.comp Complex.continuous_ofReal).norm.continuousOn.mul
      (continuous_const.sub (continuous_pow 2)).continuousOn
  have hQ'_norm : lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = 1 := by
    have hfun : (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) =
        fun x : ℝ ↦ W⁻¹ * (‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2)) := by
      ext x
      simp only [Q, derivative_C_mul, eval_mul, eval_C, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW_pos)]
      ring
    rw [hfun, lpNorm_restrict_Icc_top_const_mul (inv_pos.mpr hW_pos).le hcont_W
      (fun x hx ↦ mul_nonneg (norm_nonneg _) (by nlinarith [hx.1, hx.2]))]
    exact inv_mul_cancel₀ hW_pos.ne'
  have hQ_top : lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      W⁻¹ * M := by
    have h1 : lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
        lpNorm (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (Q.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable ⊤).symm
    have h2 : M = lpNorm (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (P.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable ⊤).symm
    have hfun : (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖) = fun x : ℝ ↦ W⁻¹ * ‖P.eval (x : ℂ)‖ := by
      ext x
      simp only [Q, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hW_pos)]
    rw [h1, hfun, lpNorm_restrict_Icc_top_const_mul (inv_pos.mpr hW_pos).le hcont_P
      (fun _ _ ↦ norm_nonneg _), ← h2]
  have hlem := integral_norm_rpow_le_of_mem_unitIntervalZeroClass hq hn hQ_mem hQ'_norm
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlhs_scale : ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q =
      (W⁻¹) ^ q * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    simp only [Q, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hW_pos)]
    exact Real.mul_rpow (inv_pos.mpr hW_pos).le (norm_nonneg _)
  rw [hlhs_scale, hQ_top, Real.mul_rpow (inv_pos.mpr hW_pos).le lpNorm_nonneg] at hlem
  have hWq : (W⁻¹) ^ q = (W⁻¹) ^ (q - 1) * W⁻¹ := by
    rw [← Real.rpow_add_one (inv_pos.mpr hW_pos).ne', sub_add_cancel]
  rw [hWq] at hlem
  have hcancel : W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q ≤
      2 * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ)) := by
    have hmul_assoc : (W⁻¹) ^ (q - 1) * W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q =
        (W⁻¹) ^ (q - 1) * (W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q) := by ring
    have hrhs_assoc : 2 * (q / (q - 1)) * ((W⁻¹) ^ (q - 1) * M ^ (q - 1) / (n : ℝ)) =
        (W⁻¹) ^ (q - 1) * (2 * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ))) := by ring
    rw [hmul_assoc, hrhs_assoc] at hlem
    exact le_of_mul_le_mul_left hlem (Real.rpow_pos_of_pos (inv_pos.mpr hW_pos) _)
  have hmul_Wn := mul_le_mul_of_nonneg_left hcancel (mul_nonneg hW_pos.le hn_pos.le)
  have hlhs_Wn : W * (n : ℝ) * (W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q) =
      (n : ℝ) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q := by
    field_simp [hW_pos.ne']
  have hrhs_Wn : W * (n : ℝ) * (2 * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ))) =
      2 * (q / (q - 1)) * (W * M ^ (q - 1)) := by
    field_simp [hn_pos.ne']
  rw [hlhs_Wn, hrhs_Wn] at hmul_Wn
  have hconst_pos : 0 < 2⁻¹ * (1 - q⁻¹) :=
    mul_pos (by norm_num) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
  have hfinal := mul_le_mul_of_nonneg_left hmul_Wn hconst_pos.le
  have hconst_id : 2⁻¹ * (1 - q⁻¹) * (2 * (q / (q - 1)) * (W * M ^ (q - 1))) = W * M ^ (q - 1) := by
    field_simp [hq0.ne', hq1_pos.ne']
  rw [hconst_id] at hfinal
  change (n : ℝ) * 2⁻¹ * (1 - q⁻¹) * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q ≤
    W * M ^ (q - 1)
  linarith

/-- Homogeneous rescaled reverse Nikol'skii inequality on $\Pi_n(D^+)$: for every $n \ge 1$,
$P \in \Pi_n(D^+)$, and $q > 1$,
$\int_{-1}^1 \|P(x)\|^q\,dx \le
  70 e\,\frac{q}{q - 1}\,\frac{\|P'\|_{L^\infty[-1, 1]}\,\|P\|_{L^\infty[-1, 1]}^{q - 1}}{n}$.
-/
theorem integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass_rescaled {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ upperHalfDiskZeroClass n) {q : ℝ} (hq : 1 < q) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q ≤
      70 * Real.exp 1 * (q / (q - 1)) *
        (lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) *
          (lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^
            (q - 1) / (n : ℝ)) := by
  let W : ℝ := lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
    (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let M : ℝ := lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hdeg : 1 ≤ P.degree := by
    rw [hP.1]
    exact_mod_cast hn
  have hW_pos : 0 < W := by
    have h1 := Polynomial.lpNorm_derivative_mul_one_sub_sq_rpow_pos (P := P)
      ENNReal.top_ne_zero le_rfl hdeg
    have h2 : W = lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (P.derivative.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        ⊤).symm
    rw [h2]
    simpa using h1
  have hc_ne : ((W⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hW_pos.ne')
  let Q : ℂ[X] := C ((W⁻¹ : ℝ) : ℂ) * P
  have hQ_mem : Q ∈ upperHalfDiskZeroClass n :=
    Polynomial.C_mul_mem_upperHalfDiskZeroClass hc_ne hP
  have hcont_P : ContinuousOn (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) (Set.Icc (-1 : ℝ) 1) :=
    (P.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  have hcont_P' : ContinuousOn (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖) (Set.Icc (-1 : ℝ) 1) :=
    (P.derivative.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  have hQ'_norm : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = 1 := by
    have h1 : lpNorm (fun x : ℝ ↦ Q.derivative.eval (x : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
        lpNorm (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (Q.derivative.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        ⊤).symm
    have h2 : W = lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (P.derivative.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        ⊤).symm
    have hfun : (fun x : ℝ ↦ ‖Q.derivative.eval (x : ℂ)‖) =
        fun x : ℝ ↦ W⁻¹ * ‖P.derivative.eval (x : ℂ)‖ := by
      ext x
      simp only [Q, derivative_C_mul, eval_mul, eval_C, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW_pos)]
    rw [h1, hfun, lpNorm_restrict_Icc_top_const_mul (inv_pos.mpr hW_pos).le hcont_P'
      (fun _ _ ↦ norm_nonneg _), ← h2]
    exact inv_mul_cancel₀ hW_pos.ne'
  have hQ_top : lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      W⁻¹ * M := by
    have h1 : lpNorm (fun x : ℝ ↦ Q.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
        lpNorm (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (Q.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable ⊤).symm
    have h2 : M = lpNorm (fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (lpNorm_norm (P.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable ⊤).symm
    have hfun : (fun x : ℝ ↦ ‖Q.eval (x : ℂ)‖) = fun x : ℝ ↦ W⁻¹ * ‖P.eval (x : ℂ)‖ := by
      ext x
      simp only [Q, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hW_pos)]
    rw [h1, hfun, lpNorm_restrict_Icc_top_const_mul (inv_pos.mpr hW_pos).le hcont_P
      (fun _ _ ↦ norm_nonneg _), ← h2]
  have hlem := integral_norm_rpow_le_of_mem_upperHalfDiskZeroClass hq hn hQ_mem hQ'_norm
  have hlhs_scale : ∫ x in Set.Icc (-1 : ℝ) 1, ‖Q.eval (x : ℂ)‖ ^ q =
      (W⁻¹) ^ q * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    simp only [Q, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hW_pos)]
    exact Real.mul_rpow (inv_pos.mpr hW_pos).le (norm_nonneg _)
  rw [hlhs_scale, hQ_top, Real.mul_rpow (inv_pos.mpr hW_pos).le lpNorm_nonneg] at hlem
  have hWq : (W⁻¹) ^ q = (W⁻¹) ^ (q - 1) * W⁻¹ := by
    rw [← Real.rpow_add_one (inv_pos.mpr hW_pos).ne', sub_add_cancel]
  rw [hWq] at hlem
  have hcancel : W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q ≤
      70 * Real.exp 1 * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ)) := by
    have hmul_assoc : (W⁻¹) ^ (q - 1) * W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q =
        (W⁻¹) ^ (q - 1) * (W⁻¹ * ∫ x in Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ q) := by ring
    have hrhs_assoc :
        70 * Real.exp 1 * (q / (q - 1)) * ((W⁻¹) ^ (q - 1) * M ^ (q - 1) / (n : ℝ)) =
          (W⁻¹) ^ (q - 1) * (70 * Real.exp 1 * (q / (q - 1)) * (M ^ (q - 1) / (n : ℝ))) := by ring
    rw [hmul_assoc, hrhs_assoc] at hlem
    exact le_of_mul_le_mul_left hlem (Real.rpow_pos_of_pos (inv_pos.mpr hW_pos) _)
  have hmul_W := mul_le_mul_of_nonneg_left hcancel hW_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul] at hmul_W
  convert hmul_W using 1
  ring

end Papers.arxiv_2405_19158
