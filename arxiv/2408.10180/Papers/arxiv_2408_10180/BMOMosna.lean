module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.IntervalBMO
public import Papers.arxiv_2408_10180.LogPowerBenchmark

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Mosna's Logarithmic BMO Benchmark, Strict $L^\infty \subsetneq BMO$, and Johnson–Neugebauer Pole

Evaluates Mosna's oscillation function $\eta(\varepsilon)$ and proves the exact interval BMO
seminorm formula $[\log(\cdot) x]_{BMO(0, 1; X)} = (2 / e)\|x\|$ and its affine rescaling on
$(t_0, t_1)$, establishing the strict inclusion
$L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X)$ on nontrivial Banach spaces when $t_0 < t_1$
(with equality on subsingleton spaces), and analyzes the Johnson–Neugebauer function
$\phi(t) = \max\{\log(1/t), 1/\log(t e^2)\}$ on $(0, 1)$, proving that its interior $1/(t - e^{-2})$
pole at $t = e^{-2} \in (0, 1)$ prevents local integrability and BMO membership while recording the
valid $p = \infty$ non-inclusion $BMO(t_0, t_1; X) \not\subseteq L^\infty(t_0, t_1; X)$.

## Main declarations

- `Papers.«arxiv-2408.10180».logVec`, `Papers.«arxiv-2408.10180».intervalLogVec`,
  `Papers.«arxiv-2408.10180».mosnaEta`: logarithmic BMO benchmarks on $(0, 1)$ and $(t_0, t_1)$,
  and Mosna's auxiliary oscillation function $\eta(\varepsilon)$.
- `Papers.«arxiv-2408.10180».setAverage_norm_logVec_sub_intervalAvg_mul`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_logVec`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_intervalLogVec`: exact subinterval oscillation
  identity $\|x\| \eta(\varepsilon)$ on $[a, a\varepsilon]$ and exact BMO seminorm $(2 / e)\|x\|$.
- `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_intervalBMOSubmodule`,
  `Papers.«arxiv-2408.10180».lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton`: strict
  inclusion $L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X)$ under `[Nontrivial X]` and
  $t_0 < t_1$, together with the `[Subsingleton X]` contrast.
- `Papers.«arxiv-2408.10180».johnsonNeugebauerFun`,
  `Papers.«arxiv-2408.10180».not_locallyIntegrableOn_johnsonNeugebauerFun`,
  `Papers.«arxiv-2408.10180».not_memIntervalBMO_johnsonNeugebauerFun`,
  `Papers.«arxiv-2408.10180».not_intervalBMOSubmodule_le_lpSubmodule_top`: interior-pole disproof
  for $\max\{\log(1/t), 1/\log(t e^2)\}$ on $(0, 1)$ and $p = \infty$ non-inclusion.

## Source correspondence

* `main.tex` (Section 4.1, Proposition 14, `\label{propaux04}`,
  lines 292–309, strictness & Mosna `(2/e)‖x‖` formula):
  - `Papers.«arxiv-2408.10180».logVec`, `Papers.«arxiv-2408.10180».intervalLogVec`,
    `Papers.«arxiv-2408.10180».not_memLp_top_intervalLogVec`,
    `Papers.«arxiv-2408.10180».mosnaEta`,
    `Papers.«arxiv-2408.10180».mosnaEta_le_two_div_exp_one`,
    `Papers.«arxiv-2408.10180».tendsto_mosnaEta_atTop`,
    `Papers.«arxiv-2408.10180».setAverage_norm_logVec_sub_intervalAvg_mul`,
    `Papers.«arxiv-2408.10180».memIntervalBMO_logVec`,
    `Papers.«arxiv-2408.10180».intervalBMOSeminorm_logVec`,
    `Papers.«arxiv-2408.10180».intervalBMOSeminorm_intervalLogVec`,
    `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_intervalBMOSubmodule`,
    `Papers.«arxiv-2408.10180».lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton`.
* `main.tex` (Section 4.1, Remark 15, lines 313–319):
  - `Papers.«arxiv-2408.10180».johnsonNeugebauerFun`,
    `Papers.«arxiv-2408.10180».not_locallyIntegrableOn_johnsonNeugebauerFun`,
    `Papers.«arxiv-2408.10180».not_memIntervalBMO_johnsonNeugebauerFun`,
    `Papers.«arxiv-2408.10180».not_intervalBMOSubmodule_le_lpSubmodule_top`.

## Formalization notes

1. **Proposition 14 (`\label{propaux04}`, line 292)**: strict inclusion
   $L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X)$ requires `[Nontrivial X]` and $t_0 < t_1$;
   when `[Subsingleton X]`, the two spaces coincide
   (`Papers.«arxiv-2408.10180».lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton`), while under
   `[CompleteSpace X] [Nontrivial X]` and $t_0 < t_1$ strictness holds
   (`Papers.«arxiv-2408.10180».lpSubmodule_top_lt_intervalBMOSubmodule`).
2. **Remark 15 (lines 313–319)**: $\phi(t) = \max\{\log(1/t), 1/\log(t e^2)\}$ has a
   non-integrable $1/(t - e^{-2})$ interior pole at $t = e^{-2} \in (0, 1)$, so
   $\phi \notin L^1_{\mathrm{loc}}(0, 1)$ and $\phi \notin BMO(0, 1; \mathbb{R})$
   (`Papers.«arxiv-2408.10180».not_locallyIntegrableOn_johnsonNeugebauerFun`,
   `Papers.«arxiv-2408.10180».not_memIntervalBMO_johnsonNeugebauerFun`); non-inclusion holds at
   $p = \infty$ (`Papers.«arxiv-2408.10180».not_intervalBMOSubmodule_le_lpSubmodule_top`).
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Mosna's logarithmic BMO benchmark and strict $L^\infty \subsetneq BMO$ inclusion -/

section MosnaAndLInfty

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Logarithmic BMO benchmark $\phi(t) = (\log t) x$ on $(0, 1)$. -/
noncomputable def logVec (x : X) (t : ℝ) : X := Real.log t • x

lemma logVec_def (x : X) (t : ℝ) : logVec x t = Real.log t • x := by rfl

@[simp, grind =] theorem logVec_apply (x : X) (t : ℝ) : logVec x t = Real.log t • x := by rfl

@[simp] theorem logVec_zero_right : logVec (0 : X) = 0 := by ext; simp

/-- Affine-rescaled logarithmic BMO benchmark $t \mapsto \log((t - t_0)/(t_1 - t_0)) x$ on
$(t_0, t_1)$. -/
noncomputable def intervalLogVec (t₀ t₁ : ℝ) (x : X) (t : ℝ) : X :=
  Real.log ((t - t₀) / (t₁ - t₀)) • x

lemma intervalLogVec_def (t₀ t₁ : ℝ) (x : X) (t : ℝ) :
    intervalLogVec t₀ t₁ x t = Real.log ((t - t₀) / (t₁ - t₀)) • x := by rfl

@[simp, grind =] theorem intervalLogVec_apply (t₀ t₁ : ℝ) (x : X) (t : ℝ) :
    intervalLogVec t₀ t₁ x t = Real.log ((t - t₀) / (t₁ - t₀)) • x := by rfl

@[simp] theorem intervalLogVec_zero_right (t₀ t₁ : ℝ) : intervalLogVec t₀ t₁ (0 : X) = 0 := by
  ext; simp

@[simp] theorem intervalLogVec_zero_one (x : X) : intervalLogVec 0 1 x = logVec x := by
  ext; simp [sub_zero]

theorem intervalLogVec_eq_neg_intervalLogInvPowVec_one (t₀ t₁ : ℝ) (x : X) :
    intervalLogVec t₀ t₁ x = -intervalLogInvPowVec 1 t₀ t₁ x := by
  ext t
  rw [intervalLogVec_apply, Pi.neg_apply, intervalLogInvPowVec_apply, Real.rpow_one,
    ← inv_div, Real.log_inv, neg_smul]

theorem logVec_eq_neg_logInvPowVec_one (x : X) : logVec x = -logInvPowVec 1 x := by
  rw [← intervalLogVec_zero_one, ← intervalLogInvPowVec_zero_one,
    intervalLogVec_eq_neg_intervalLogInvPowVec_one]

theorem stronglyMeasurable_intervalLogVec (t₀ t₁ : ℝ) (x : X) :
    StronglyMeasurable (intervalLogVec t₀ t₁ x) :=
  intervalLogVec_eq_neg_intervalLogInvPowVec_one t₀ t₁ x ▸
    (stronglyMeasurable_intervalLogInvPowVec 1 t₀ t₁ x).neg

theorem stronglyMeasurable_logVec (x : X) : StronglyMeasurable (logVec x) :=
  intervalLogVec_zero_one x ▸ stronglyMeasurable_intervalLogVec 0 1 x

theorem memLp_intervalLogVec {r : ℝ} (hr : 1 ≤ r) (t₀ t₁ : ℝ) (x : X) :
    MemLp (intervalLogVec t₀ t₁ x) (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) :=
  intervalLogVec_eq_neg_intervalLogInvPowVec_one t₀ t₁ x ▸
    (memLp_intervalLogInvPowVec zero_lt_one hr t₀ t₁ x).neg

theorem locallyIntegrableOn_intervalLogVec (t₀ t₁ : ℝ) (x : X) :
    LocallyIntegrableOn (intervalLogVec t₀ t₁ x) (Ioo t₀ t₁) := by
  have h1 := memLp_intervalLogVec le_rfl t₀ t₁ x
  rw [ENNReal.ofReal_one] at h1
  exact locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp (locallyMemLpOn_of_memLp h1)

theorem locallyIntegrableOn_logVec (x : X) : LocallyIntegrableOn (logVec x) (Ioo 0 1) :=
  intervalLogVec_zero_one x ▸ locallyIntegrableOn_intervalLogVec 0 1 x

/-- For $t_0 < t_1$ and $x \ne 0$, the logarithmic benchmark `intervalLogVec t₀ t₁ x` does not
belong to $L^\infty(t_0, t_1; X)$. -/
theorem not_memLp_top_intervalLogVec {t₀ t₁ : ℝ} {x : X} (ht : t₀ < t₁) (hx : x ≠ 0) :
    ¬ MemLp (intervalLogVec t₀ t₁ x) ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  intro htop
  rw [intervalLogVec_eq_neg_intervalLogInvPowVec_one] at htop
  have hpos : MemLp (intervalLogInvPowVec 1 t₀ t₁ x) ⊤ (volume.restrict (Ioo t₀ t₁)) := by
    simpa using htop.neg
  exact not_memKR_intervalLogInvPowVec_of_lt (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) ht hx (memKR_of_memLp_top (by norm_num) hpos)

/-- For $x \ne 0$, $\phi(t) = (\log t) x$ does not belong to $L^\infty(0, 1; X)$. -/
theorem not_memLp_top_logVec {x : X} (hx : x ≠ 0) :
    ¬ MemLp (logVec x) ⊤ (volume.restrict (Ioo 0 1)) :=
  intervalLogVec_zero_one x ▸ not_memLp_top_intervalLogVec zero_lt_one hx

/-- Mosna's auxiliary oscillation function
$\eta(\varepsilon) = \frac{2}{e}((\varepsilon - 1)\varepsilon^{\varepsilon / (\varepsilon - 1)}
- e \varepsilon \log \varepsilon) / (\varepsilon - 1)^2$ giving the mean oscillation of $\log$ on
$[a, a\varepsilon]$. -/
noncomputable def mosnaEta (ε : ℝ) : ℝ :=
  (2 / Real.exp 1) *
    (((ε - 1) * ε ^ (ε / (ε - 1)) - Real.exp 1 * (ε * Real.log ε)) / (ε - 1) ^ 2)

lemma mosnaEta_def (ε : ℝ) :
    mosnaEta ε = (2 / Real.exp 1) *
      (((ε - 1) * ε ^ (ε / (ε - 1)) - Real.exp 1 * (ε * Real.log ε)) / (ε - 1) ^ 2) := by rfl

private lemma mosnaEta_eq_exp_form {ε : ℝ} (hε : 1 < ε) :
    mosnaEta ε = (2 / Real.exp 1) * ((ε / (ε - 1)) *
      (Real.exp (Real.log ε / (ε - 1)) - Real.exp 1 * (Real.log ε / (ε - 1)))) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hε1 : 0 < ε - 1 := sub_pos.mpr hε
  have hrpow : ε ^ (ε / (ε - 1)) = ε * Real.exp (Real.log ε / (ε - 1)) := by
    rw [Real.rpow_def_of_pos hε0,
      show Real.log ε * (ε / (ε - 1)) = Real.log ε + Real.log ε / (ε - 1) by
        field_simp [hε1.ne']; ring,
      Real.exp_add, Real.exp_log hε0]
  rw [mosnaEta_def, hrpow]
  field_simp [hε1.ne', (Real.exp_pos 1).ne']

/-- For every $\varepsilon > 1$, Mosna's oscillation function satisfies
$\eta(\varepsilon) \le 2 / e$. -/
theorem mosnaEta_le_two_div_exp_one {ε : ℝ} (hε : 1 < ε) : mosnaEta ε ≤ 2 / Real.exp 1 := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hε1 : 0 < ε - 1 := sub_pos.mpr hε
  let u := Real.log ε
  have hu : 0 < u := Real.log_pos hε
  let t := u / (ε - 1)
  have ht0 : 0 < t := div_pos hu hε1
  have ht1 : t < 1 := (div_lt_one hε1).mpr <| by
    have hlt := Real.add_one_lt_exp hu.ne'
    rw [Real.exp_log hε0] at hlt
    linarith
  have hconv_step : Real.exp t - Real.exp 1 * t ≤ 1 - t := by
    have hc := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ))
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hc
    have hmul := mul_le_mul_of_nonneg_right hc (Real.exp_pos 1).le
    rw [show -(1 - t) = t - 1 by ring, ← Real.exp_add, sub_add_cancel, add_mul, mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  have hlin_step : 1 - t ≤ (ε - 1) / ε := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) hε0.le
    rw [show Real.exp (-u) * ε = Real.exp (-u) * Real.exp u by rw [Real.exp_log hε0],
      ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [le_div_iff₀ hε0]
    nlinarith [div_mul_cancel₀ u hε1.ne']
  rw [mosnaEta_eq_exp_form hε]
  have hprod : (ε / (ε - 1)) * (Real.exp t - Real.exp 1 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hconv_step.trans hlin_step) (by positivity)).trans_eq
      (by field_simp [hε0.ne', hε1.ne'])
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (mul_one _)

/-- As $\varepsilon \to \infty$, Mosna's oscillation function converges to $2 / e$. -/
theorem tendsto_mosnaEta_atTop : Tendsto mosnaEta atTop (𝓝 (2 / Real.exp 1)) := by
  have ht : Tendsto (fun ε : ℝ ↦ Real.log ε / (ε - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hfrac : Tendsto (fun ε : ℝ ↦ ε / (ε - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun ε : ℝ ↦ (1 - ε⁻¹)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
      (tendsto_const_nhds.sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    simp only [sub_zero, inv_one] at hinv
    exact hinv.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun ε hε ↦ by
      field_simp [(zero_lt_one.trans hε).ne', (sub_pos.mpr hε).ne'])
  have hexp : Tendsto (fun ε : ℝ ↦
      Real.exp (Real.log ε / (ε - 1)) - Real.exp 1 * (Real.log ε / (ε - 1))) atTop (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).comp ht |>.sub (ht.const_mul (Real.exp 1))
  exact (by simpa using (hfrac.mul hexp).const_mul (2 / Real.exp 1) :
    Tendsto (fun ε : ℝ ↦ (2 / Real.exp 1) * ((ε / (ε - 1)) *
      (Real.exp (Real.log ε / (ε - 1)) - Real.exp 1 * (Real.log ε / (ε - 1)))))
      atTop (𝓝 (2 / Real.exp 1))).congr'
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ hε ↦ (mosnaEta_eq_exp_form hε).symm)

section BanachLogVec

variable [CompleteSpace X]

/-- For $a > 0$, $\varepsilon > 1$, and $x$ in a Banach space $X$, the mean oscillation of
$\phi(s) = (\log s) x$ on $[a, a\varepsilon]$ equals $\|x\| \eta(\varepsilon)$. -/
theorem setAverage_norm_logVec_sub_intervalAvg_mul {a ε : ℝ} (ha : 0 < a) (hε : 1 < ε) (x : X) :
    (a * ε - a)⁻¹ * ∫ s in Icc a (a * ε), ‖logVec x s - intervalAvg a (a * ε) (logVec x)‖ =
      ‖x‖ * mosnaEta ε := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hε1 : 0 < ε - 1 := sub_pos.mpr hε
  have hab : a < a * ε := lt_mul_of_one_lt_right ha hε
  have hlen_pos : 0 < a * ε - a := sub_pos.mpr hab
  let m : ℝ := Real.log a + ε * Real.log ε / (ε - 1) - 1
  have hint_log_Icc : ∫ s in Icc a (a * ε), Real.log s = (a * ε - a) * m := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      integral_log, Real.log_mul ha.ne' hε0.ne']
    dsimp [m]; field_simp [hε1.ne']; ring
  have havg : intervalAvg a (a * ε) (logVec x) = m • x := by
    rw [intervalAvg_def]
    simp_rw [logVec_apply]
    rw [integral_smul_const, hint_log_Icc, smul_smul, inv_mul_cancel_left₀ hlen_pos.ne']
  let s₀ : ℝ := Real.exp m
  have hu : 0 < Real.log ε := Real.log_pos hε
  have hs₀_gt_a : a < s₀ := by
    rw [← Real.exp_log ha]
    refine Real.exp_lt_exp.mpr ?_
    have hmul := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')) hε0
    rw [show Real.exp (-Real.log ε) * ε = Real.exp (-Real.log ε) * Real.exp (Real.log ε) by
      rw [Real.exp_log hε0], ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hdiv : 1 < ε * Real.log ε / (ε - 1) := (one_lt_div hε1).mpr (by nlinarith)
    dsimp [m]; linarith
  have hs₀_lt_b : s₀ < a * ε := by
    rw [← Real.exp_log (mul_pos ha hε0), Real.log_mul ha.ne' hε0.ne']
    refine Real.exp_lt_exp.mpr ?_
    have hlt := Real.add_one_lt_exp hu.ne'
    rw [Real.exp_log hε0] at hlt
    have hdiv : Real.log ε / (ε - 1) < 1 := (div_lt_one hε1).mpr (by linarith)
    have hm_eq : m = Real.log a + Real.log ε + (Real.log ε / (ε - 1) - 1) := by
      dsimp [m]; field_simp [hε1.ne']; ring
    linarith
  have hint_log {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) : IntervalIntegrable Real.log volume p q :=
    (ContinuousOn.log continuousOn_id fun s hs ↦ by
      rw [uIcc_of_le hpq] at hs; exact (ha.trans_le (hp.trans hs.1)).ne').intervalIntegrable
  have hint_log_sub {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) :
      IntervalIntegrable (fun s : ℝ ↦ Real.log s - m) volume p q :=
    (hint_log hp hpq).sub intervalIntegrable_const
  have hint_zero : ∫ s in a..(a * ε), (Real.log s - m) = 0 := by
    rw [intervalIntegral.integral_sub (hint_log le_rfl hab.le) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hab.le,
      ← integral_Icc_eq_integral_Ioc, hint_log_Icc, sub_self]
  have hsplit_signed := intervalIntegral.integral_add_adjacent_intervals
    (hint_log_sub le_rfl hs₀_gt_a.le) (hint_log_sub hs₀_gt_a.le hs₀_lt_b.le)
  have hsplit_abs := intervalIntegral.integral_add_adjacent_intervals
    (hint_log_sub le_rfl hs₀_gt_a.le).norm (hint_log_sub hs₀_gt_a.le hs₀_lt_b.le).norm
  simp only [Real.norm_eq_abs] at hsplit_abs
  have habs_left : ∫ s in a..s₀, |Real.log s - m| = -(∫ s in a..s₀, (Real.log s - m)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hs₀_gt_a.le] at hs
    exact abs_of_nonpos (sub_nonpos.mpr (Real.log_exp m ▸ Real.log_le_log (ha.trans_le hs.1) hs.2))
  have habs_right : ∫ s in s₀..(a * ε), |Real.log s - m| = ∫ s in s₀..(a * ε), (Real.log s - m) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hs₀_lt_b.le] at hs
      exact abs_of_nonneg
        (sub_nonneg.mpr (Real.log_exp m ▸ Real.log_le_log (ha.trans hs₀_gt_a) hs.1))
  have hleft_eval : -(∫ s in a..s₀, (Real.log s - m)) = s₀ - a * (ε * Real.log ε / (ε - 1)) := by
    rw [intervalIntegral.integral_sub (hint_log le_rfl hs₀_gt_a.le) intervalIntegrable_const,
      integral_log, intervalIntegral.integral_const, smul_eq_mul,
      show Real.log s₀ = m from Real.log_exp m]
    have hm_sub : m - Real.log a + 1 = ε * Real.log ε / (ε - 1) := by dsimp [m]; ring
    linear_combination -a * hm_sub
  have hs₀_val : s₀ = a * Real.exp (Real.log ε / (ε - 1)) * ε / Real.exp 1 := by
    dsimp [s₀, m]
    rw [show Real.log a + ε * Real.log ε / (ε - 1) - 1 =
        Real.log a + (Real.log ε / (ε - 1) + Real.log ε) - 1 by field_simp [hε1.ne']; ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log ha, Real.exp_log hε0]
    ring
  have habs_total : ∫ s in a..(a * ε), |Real.log s - m| = (a * ε - a) * mosnaEta ε := by
    have hr_eq : ∫ s in s₀..(a * ε), (Real.log s - m) = -(∫ s in a..s₀, (Real.log s - m)) := by
      linarith [hsplit_signed, hint_zero]
    rw [← hsplit_abs, habs_left, habs_right, hr_eq, hleft_eval, hs₀_val, mosnaEta_eq_exp_form hε]
    field_simp [hε1.ne', (Real.exp_pos 1).ne']; ring
  have hcongr_norm : (∫ s in Icc a (a * ε), ‖logVec x s - intervalAvg a (a * ε) (logVec x)‖) =
      (∫ s in a..(a * ε), |Real.log s - m|) * ‖x‖ := by
    rw [havg, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [logVec_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [hcongr_norm, habs_total]
  field_simp [hlen_pos.ne']

private lemma memIntervalBMO_and_le_logVec (x : X) :
    MemIntervalBMO 0 1 (logVec x) ∧
      intervalBMOSeminorm 0 1 (logVec x) ≤ (2 / Real.exp 1) * ‖x‖ := by
  refine memIntervalBMO_and_intervalBMOSeminorm_le_of_forall_Icc
    (locallyIntegrableOn_logVec x) (by positivity) fun a b ha hab _ ↦ ?_
  have hε : 1 < b / a := (one_lt_div ha).mpr hab
  rw [← mul_div_cancel₀ b ha.ne', setAverage_norm_logVec_sub_intervalAvg_mul ha hε x, mul_comm]
  exact mul_le_mul_of_nonneg_right (mosnaEta_le_two_div_exp_one hε) (norm_nonneg x)

/-- For every $x$ in a Banach space $X$, $\phi(t) = (\log t) x$ belongs to $BMO(0, 1; X)$. -/
theorem memIntervalBMO_logVec (x : X) : MemIntervalBMO 0 1 (logVec x) :=
  (memIntervalBMO_and_le_logVec x).1

/-- Exact evaluation of the interval BMO seminorm of $\phi(t) = (\log t) x$ on $(0, 1)$:
$[\phi]_{BMO(0, 1; X)} = (2 / e) \|x\|$. -/
theorem intervalBMOSeminorm_logVec (x : X) :
    intervalBMOSeminorm 0 1 (logVec x) = (2 / Real.exp 1) * ‖x‖ := by
  refine le_antisymm (memIntervalBMO_and_le_logVec x).2 ?_
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const two_pos
  have hlim : Tendsto (fun n : ℕ ↦ ‖x‖ * mosnaEta (((n : ℝ) + 3) / 2))
      atTop (𝓝 ((2 / Real.exp 1) * ‖x‖)) := by
    simpa [mul_comm] using (tendsto_mosnaEta_atTop.comp hseq).const_mul ‖x‖
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  let a : ℝ := 1 / ((n : ℝ) + 3)
  let ε : ℝ := ((n : ℝ) + 3) / 2
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have ha : 0 < a := div_pos zero_lt_one hn3
  have hε : 1 < ε := by
    dsimp [ε]; rw [one_lt_div two_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have haε : a * ε = 1 / 2 := by dsimp [a, ε]; field_simp [hn3.ne']
  have hle := setAverage_norm_sub_intervalAvg_le_intervalBMOSeminorm (memIntervalBMO_logVec x)
    ha (lt_mul_of_one_lt_right ha hε) (by rw [haε]; norm_num)
  rwa [setAverage_norm_logVec_sub_intervalAvg_mul ha hε x] at hle

/-- Exact extended-nonnegative interval BMO seminorm of $\phi(t) = (\log t) x$ on $(0, 1)$. -/
theorem intervalBMOENorm_logVec (x : X) :
    intervalBMOENorm 0 1 (logVec x) = ENNReal.ofReal ((2 / Real.exp 1) * ‖x‖) := by
  rw [← (memIntervalBMO_logVec x).ofReal_intervalBMOSeminorm, intervalBMOSeminorm_logVec]

end BanachLogVec

/-- Exact extended-nonnegative interval BMO seminorm of `intervalLogVec t₀ t₁ x` for $t_0 < t_1$. -/
theorem intervalBMOENorm_intervalLogVec [CompleteSpace X] {t₀ t₁ : ℝ} (ht : t₀ < t₁) (x : X) :
    intervalBMOENorm t₀ t₁ (intervalLogVec t₀ t₁ x) = ENNReal.ofReal ((2 / Real.exp 1) * ‖x‖) :=
  (intervalBMOENorm_comp_affine ht (logVec x)).trans (intervalBMOENorm_logVec x)

/-- Exact real interval BMO seminorm of `intervalLogVec t₀ t₁ x` for $t_0 < t_1$:
$[\log((\cdot - t_0)/(t_1 - t_0)) x]_{BMO(t_0, t_1; X)} = (2 / e) \|x\|$. -/
theorem intervalBMOSeminorm_intervalLogVec [CompleteSpace X] {t₀ t₁ : ℝ} (ht : t₀ < t₁) (x : X) :
    intervalBMOSeminorm t₀ t₁ (intervalLogVec t₀ t₁ x) = (2 / Real.exp 1) * ‖x‖ := by
  rw [intervalBMOSeminorm_def, intervalBMOENorm_intervalLogVec ht x,
    ENNReal.toReal_ofReal (by positivity)]

/-- For any Banach space $X$, $t_0, t_1 \in \mathbb{R}$, and $x \in X$, `intervalLogVec t₀ t₁ x`
belongs to $BMO(t_0, t_1; X)$. -/
theorem memIntervalBMO_intervalLogVec [CompleteSpace X] (t₀ t₁ : ℝ) (x : X) :
    MemIntervalBMO t₀ t₁ (intervalLogVec t₀ t₁ x) := by
  refine memIntervalBMO_iff.mpr ⟨locallyIntegrableOn_intervalLogVec t₀ t₁ x, ?_⟩
  rcases lt_or_ge t₀ t₁ with ht | ht
  · rw [intervalBMOENorm_intervalLogVec ht x]; exact ENNReal.ofReal_lt_top
  · rw [intervalBMOENorm_of_ge ht]; exact ENNReal.zero_lt_top

variable (X) in
/-- On a nontrivial Banach space $X$ with $t_0 < t_1$, the inclusion
$L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X)$ is strict. -/
theorem lpSubmodule_top_lt_intervalBMOSubmodule [CompleteSpace X] [Nontrivial X]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) < intervalBMOSubmodule X t₀ t₁ := by
  refine lt_of_le_not_ge (lpSubmodule_top_le_intervalBMOSubmodule X t₀ t₁) fun hge ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let F : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
    AEEqFun.mk (intervalLogVec t₀ t₁ x)
      (stronglyMeasurable_intervalLogVec t₀ t₁ x).aestronglyMeasurable
  have hF_bmo : F ∈ intervalBMOSubmodule X t₀ t₁ :=
    mem_intervalBMOSubmodule_iff.mpr <|
      (memIntervalBMO_intervalLogVec t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm
  exact not_memLp_top_intervalLogVec ht hx
    ((Lp.mem_Lp_iff_memLp.mp (hge hF_bmo)).ae_eq (AEEqFun.coeFn_mk _ _))

variable (X) in
/-- Erratum disproof: on a subsingleton normed space, $L^\infty(t_0, t_1; X) = BMO(t_0, t_1; X)$,
showing that `[Nontrivial X]` is necessary for strictness. -/
theorem lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton [Subsingleton X] (t₀ t₁ : ℝ) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) = intervalBMOSubmodule X t₀ t₁ := by
  ext f
  have hf0 : f = 0 := AEEqFun.ext
    ((EventuallyEq.of_eq (funext fun t ↦ Subsingleton.elim (f t) 0)).trans AEEqFun.coeFn_zero.symm)
  subst hf0
  exact ⟨fun _ ↦ (intervalBMOSubmodule X t₀ t₁).zero_mem,
    fun _ ↦ (Lp.LpSubmodule ℝ X ⊤ _).zero_mem⟩

end MosnaAndLInfty

/-! ### Johnson–Neugebauer interior-pole disproof and $p = \infty$ non-inclusion -/

section JohnsonNeugebauer

/-- The function $\phi(t) = \max\{\log(1/t), 1/\log(t e^2)\}$ cited on $(0, 1)$ in the
Johnson–Neugebauer remark. -/
noncomputable def johnsonNeugebauerFun (t : ℝ) : ℝ :=
  max (Real.log (1 / t)) (1 / Real.log (t * Real.exp 2))

lemma johnsonNeugebauerFun_def (t : ℝ) :
    johnsonNeugebauerFun t = max (Real.log (1 / t)) (1 / Real.log (t * Real.exp 2)) := by rfl

@[simp, grind =] theorem johnsonNeugebauerFun_apply (t : ℝ) :
    johnsonNeugebauerFun t = max (Real.log (1 / t)) (1 / Real.log (t * Real.exp 2)) := by rfl

/-- Erratum disproof: $\phi(t) = \max\{\log(1/t), 1/\log(t e^2)\}$ is **not** locally integrable
on $(0, 1)$ because $\log(t e^2)$ vanishes linearly at $t = e^{-2} \in (0, 1)$. -/
theorem not_locallyIntegrableOn_johnsonNeugebauerFun :
    ¬ LocallyIntegrableOn johnsonNeugebauerFun (Ioo 0 1) := by
  intro hloc
  let c := Real.exp (-2)
  have hc_pos : 0 < c := Real.exp_pos (-2)
  have hc_mul : c * Real.exp 2 = 1 := by dsimp [c]; rw [← Real.exp_add]; norm_num
  have h2c_lt : 2 * c < 1 := by
    have h3 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    nlinarith
  have hint_Icc : IntegrableOn johnsonNeugebauerFun (Icc c (2 * c)) :=
    (locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed).mp hloc (Icc c (2 * c))
      (fun t ht ↦ ⟨hc_pos.trans_le ht.1, ht.2.trans_lt h2c_lt⟩) isCompact_Icc
  have hint_Ioc : IntegrableOn (fun t ↦ Real.exp 2 * johnsonNeugebauerFun t) (Ioc c (2 * c)) :=
    (hint_Icc.mono_set Ioc_subset_Icc_self).const_mul (Real.exp 2)
  have hsub_inv : IntegrableOn (fun t ↦ (t - c)⁻¹) (Ioc c (2 * c)) := by
    refine hint_Ioc.mono' ((measurable_id.sub_const c).inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htc : 0 < t - c := sub_pos.mpr ht.1
    have hte : 1 < t * Real.exp 2 := by nlinarith [Real.exp_pos 2]
    have hlog_pos : 0 < Real.log (t * Real.exp 2) := Real.log_pos hte
    have hlog_le : Real.log (t * Real.exp 2) ≤ Real.exp 2 * (t - c) := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hte)]
    rw [Real.norm_of_nonneg (inv_pos.mpr htc).le]
    calc (t - c)⁻¹ = Real.exp 2 * (1 / (Real.exp 2 * (t - c))) := by
            field_simp [(Real.exp_pos 2).ne']
      _ ≤ Real.exp 2 * (1 / Real.log (t * Real.exp 2)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlog_pos hlog_le)
              (Real.exp_pos 2).le
      _ ≤ Real.exp 2 * johnsonNeugebauerFun t :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos 2).le
  have hintv : IntervalIntegrable (fun t ↦ (t - c)⁻¹) volume c (2 * c) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hsub_inv
  rw [intervalIntegrable_sub_inv_iff] at hintv
  rcases hintv with h_eq | h_notMem
  · linarith
  · exact h_notMem (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)

/-- Erratum disproof: $\phi(t) = \max\{\log(1/t), 1/\log(t e^2)\}$ does **not** belong to
$BMO(0, 1; \mathbb{R})$. -/
theorem not_memIntervalBMO_johnsonNeugebauerFun : ¬ MemIntervalBMO 0 1 johnsonNeugebauerFun :=
  fun h ↦ not_locallyIntegrableOn_johnsonNeugebauerFun h.locallyIntegrableOn

/-- Erratum repair at $p = \infty$: on any nontrivial Banach space $X$ with $t_0 < t_1$,
$BMO(t_0, t_1; X) \not\subseteq L^\infty(t_0, t_1; X)$. -/
theorem not_intervalBMOSubmodule_le_lpSubmodule_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ¬ intervalBMOSubmodule X t₀ t₁ ≤ Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) :=
  (lpSubmodule_top_lt_intervalBMOSubmodule X ht).not_ge

end JohnsonNeugebauer

end Papers.arxiv_2408_10180
