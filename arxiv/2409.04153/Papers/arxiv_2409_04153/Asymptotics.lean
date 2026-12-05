module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotics of the Optimal Response of Player 2 ($N \to \infty$)

This module formalizes the continuous-time asymptotic analysis ($N \to \infty$, with time
$t = n / N \in (0, 1]$) from Section 2 and Section 5 of Ramsey (`arXiv:2409.04153v1`):

1. **Continuous-time arrival densities and one-step rewards**:
   - Rank-1 arrival density $g(s; t) = \frac{t}{s^2}$, survival identity
     $1 - \int_t^1 \frac{t}{s^2}\,ds = t$, and one-step expected reward
     $z(t) = \int_t^1 \frac{t}{s^2} s\,ds = -t \ln t$, with threshold $t^\ast = e^{-1}$ solving
     $z(t^\ast) = t^\ast$.
   - Rank-$\le 2$ arrival density $h(s; t) = \frac{2t^2}{s^3}$, one-step expected reward
     $y(t) = \int_t^1 \frac{2t^2}{s^3} \frac{s}{2}\,ds = t(1 - t)$, and survival identity
     $1 - \int_t^1 \frac{2t^2}{s^3}\,ds = t^2$.
2. **Asymptotic Bayesian belief updating and OSLA threshold**:
   - Asymptotic belief update
     $p_{m+1} = \frac{s_{m+1} p_m + s_m (1 - p_m)}{s_{m+1} p_m + 2s_m (1 - p_m)}$,
     strict increase $p_m < p_{m+1} < 1$, and strict lower bound $p_m > \frac{m}{m+1}$ for $m \ge 2$
     along strictly increasing arrival times $0 < s_1 < s_2 < \dots < s_m$.
   - One-step continuation reward
     $w(t, p) = p z(t) + (1 - p) y(t) =
     \int_t^1 \left(\frac{p t}{s} + \frac{(1 - p)t^2}{s^2}\right) ds =
     t[(1 - p)(1 - t) - p \ln t]$.
   - OSLA threshold $q(t) = \frac{1 - t}{2 - t + \ln t}$, stopping equivalence
     $w(t, p) \le p t \iff q(t) \le p$ on $[e^{-1}, 1]$, derivative
     $q'(t) = -\frac{\ln t + 1/t}{(2 - t + \ln t)^2} < 0$, and first-candidate acceptance condition
     $\frac{1}{2} \ge q(t) \iff t \ge -\ln t \iff t \ge e^{-t}$.
3. **Asymptotic candidate-count thresholds $t_m$**:
   - Near-optimal one-step reward
     $w^a(t, m) = \frac{m z(t) + y(t)}{m + 1} = \frac{t(-m \ln t + 1 - t)}{m + 1}$
     and stopping condition $-\ln t \le \frac{m - 1 + t}{m}$.
   - Existence, uniqueness, strict decrease $t_{m+1} < t_m$, and limit
     $\lim_{m \to \infty} t_m = e^{-1}$ for the root $t_m \in (e^{-1}, 1)$ (`asympThreshold m`) of
     $-\ln t_m = \frac{m - 1 + t_m}{m}$.
4. **Revealed-rank upper bound (Section 5.1)**:
   - Value functions $u(t, 1) = -t \ln t$, $u(t, 2)$, and $u(t, -1)$ with constants
     $c_1 = 1 - t_1 - \frac{1}{2}t_1^2$, $c_2 = t_1 + t_1^2 + \frac{t_1^3}{3} - 1$,
     $c_3 = \frac{3t_1^2 + 2t_1^3 - 5}{6}$, and $t_0^u = \exp(c_3 - 1)$.
   - Disproof of the intermediate display $w(t, 0) = \frac{z(t) + y(t)}{2}$ in Equation (29) for
     $t \in [t_1, 1)$, repaired identity $u(t, 2) = w(t, 0) = y(t) = t(1 - t)$ on $[t_1, 1]$, and
     verification of the integral equations (30)–(34).
5. **Memory-limited lower bound, Example 3 ($k = 1$), and Poisson truncation bound (Section 5.2)**:
   - Boundary value identity $v^k(t, k) = \frac{(k^2 + k + 1)t_{k+1} - t_{k+1}^2}{(k + 1)^2}$ for
     $t \in [e^{-1}, t_{k+1})$.
   - Closed-form integral derivations for $k = 1$ (Example 3) across $[t_1, 1]$, $[t_2, t_1)$,
     $[e^{-1}, t_2)$, and $[t_0^1, e^{-1})$ with constants $c_1, \dots, c_6$ and
     $t_0^1 = e^{-1 + c_6}$.
   - Poisson parameter $\lambda_k = 2(1 + \ln t_{k+1}) = \frac{2(1 - t_{k+1})}{k + 1}$ and the
     memory-truncation error bound
     $\frac{k t_{k+1} + t_{k+1}^2}{(k + 1)^2}
     \left(1 - \sum_{i=0}^{k+1} \frac{e^{-\lambda_k}\lambda_k^i}{i!}\right)$.

## Main declarations

* `Papers.arxiv_2409_04153.asympRank1Density`, `Papers.arxiv_2409_04153.asympRank2Density`,
  `Papers.arxiv_2409_04153.asympZ`, `Papers.arxiv_2409_04153.asympY`
* `Papers.arxiv_2409_04153.asympBayesUpdate`, `Papers.arxiv_2409_04153.asympHistoryBelief`,
  `Papers.arxiv_2409_04153.asympW`, `Papers.arxiv_2409_04153.asympQ`
* `Papers.arxiv_2409_04153.asympApproxW`, `Papers.arxiv_2409_04153.asympThreshold`
* `Papers.arxiv_2409_04153.upperU1`, `Papers.arxiv_2409_04153.upperC1`,
  `Papers.arxiv_2409_04153.upperC2`, `Papers.arxiv_2409_04153.upperC3`,
  `Papers.arxiv_2409_04153.upperT0`, `Papers.arxiv_2409_04153.upperU2`,
  `Papers.arxiv_2409_04153.upperUNeg1`
* `Papers.arxiv_2409_04153.memTruncBoundaryVal`, `Papers.arxiv_2409_04153.ex3C1`,
  `Papers.arxiv_2409_04153.ex3C2`, `Papers.arxiv_2409_04153.ex3C3`,
  `Papers.arxiv_2409_04153.ex3C4`, `Papers.arxiv_2409_04153.ex3C5`,
  `Papers.arxiv_2409_04153.ex3C6`, `Papers.arxiv_2409_04153.ex3T0`,
  `Papers.arxiv_2409_04153.poissonParam`, `Papers.arxiv_2409_04153.poissonTailBound`,
  `Papers.arxiv_2409_04153.memTruncErrorBound`

## Source correspondence

* `\label{tm3}`, `\label{tm6}` (`sec_inc.tex`, lines 393, 397):
  `one_sub_integral_asympRank1Density`, `integral_asympRank1Density_mul_self`,
  `asympZ_eq_self_iff`.
* `\label{yt}`, `\label{tm8}` (`sec_inc.tex`, lines 520, 526):
  `integral_asympRank2Density_mul_half`, `one_sub_integral_asympRank2Density`.
* `\label{sec5}`, `\label{asymp3}`–`\label{asymp6}` (`sec_inc.tex`, lines 1159–1222):
  `asympBayesUpdate`, `lt_asympBayesUpdate`, `div_succ_lt_asympHistoryBelief`,
  `integral_asympW`, `asympW_eq`, `asympW_le_mul_iff`, `hasDerivAt_asympQ`,
  `strictAntiOn_asympQ`, `asympQ_le_half_iff_exp_neg_le`.
* `\label{upper}`, `\label{upper1}`–`\label{upper6}` (`sec_inc.tex`, lines 1224–1278):
  `asympW_zero_ne_avg`, `asympW_zero_ne_avg_at_t1`, `upperU2_eq_asympW_zero`,
  `upperU2_integral_eq`, `upperUNeg1_integral_ge_t1`, `upperUNeg1_integral_lt_t1`,
  `upperUNeg1_integral_pre_threshold`, `upperUNeg1_at_upperT0`.
* `\label{lower}`, `\label{k11}`–`\label{k41part2}`, `\label{bound1}`–`\label{bound5}`
  (`sec_inc.tex`, lines 1279–1568): `asympThreshold`, `neg_log_asympThreshold`,
  `asympThreshold_succ_lt`, `tendsto_asympThreshold_atTop`,
  `asympApproxW_at_asympThreshold_succ`, `ex3_v1_neg1_ge_t1`, `ex3_v1_zero_t2_to_t1_raw`,
  `ex3_v1_zero_t2_to_t1`, `ex3_v1_neg1_t2_to_t1`, `ex3_v1_zero_exp_to_t2`,
  `ex3_v1_neg1_exp_to_t2`, `ex3_v1_neg1_pre_threshold`, `ex3_v1_neg1_at_ex3T0`,
  `poissonParam_eq`, `asympThreshold_sub_memTruncBoundaryVal`, `pre_threshold_gap_propagation`.

## Formalization Notes

* In Section 5.1, Equation (`\label{upper1}`, `sec_inc.tex`, line 1239), the displayed formula
  chains $u(t, 2) = w(t, 0)$ with $\frac{z(t) + y(t)}{2} = \frac{-t \ln t + t(1 - t)}{2}$ for
  $t \ge t_1$. By the paper's definition $w(t, p) = p z(t) + (1 - p) y(t)$ (`\label{asymp4}`,
  line 1196), one has $w(t, 0) = y(t) = t(1 - t)$, whereas $\frac{z(t) + y(t)}{2} = w(t, 1/2)$.
  For all $t \in [t_1, 1)$ (in particular at $t = t_1$), $w(t, 0) \ne \frac{z(t) + y(t)}{2}$
  (`asympW_zero_ne_avg`, `asympW_zero_ne_avg_at_t1`). All subsequent equations in Section 5.1
  (`\label{upper2}`–`\label{upper6}`, lines 1244–1274) use the true value
  $u(t, 2) = w(t, 0) = y(t) = t(1 - t)$ on $[t_1, 1]$ (`upperU2_eq_asympW_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2409_04153

open Filter Set MeasureTheory intervalIntegral

/-! ### Part 1: Continuous-time arrival densities and one-step rewards -/

/-- Continuous-time density $g(s; t) = \frac{t}{s^2}$ of the arrival time $s \in [t, 1]$ of the
first object of relative rank `1` observed after time $t$. -/
noncomputable def asympRank1Density (t s : ℝ) : ℝ :=
  t / s ^ 2

@[simp, grind =]
theorem asympRank1Density_apply (t s : ℝ) :
    asympRank1Density t s = t / s ^ 2 := rfl

/-- Continuous-time density $h(s; t) = \frac{2t^2}{s^3}$ of the arrival time $s \in [t, 1]$ of the
first object of relative rank at most `2` observed after time $t$. -/
noncomputable def asympRank2Density (t s : ℝ) : ℝ :=
  2 * t ^ 2 / s ^ 3

@[simp, grind =]
theorem asympRank2Density_apply (t s : ℝ) :
    asympRank2Density t s = 2 * t ^ 2 / s ^ 3 := rfl

/-- Asymptotic expected reward $z(t) = -t \ln t$ obtained by accepting the first object of relative
rank `1` to appear after time $t$. -/
noncomputable def asympZ (t : ℝ) : ℝ :=
  -t * Real.log t

@[simp, grind =]
theorem asympZ_apply (t : ℝ) :
    asympZ t = -t * Real.log t := rfl

/-- Asymptotic expected reward $y(t) = t(1 - t)$ obtained by Player 2 from accepting the next
candidate to appear after one of relative rank `2` appears at time $t$. -/
noncomputable def asympY (t : ℝ) : ℝ :=
  t * (1 - t)

@[simp, grind =]
theorem asympY_apply (t : ℝ) :
    asympY t = t * (1 - t) := rfl

private theorem integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, (1 : ℝ) / s ^ 2) = 1 / a - 1 / b := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (1 / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    convert (hasDerivAt_inv hs0).neg using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / s ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hs.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem integral_inv_cube {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, (2 : ℝ) / s ^ 3) = 1 / a ^ 2 - 1 / b ^ 2 := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (2 / s ^ 3) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    convert (h1.inv (pow_ne_zero 2 hs0)).neg using 1
    field_simp [hs0]
  have hint : IntervalIntegrable (fun s : ℝ ↦ 2 / s ^ 3) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : s ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith [hs.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem integral_inv_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, (1 : ℝ) / s) = Real.log b - Real.log a := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt Real.log (1 / s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    simpa [one_div] using Real.hasDerivAt_log hs0
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / s) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- The probability that an object of relative rank `1` appearing at time $t \in (0, 1]$ has
absolute rank `1` is $1 - \int_t^1 \frac{t}{s^2}\,ds = t$. -/
theorem one_sub_integral_asympRank1Density {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 - (∫ s in t..1, asympRank1Density t s) = t := by
  have hcongr : (∫ s in t..1, asympRank1Density t s) = t * ∫ s in t..1, (1 : ℝ) / s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    simp [asympRank1Density_apply, div_eq_mul_inv]
  rw [hcongr, integral_inv_sq ht0 ht1]
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne]
  ring

/-- The expected reward from accepting the first object of relative rank `1` after time
$t \in (0, 1]$ is $\int_t^1 \frac{t}{s^2} s\,ds = -t \ln t = z(t)$. -/
theorem integral_asympRank1Density_mul_self {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ s in t..1, asympRank1Density t s * s) = asympZ t := by
  have hcongr :
      (∫ s in t..1, asympRank1Density t s * s) = t * ∫ s in t..1, (1 : ℝ) / s := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht1] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    simp only [asympRank1Density_apply]
    field_simp [hs0]
  rw [hcongr, integral_inv_pos ht0 ht1, Real.log_one, asympZ_apply]
  ring

/-- For $t > 0$, the threshold equation $z(t) = -t \ln t = t$ holds if and only if $t = e^{-1}$. -/
theorem asympZ_eq_self_iff {t : ℝ} (ht : 0 < t) :
    asympZ t = t ↔ t = Real.exp (-1) := by
  rw [asympZ_apply]
  have htne : t ≠ 0 := ne_of_gt ht
  constructor
  · intro h
    have hlog : Real.log t = -1 := by
      apply mul_left_cancel₀ htne
      linarith
    rw [← Real.exp_log ht, hlog]
  · rintro rfl
    rw [Real.log_exp]
    ring

/-- At $t^\ast = e^{-1}$, Player 1's asymptotic value equals $z(e^{-1}) = e^{-1}$. -/
theorem asympZ_exp_neg_one : asympZ (Real.exp (-1)) = Real.exp (-1) :=
  (asympZ_eq_self_iff (Real.exp_pos (-1))).mpr rfl

/-- Player 2's expected reward from accepting the next candidate after one of relative rank `2`
at time $t \in (0, 1]$ is $\int_t^1 \frac{2t^2}{s^3} \frac{s}{2}\,ds = t(1 - t) = y(t)$. -/
theorem integral_asympRank2Density_mul_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ s in t..1, asympRank2Density t s * (s / 2)) = asympY t := by
  have hcongr :
      (∫ s in t..1, asympRank2Density t s * (s / 2)) = t ^ 2 * ∫ s in t..1, (1 : ℝ) / s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht1] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    simp only [asympRank2Density_apply]
    field_simp [hs0]
  rw [hcongr, integral_inv_sq ht0 ht1, asympY_apply]
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne]

/-- The probability that no object appearing after time $t \in (0, 1]$ has relative rank at most
`2` is $1 - \int_t^1 \frac{2t^2}{s^3}\,ds = t^2$. -/
theorem one_sub_integral_asympRank2Density {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 - (∫ s in t..1, asympRank2Density t s) = t ^ 2 := by
  have hcongr :
      (∫ s in t..1, asympRank2Density t s) = t ^ 2 * ∫ s in t..1, (2 : ℝ) / s ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; simp [asympRank2Density_apply]; ring
  rw [hcongr, integral_inv_cube ht0 ht1]
  have htne : t ^ 2 ≠ 0 := by positivity
  field_simp [htne]; ring

/-! ### Part 2: Asymptotic Bayesian updating and OSLA threshold -/

/-- Asymptotic Bayesian update
$p_{m+1} = \frac{s_{m+1} p_m + s_m (1 - p_m)}{s_{m+1} p_m + 2 s_m (1 - p_m)}$ for the probability
that the $(m+1)$-th candidate observed by Player 2 after time $e^{-1}$ has relative rank `1`. -/
noncomputable def asympBayesUpdate (s_m s_next p : ℝ) : ℝ :=
  (s_next * p + s_m * (1 - p)) / (s_next * p + 2 * s_m * (1 - p))

@[simp, grind =]
theorem asympBayesUpdate_apply (s_m s_next p : ℝ) :
    asympBayesUpdate s_m s_next p =
      (s_next * p + s_m * (1 - p)) / (s_next * p + 2 * s_m * (1 - p)) := rfl

/-- For $0 < s_m \le s_{\text{next}}$ and $p \in [0, 1)$, the updated belief satisfies
$p < \mathrm{asympBayesUpdate}\,s_m\,s_{\text{next}}\,p$. -/
theorem lt_asympBayesUpdate {s_m s_next p : ℝ} (hs : 0 < s_m) (hsn : s_m ≤ s_next)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p < asympBayesUpdate s_m s_next p := by
  rw [asympBayesUpdate_apply]
  have h1p : 0 < 1 - p := by linarith
  have hsn_pos : 0 < s_next := lt_of_lt_of_le hs hsn
  have hden : 0 < s_next * p + 2 * s_m * (1 - p) := by positivity
  rw [lt_div_iff₀ hden]
  have hdiff :
      s_next * p + s_m * (1 - p) - p * (s_next * p + 2 * s_m * (1 - p)) =
        (s_next - s_m) * p * (1 - p) + s_m * (1 - p) ^ 2 := by ring
  have hpos : 0 < (s_next - s_m) * p * (1 - p) + s_m * (1 - p) ^ 2 := by
    have : 0 ≤ (s_next - s_m) * p * (1 - p) := by
      have : 0 ≤ s_next - s_m := by linarith
      positivity
    have : 0 < s_m * (1 - p) ^ 2 := by positivity
    linarith
  linarith

/-- For $0 < s_m \le s_{\text{next}}$ and $p \in [0, 1)$, the updated belief remains strictly
below `1`. -/
theorem asympBayesUpdate_lt_one {s_m s_next p : ℝ} (hs : 0 < s_m) (hsn : s_m ≤ s_next)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    asympBayesUpdate s_m s_next p < 1 := by
  rw [asympBayesUpdate_apply]
  have h1p : 0 < 1 - p := by linarith
  have hsn_pos : 0 < s_next := lt_of_lt_of_le hs hsn
  have hden : 0 < s_next * p + 2 * s_m * (1 - p) := by positivity
  rw [div_lt_iff₀ hden]
  have : 0 < s_m * (1 - p) := by positivity
  linarith

/-- Strict lower bound for the asymptotic update: if $0 < s_m < s_{\text{next}}$ and
$\frac{m}{m+1} \le p < 1$ with $m \ge 1$, then
$\frac{m+1}{m+2} < \mathrm{asympBayesUpdate}\,s_m\,s_{\text{next}}\,p$. -/
theorem div_succ_lt_asympBayesUpdate {s_m s_next p : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : 0 < s_m) (hsn : s_m < s_next)
    (hpm : (m : ℝ) / ((m : ℝ) + 1) ≤ p) (hp1 : p < 1) :
    ((m : ℝ) + 1) / ((m : ℝ) + 2) < asympBayesUpdate s_m s_next p := by
  rw [asympBayesUpdate_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hpm
  have h1p : 0 < 1 - p := by linarith
  have hsn_pos : 0 < s_next := lt_trans hs hsn
  have hden : 0 < s_next * p + 2 * s_m * (1 - p) := by positivity
  rw [div_lt_div_iff₀ hm2_pos hden]
  have hpm' : (m : ℝ) * (1 - p) ≤ p := by
    have := (div_le_iff₀ hm1_pos).mp hpm
    linarith
  have h1 : s_m * ((m : ℝ) * (1 - p)) < s_next * p := by
    have hle : s_m * ((m : ℝ) * (1 - p)) ≤ s_m * p :=
      mul_le_mul_of_nonneg_left hpm' (le_of_lt hs)
    have hlt : s_m * p < s_next * p := mul_lt_mul_of_pos_right hsn hp0
    exact lt_of_le_of_lt hle hlt
  linarith

/-- Iterated asymptotic belief $p_m$ given candidate arrival times `s = [s₁, ..., sₘ]` after
$e^{-1}$. -/
noncomputable def asympHistoryBelief : List ℝ → ℝ
  | [] => 0
  | s₁ :: rest =>
    (rest.foldl (fun (acc : ℝ × ℝ) s_next ↦ (s_next, asympBayesUpdate acc.1 s_next acc.2))
      (s₁, (1 : ℝ) / 2)).2

@[simp]
theorem asympHistoryBelief_nil : asympHistoryBelief [] = 0 := rfl

@[simp]
theorem asympHistoryBelief_singleton (s₁ : ℝ) : asympHistoryBelief [s₁] = 1 / 2 := rfl

@[simp]
theorem asympHistoryBelief_pair (s₁ s₂ : ℝ) :
    asympHistoryBelief [s₁, s₂] = asympBayesUpdate s₁ s₂ (1 / 2) := rfl

private theorem foldl_asympBayesUpdate_bounds :
    ∀ (rest : List ℝ) (s_cur p : ℝ) (m : ℕ),
      1 ≤ m →
      0 < s_cur →
      List.IsChain (· < ·) (s_cur :: rest) →
      (m : ℝ) / ((m : ℝ) + 1) ≤ p →
      p < 1 →
      let res :=
        (rest.foldl (fun (acc : ℝ × ℝ) s_next ↦ (s_next, asympBayesUpdate acc.1 s_next acc.2))
          (s_cur, p)).2
      (rest ≠ [] → ((m + rest.length : ℕ) : ℝ) / (((m + rest.length : ℕ) : ℝ) + 1) < res) ∧
        res < 1
  | [], _, p, _, _, _, _, _, hp1 => ⟨fun h ↦ (h rfl).elim, hp1⟩
  | s_next :: tl, s_cur, p, m, hm, hs, hchain, hpm, hp1 => by
    have hlt : s_cur < s_next := List.isChain_cons_cons.mp hchain |>.1
    have hchain_tl : List.IsChain (· < ·) (s_next :: tl) :=
      List.isChain_cons_cons.mp hchain |>.2
    have hp_next_gt : ((m : ℝ) + 1) / ((m : ℝ) + 2) < asympBayesUpdate s_cur s_next p :=
      div_succ_lt_asympBayesUpdate hm hs hlt hpm hp1
    have hp_next_lt : asympBayesUpdate s_cur s_next p < 1 :=
      asympBayesUpdate_lt_one hs (le_of_lt hlt)
        (le_trans (by positivity) hpm) hp1
    cases tl with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil, List.length_singleton]
      refine ⟨fun _ ↦ ?_, hp_next_lt⟩
      exact lt_of_eq_of_lt (by push_cast; ring) hp_next_gt
    | cons s₃ tl' =>
      have ih :=
        foldl_asympBayesUpdate_bounds (s₃ :: tl') s_next (asympBayesUpdate s_cur s_next p) (m + 1)
          (by omega) (lt_trans hs hlt) hchain_tl
          (le_of_lt (lt_of_eq_of_lt (by push_cast; ring) hp_next_gt)) hp_next_lt
      refine ⟨fun _ ↦ ?_, ih.2⟩
      have hres := ih.1 (List.cons_ne_nil s₃ tl')
      exact lt_of_eq_of_lt (by push_cast; simp; ring) hres

/-- For any strictly increasing arrival sequence $0 < s_1 < s_2 < \dots < s_m$ of length $m \ge 2$,
the asymptotic posterior probability $p_m$ satisfies $p_m > \frac{m}{m+1}$. -/
theorem div_succ_lt_asympHistoryBelief {s : List ℝ} (hlen : 2 ≤ s.length)
    (hchain : List.IsChain (· < ·) s) (hpos : ∀ x ∈ s, 0 < x) :
    (s.length : ℝ) / ((s.length : ℝ) + 1) < asympHistoryBelief s := by
  rcases s with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · simp at hlen
  · simp at hlen
  · have hs1 : 0 < s₁ := hpos s₁ (by simp)
    have hbounds :=
      foldl_asympBayesUpdate_bounds (s₂ :: tl) s₁ (1 / 2) 1 le_rfl hs1 hchain
        (by norm_num) (by norm_num)
    have hgt := hbounds.1 (List.cons_ne_nil s₂ tl)
    simpa [asympHistoryBelief, Nat.add_comm 1] using hgt

/-- Player 2's asymptotic expected reward $w(t, p) = p z(t) + (1 - p) y(t)$ from accepting the next
candidate to appear after rejecting a candidate in state $(t, p)$. -/
noncomputable def asympW (t p : ℝ) : ℝ :=
  p * asympZ t + (1 - p) * asympY t

@[simp, grind =]
theorem asympW_apply (t p : ℝ) :
    asympW t p = p * asympZ t + (1 - p) * asympY t := rfl

/-- Closed-form expression $w(t, p) = t[(1 - p)(1 - t) - p \ln t]$. -/
theorem asympW_eq (t p : ℝ) :
    asympW t p = t * ((1 - p) * (1 - t) - p * Real.log t) := by
  simp only [asympW_apply, asympZ_apply, asympY_apply]; ring

/-- Integral representation
$\int_t^1 \left(\frac{p t}{s} + \frac{(1 - p)t^2}{s^2}\right) ds = w(t, p)$ for $t \in (0, 1]$. -/
theorem integral_asympW {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (p : ℝ) :
    (∫ s in t..1, (p * t / s + (1 - p) * t ^ 2 / s ^ 2)) = asympW t p := by
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (p * t) * (1 / s)) volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht1]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ ((1 - p) * t ^ 2) * (1 / s ^ 2)) volume t 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht1]
    intro s hs
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hs.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hcongr :
      (∫ s in t..1, (p * t / s + (1 - p) * t ^ 2 / s ^ 2)) =
        (∫ s in t..1, ((p * t) * (1 / s) + ((1 - p) * t ^ 2) * (1 / s ^ 2))) := by
    congr 1; ext s; ring
  rw [hcongr, integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv_pos ht0 ht1, integral_inv_sq ht0 ht1,
    Real.log_one, asympW_eq]
  have htne : t ≠ 0 := ne_of_gt ht0
  field_simp [htne]; ring

/-- Asymptotic OSLA belief threshold $q(t) = \frac{1 - t}{2 - t + \ln t}$ for
$t \in [e^{-1}, 1]$. -/
noncomputable def asympQ (t : ℝ) : ℝ :=
  (1 - t) / (2 - t + Real.log t)

@[simp, grind =]
theorem asympQ_apply (t : ℝ) :
    asympQ t = (1 - t) / (2 - t + Real.log t) := rfl

/-- For $t \in [e^{-1}, 1]$, the denominator $2 - t + \ln t$ of $q(t)$ is strictly positive. -/
theorem two_sub_add_log_pos {t : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ 1) :
    0 < 2 - t + Real.log t := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have hlog : -1 ≤ Real.log t := by
    rw [← Real.log_exp (-1)]
    exact Real.log_le_log (Real.exp_pos (-1)) ht_lo
  by_cases h1 : t = 1
  · subst h1; simp
  · have hlt : t < 1 := lt_of_le_of_ne ht_hi h1
    linarith

/-- For $t \in [e^{-1}, 1]$, the OSLA stopping condition $w(t, p) \le p t$ is equivalent to
$q(t) \le p$. -/
theorem asympW_le_mul_iff {t p : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ 1) :
    asympW t p ≤ p * t ↔ asympQ t ≤ p := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have hden : 0 < 2 - t + Real.log t := two_sub_add_log_pos ht_lo ht_hi
  rw [asympW_eq, asympQ_apply, div_le_iff₀ hden]
  have hdiff :
      p * t - t * ((1 - p) * (1 - t) - p * Real.log t) =
        t * (p * (2 - t + Real.log t) - (1 - t)) := by ring
  constructor
  · intro h
    have hmul : 0 ≤ t * (p * (2 - t + Real.log t) - (1 - t)) := by linarith
    have := nonneg_of_mul_nonneg_right hmul ht0
    linarith
  · intro h
    have hmul : 0 ≤ t * (p * (2 - t + Real.log t) - (1 - t)) :=
      mul_nonneg (le_of_lt ht0) (by linarith)
    linarith

/-- Exact derivative $q'(t) = -\frac{\ln t + 1/t}{(2 - t + \ln t)^2}$ of the asymptotic OSLA
threshold $q(t)$ on $[e^{-1}, 1]$. -/
theorem hasDerivAt_asympQ {t : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ 1) :
    HasDerivAt asympQ (-((Real.log t + 1 / t) / (2 - t + Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have htne : t ≠ 0 := ne_of_gt ht0
  have hden : 2 - t + Real.log t ≠ 0 := ne_of_gt (two_sub_add_log_pos ht_lo ht_hi)
  have hnum_d : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hden_d : HasDerivAt (fun x : ℝ ↦ 2 - x + Real.log x) (0 - 1 + t⁻¹) t :=
    ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).add (Real.hasDerivAt_log htne)
  convert hnum_d.div hden_d hden using 1
  · ext x; rfl
  · field_simp [htne, hden]; ring

/-- For $t \in [e^{-1}, 1]$, the derivative $q'(t) = -\frac{\ln t + 1/t}{(2 - t + \ln t)^2}$ is
strictly negative. -/
theorem deriv_asympQ_neg {t : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ 1) :
    -((Real.log t + 1 / t) / (2 - t + Real.log t) ^ 2) < 0 := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have hden : 0 < (2 - t + Real.log t) ^ 2 := sq_pos_of_pos (two_sub_add_log_pos ht_lo ht_hi)
  have hlog : -1 ≤ Real.log t := by
    rw [← Real.log_exp (-1)]
    exact Real.log_le_log (Real.exp_pos (-1)) ht_lo
  have hinv : 1 ≤ 1 / t := one_le_one_div ht0 ht_hi
  have hsum : 0 < Real.log t + 1 / t := by
    by_cases h1 : t = 1
    · subst h1; simp
    · have hlt : t < 1 := lt_of_le_of_ne ht_hi h1
      have hinv_lt : 1 < 1 / t := one_lt_one_div ht0 hlt
      linarith
  have hdiv : 0 < (Real.log t + 1 / t) / (2 - t + Real.log t) ^ 2 := div_pos hsum hden
  linarith

/-- The asymptotic OSLA threshold $q(t)$ is strictly decreasing on $[e^{-1}, 1]$. -/
theorem strictAntiOn_asympQ : StrictAntiOn asympQ (Icc (Real.exp (-1)) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro t ht
    have hden : 2 - t + Real.log t ≠ 0 := ne_of_gt (two_sub_add_log_pos ht.1 ht.2)
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-1)) ht.1)
    unfold asympQ
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_asympQ (le_of_lt ht.1) (le_of_lt ht.2)).deriv]
    exact deriv_asympQ_neg (le_of_lt ht.1) (le_of_lt ht.2)

/-- For $t \in [e^{-1}, 1]$, the first candidate observed by Player 2 after time $e^{-1}$ satisfies
$q(t) \le \frac{1}{2}$ if and only if $-\ln t \le t$. -/
theorem asympQ_le_half_iff_neg_log_le {t : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ 1) :
    asympQ t ≤ 1 / 2 ↔ -Real.log t ≤ t := by
  rw [asympQ_apply, div_le_iff₀ (two_sub_add_log_pos ht_lo ht_hi)]
  constructor <;> intro h <;> linarith

/-- For $t > 0$, $-\ln t \le t$ is equivalent to $e^{-t} \le t$. -/
theorem neg_log_le_iff_exp_neg_le {t : ℝ} (ht : 0 < t) :
    -Real.log t ≤ t ↔ Real.exp (-t) ≤ t := by
  constructor
  · intro h
    calc
      Real.exp (-t) ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr (by linarith)
      _ = t := Real.exp_log ht
  · intro h
    have := Real.log_le_log (Real.exp_pos (-t)) h
    rw [Real.log_exp] at this
    linarith

/-- For $t \in [e^{-1}, 1]$, $q(t) \le \frac{1}{2}$ is equivalent to $e^{-t} \le t$. -/
theorem asympQ_le_half_iff_exp_neg_le {t : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ 1) :
    asympQ t ≤ 1 / 2 ↔ Real.exp (-t) ≤ t :=
  (asympQ_le_half_iff_neg_log_le ht_lo ht_hi).trans
    (neg_log_le_iff_exp_neg_le (lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo))

/-! ### Part 3: Asymptotic candidate-count thresholds $t_m$ -/

/-- Near-optimal asymptotic one-step continuation reward
$w^a(t, m) = \frac{m z(t) + y(t)}{m + 1} = \frac{t(-m \ln t + 1 - t)}{m + 1}$. -/
noncomputable def asympApproxW (t : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) * asympZ t + asympY t) / ((m : ℝ) + 1)

/-- Definitional unfolding of `asympApproxW`. -/
theorem asympApproxW_def (t : ℝ) (m : ℕ) :
    asympApproxW t m = ((m : ℝ) * asympZ t + asympY t) / ((m : ℝ) + 1) := rfl

/-- Algebraic form $w^a(t, m) = \frac{t(-m \ln t + 1 - t)}{m + 1}$. -/
theorem asympApproxW_eq (t : ℝ) (m : ℕ) :
    asympApproxW t m = t * (-(m : ℝ) * Real.log t + 1 - t) / ((m : ℝ) + 1) := by
  simp only [asympApproxW_def, asympZ_apply, asympY_apply]; ring

/-- For $m \ge 1$ and $t > 0$, the near-optimal stopping condition
$w^a(t, m) \le \frac{m t}{m + 1}$ is equivalent to $-\ln t \le \frac{m - 1 + t}{m}$. -/
theorem asympApproxW_le_iff {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t) :
    asympApproxW t m ≤ ((m : ℝ) * t) / ((m : ℝ) + 1) ↔
      -Real.log t ≤ ((m : ℝ) - 1 + t) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [asympApproxW_eq, div_le_div_iff_of_pos_right hm1_pos, le_div_iff₀ hm_pos]
  constructor
  · intro h
    have hmul : t * (-(m : ℝ) * Real.log t) ≤ t * ((m : ℝ) - 1 + t) := by linarith
    have hle := le_of_mul_le_mul_left hmul ht
    linarith
  · intro h
    have hle : -(m : ℝ) * Real.log t ≤ (m : ℝ) - 1 + t := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt ht)
    linarith

/-- For $m \ge 1$ and $t > 0$, the threshold equation $-\ln t = \frac{m - 1 + t}{m}$ is equivalent
to $t = \exp\left(\frac{1 - m - t}{m}\right)$. -/
theorem neg_log_eq_iff_eq_exp {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : 0 < t) :
    -Real.log t = ((m : ℝ) - 1 + t) / (m : ℝ) ↔
      t = Real.exp ((1 - (m : ℝ) - t) / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hlog : Real.log t = (1 - (m : ℝ) - t) / (m : ℝ) := by
      field_simp [hm_ne] at h ⊢; linarith
    calc
      t = Real.exp (Real.log t) := (Real.exp_log ht).symm
      _ = Real.exp ((1 - (m : ℝ) - t) / (m : ℝ)) := by rw [hlog]
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    field_simp [hm_ne] at hlog ⊢; linarith

/-- Auxiliary gap function $\ln t + \frac{m - 1 + t}{m}$ whose unique root on $[e^{-1}, 1]$ defines
$t_m$ (`asympThreshold m`). -/
noncomputable def thresholdGap (m : ℕ) (t : ℝ) : ℝ :=
  Real.log t + ((m : ℝ) - 1 + t) / (m : ℝ)

/-- For $m \ge 1$, `thresholdGap m` has a root in $[e^{-1}, 1]$. -/
theorem exists_asympThreshold (m : ℕ) (hm : 1 ≤ m) :
    ∃ t ∈ Icc (Real.exp (-1)) 1, thresholdGap m t = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hexp_lt_one : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hcont : ContinuousOn (thresholdGap m) (Icc (Real.exp (-1)) 1) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-1)) ht.1)
    unfold thresholdGap
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hlo : thresholdGap m (Real.exp (-1)) ≤ 0 := by
    unfold thresholdGap
    rw [Real.log_exp]
    have : -1 + ((m : ℝ) - 1 + Real.exp (-1)) / (m : ℝ) = (Real.exp (-1) - 1) / (m : ℝ) := by
      field_simp [hm_ne]; ring
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hm_pos)
  have hhi : 0 ≤ thresholdGap m 1 := by
    unfold thresholdGap
    rw [Real.log_one]
    have : ((m : ℝ) - 1 + 1) / (m : ℝ) = 1 := by field_simp [hm_ne]; ring
    linarith
  have hmem : (0 : ℝ) ∈ Icc (thresholdGap m (Real.exp (-1))) (thresholdGap m 1) := ⟨hlo, hhi⟩
  exact intermediate_value_Icc (le_of_lt hexp_lt_one) hcont hmem

/-- The asymptotic time threshold $t_m \in (e^{-1}, 1)$ (`asympThreshold m`) for $m \ge 1$, defined
as the unique root of $-\ln t_m = \frac{m - 1 + t_m}{m}$ (and `1` for $m = 0$). -/
noncomputable def asympThreshold (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then (exists_asympThreshold m hm).choose else 1

@[simp]
theorem asympThreshold_zero : asympThreshold 0 = 1 := by
  simp [asympThreshold]

private theorem asympThreshold_spec {m : ℕ} (hm : 1 ≤ m) :
    asympThreshold m ∈ Icc (Real.exp (-1)) 1 ∧ thresholdGap m (asympThreshold m) = 0 := by
  simp only [asympThreshold, hm, ↓reduceDIte]
  exact (exists_asympThreshold m hm).choose_spec

/-- For $m \ge 1$, the asymptotic threshold satisfies $-\ln t_m = \frac{m - 1 + t_m}{m}$. -/
theorem neg_log_asympThreshold {m : ℕ} (hm : 1 ≤ m) :
    -Real.log (asympThreshold m) = ((m : ℝ) - 1 + asympThreshold m) / (m : ℝ) := by
  have h := (asympThreshold_spec hm).2
  unfold thresholdGap at h
  linarith

/-- For $m \ge 1$, $t_m$ is strictly positive. -/
theorem asympThreshold_pos {m : ℕ} (hm : 1 ≤ m) : 0 < asympThreshold m :=
  lt_of_lt_of_le (Real.exp_pos (-1)) (asympThreshold_spec hm).1.1

/-- For $m \ge 1$, $t_m$ satisfies the fixed-point equation
$t_m = \exp\left(\frac{1 - m - t_m}{m}\right)$. -/
theorem asympThreshold_eq_exp {m : ℕ} (hm : 1 ≤ m) :
    asympThreshold m = Real.exp ((1 - (m : ℝ) - asympThreshold m) / (m : ℝ)) :=
  (neg_log_eq_iff_eq_exp hm (asympThreshold_pos hm)).mp (neg_log_asympThreshold hm)

/-- For $m \ge 1$, $t_m < 1$. -/
theorem asympThreshold_lt_one {m : ℕ} (hm : 1 ≤ m) : asympThreshold m < 1 := by
  have hle : asympThreshold m ≤ 1 := (asympThreshold_spec hm).1.2
  by_contra! heq
  have h1 : asympThreshold m = 1 := le_antisymm hle heq
  have hlog := neg_log_asympThreshold hm
  rw [h1, Real.log_one] at hlog
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have : ((m : ℝ) - 1 + 1) / (m : ℝ) = 1 := by
    field_simp [hm_ne]
    ring
  linarith

/-- For $m \ge 1$, $e^{-1} < t_m$. -/
theorem exp_neg_one_lt_asympThreshold {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-1) < asympThreshold m := by
  have hle : Real.exp (-1) ≤ asympThreshold m := (asympThreshold_spec hm).1.1
  by_contra! heq
  have h1 : asympThreshold m = Real.exp (-1) := le_antisymm heq hle
  have hlog := neg_log_asympThreshold hm
  rw [h1, Real.log_exp] at hlog
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlt : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have : ((m : ℝ) - 1 + Real.exp (-1)) / (m : ℝ) < 1 := by
    rw [div_lt_iff₀ hm_pos]
    linarith
  linarith

/-- Strict monotonicity of `thresholdGap m` on $(0, \infty)$ for $m \ge 1$. -/
private theorem thresholdGap_strictMonoOn {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (thresholdGap m) (Ioi 0) := by
  intro x hx y hy hxy
  unfold thresholdGap
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog : Real.log x < Real.log y := Real.log_lt_log hx hxy
  have hlin : ((m : ℝ) - 1 + x) / (m : ℝ) < ((m : ℝ) - 1 + y) / (m : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hm_pos
  linarith

/-- Uniqueness of the asymptotic threshold $t_m$: any $t > 0$ satisfying
$-\ln t = \frac{m - 1 + t}{m}$ equals `asympThreshold m`. -/
theorem eq_asympThreshold_of_neg_log_eq {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : -Real.log t = ((m : ℝ) - 1 + t) / (m : ℝ)) :
    t = asympThreshold m := by
  have hgap_t : thresholdGap m t = 0 := by
    unfold thresholdGap
    linarith
  have hgap_tm : thresholdGap m (asympThreshold m) = 0 := (asympThreshold_spec hm).2
  exact (thresholdGap_strictMonoOn hm).injOn ht (asympThreshold_pos hm) (hgap_t.trans hgap_tm.symm)

/-- The asymptotic thresholds $t_m$ are strictly decreasing in $m$:
$t_{m+1} < t_m$ for $m \ge 1$. -/
theorem asympThreshold_succ_lt {m : ℕ} (hm : 1 ≤ m) :
    asympThreshold (m + 1) < asympThreshold m := by
  have hm1 : 1 ≤ m + 1 := by omega
  have hgap_m : thresholdGap m (asympThreshold m) = 0 := (asympThreshold_spec hm).2
  have hgap_m1 : thresholdGap (m + 1) (asympThreshold (m + 1)) = 0 := (asympThreshold_spec hm1).2
  have hpos_m : 0 < thresholdGap (m + 1) (asympThreshold m) := by
    have hsub :
        thresholdGap (m + 1) (asympThreshold m) - thresholdGap m (asympThreshold m) =
          (1 - asympThreshold m) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      unfold thresholdGap
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm_ne, hm1_ne]
      ring
    rw [hgap_m, sub_zero] at hsub
    rw [hsub]
    have hlt : 0 < 1 - asympThreshold m := sub_pos.mpr (asympThreshold_lt_one hm)
    have hden : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    exact div_pos hlt hden
  rw [← hgap_m1] at hpos_m
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hpos_m
    exact lt_irrefl _ hpos_m
  · have := thresholdGap_strictMonoOn hm1 (asympThreshold_pos hm) (asympThreshold_pos hm1) hlt
    linarith

/-- As $m \to \infty$, the asymptotic thresholds $t_m$ converge to $e^{-1}$. -/
theorem tendsto_asympThreshold_atTop :
    Tendsto asympThreshold atTop (nhds (Real.exp (-1))) := by
  have hbound : ∀ᶠ m : ℕ in atTop,
      Real.exp (-1) ≤ asympThreshold m ∧
        asympThreshold m ≤ Real.exp (-1 + 1 / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    refine ⟨le_of_lt (exp_neg_one_lt_asympThreshold hm), ?_⟩
    rw [asympThreshold_eq_exp hm]
    apply Real.exp_le_exp.mpr
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have htm_pos : 0 < asympThreshold m := asympThreshold_pos hm
    have h1 : (1 - (m : ℝ) - asympThreshold m) / (m : ℝ) ≤ (1 - (m : ℝ)) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
    have h2 : (1 - (m : ℝ)) / (m : ℝ) = -1 + 1 / (m : ℝ) := by
      field_simp [hm_ne]
      ring
    linarith
  have hlim_hi :
      Tendsto (fun m : ℕ ↦ Real.exp (-1 + 1 / (m : ℝ))) atTop (nhds (Real.exp (-1))) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hadd : Tendsto (fun m : ℕ ↦ -1 + (1 : ℝ) / (m : ℝ)) atTop (nhds (-1)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hinv
    exact (Real.continuous_exp.tendsto (-1)).comp hadd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- For $m = 1$, $-\ln t_1 = t_1$. -/
theorem neg_log_asympThreshold_one :
    -Real.log (asympThreshold 1) = asympThreshold 1 := by
  have := neg_log_asympThreshold (m := 1) le_rfl
  simpa using this

/-- For $m = 1$, $t_1 = e^{-t_1}$. -/
theorem asympThreshold_one_eq_exp :
    asympThreshold 1 = Real.exp (-asympThreshold 1) := by
  have := asympThreshold_eq_exp (m := 1) le_rfl
  simpa using this

/-- For $m = 2$, $-\ln t_2 = \frac{1 + t_2}{2}$. -/
theorem neg_log_asympThreshold_two :
    -Real.log (asympThreshold 2) = (1 + asympThreshold 2) / 2 := by
  have := neg_log_asympThreshold (m := 2) (by decide)
  norm_num at this
  linarith

/-! ### Part 4: Subsection 5.1 — Revealed-rank upper bound and Equation (29) repair -/

/-- Optimal future expected reward $u(t, 1) = -t \ln t$ of Player 2 in the revealed-rank game after
rejecting a candidate of relative rank `1` at time $t \ge e^{-1}$. -/
noncomputable def upperU1 (t : ℝ) : ℝ :=
  -t * Real.log t

/-- Constant $c_1 = 1 - t_1 - \frac{1}{2} t_1^2 \approx 0.272031$ in the revealed-rank upper
bound. -/
noncomputable def upperC1 : ℝ :=
  1 - asympThreshold 1 - (asympThreshold 1) ^ 2 / 2

/-- Constant $c_2 = t_1 + t_1^2 + \frac{t_1^3}{3} - 1 \approx -0.050398$ in the revealed-rank
upper bound. -/
noncomputable def upperC2 : ℝ :=
  asympThreshold 1 + (asympThreshold 1) ^ 2 + (asympThreshold 1) ^ 3 / 3 - 1

/-- Constant $c_3 = \frac{3t_1^2 + 2t_1^3 - 5}{6} \approx -0.611700$ in the revealed-rank upper
bound. -/
noncomputable def upperC3 : ℝ :=
  (3 * (asympThreshold 1) ^ 2 + 2 * (asympThreshold 1) ^ 3 - 5) / 6

/-- The upper bound $t_0^u = \exp(c_3 - 1) \approx 0.199548$ on the asymptotic value of the game to
Player 2. -/
noncomputable def upperT0 : ℝ :=
  Real.exp (upperC3 - 1)

/-- Optimal future expected reward $u(t, 2)$ of Player 2 in the revealed-rank game after rejecting a
candidate of relative rank `2` at time $t \in [e^{-1}, 1]$. -/
noncomputable def upperU2 (t : ℝ) : ℝ :=
  if t < asympThreshold 1 then upperC1 * t + t * (Real.log t) ^ 2 / 2
  else t * (1 - t)

/-- Optimal future expected reward $u(t, -1)$ of Player 2 in the revealed-rank game when Player 1
has not yet accepted a candidate at time $t \in [0, 1]$. -/
noncomputable def upperUNeg1 (t : ℝ) : ℝ :=
  if t < upperT0 then upperT0
  else if t < Real.exp (-1) then upperC3 * t - t * Real.log t
  else if t < asympThreshold 1 then
    upperC2 * t - upperC1 * t * Real.log t - t * (Real.log t) ^ 3 / 6
  else t * (t - 1 - Real.log t)

/-- Disproof of the intermediate equality $w(t, 0) = \frac{z(t) + y(t)}{2}$ printed in Equation (29)
for $t \in [t_1, 1)$: by definition $w(t, 0) = y(t) = t(1 - t)$, whereas
$\frac{z(t) + y(t)}{2} = w(t, 1/2)$, and $y(t) \ne z(t)$ for $t \in (e^{-1}, 1)$. -/
theorem asympW_zero_ne_avg {t : ℝ} (ht_lo : asympThreshold 1 ≤ t) (ht_hi : t < 1) :
    asympW t 0 ≠ (asympZ t + asympY t) / 2 := by
  have hexp_lt : Real.exp (-1) < t := lt_of_lt_of_le (exp_neg_one_lt_asympThreshold le_rfl) ht_lo
  have ht0 : 0 < t := lt_trans (Real.exp_pos (-1)) hexp_lt
  intro heq
  simp only [asympW_apply, asympZ_apply, asympY_apply] at heq
  have hmul : t * (1 - t) = t * (-Real.log t) := by linarith
  have := mul_left_cancel₀ (ne_of_gt ht0) hmul
  have hstrict : 1 - t < -Real.log t := by
    have := Real.add_one_lt_exp (x := Real.log t) (by
      intro h0
      have : t = 1 := by
        rw [← Real.exp_log ht0, h0, Real.exp_zero]
      linarith)
    rw [Real.exp_log ht0] at this
    linarith
  linarith

/-- Specific counterexample at $t = t_1$: $w(t_1, 0) \ne \frac{z(t_1) + y(t_1)}{2}$. -/
theorem asympW_zero_ne_avg_at_t1 :
    asympW (asympThreshold 1) 0 ≠
      (asympZ (asympThreshold 1) + asympY (asympThreshold 1)) / 2 :=
  asympW_zero_ne_avg le_rfl (asympThreshold_lt_one le_rfl)

/-- Repaired Equation (29): for $t \ge t_1$, $u(t, 2) = w(t, 0) = y(t) = t(1 - t)$. -/
theorem upperU2_eq_asympW_zero {t : ℝ} (ht : asympThreshold 1 ≤ t) :
    upperU2 t = asympW t 0 ∧ asympW t 0 = asympY t ∧ asympY t = t * (1 - t) := by
  refine ⟨?_, ?_, rfl⟩
  · simp [upperU2, not_lt.mpr ht, asympW_apply, asympY_apply]
  · simp [asympW_apply]

/-- Boundary matching of the two branches of $u(t, 2)$ at $t = t_1$:
$c_1 t_1 + \frac{1}{2} t_1 \ln^2 t_1 = t_1(1 - t_1) = y(t_1)$. -/
theorem upperU2_boundary_at_t1 :
    upperC1 * asympThreshold 1 +
      asympThreshold 1 * (Real.log (asympThreshold 1)) ^ 2 / 2 =
        asympY (asympThreshold 1) := by
  have hlog : Real.log (asympThreshold 1) = -asympThreshold 1 := by
    linarith [neg_log_asympThreshold_one]
  rw [hlog, upperC1, asympY_apply]
  ring

/-- Solution of the integral equation (30)–(31) for $u(t, 2)$ on $[e^{-1}, t_1]$:
$c_1 t + \frac{1}{2} t \ln^2 t =
\int_t^{t_1} \frac{t^2 [u(s, 1) + (c_1 s + \frac{1}{2} s \ln^2 s)]}{s^3}\,ds +
\int_{t_1}^1 \frac{t^2}{s^2}\,ds$. -/
theorem upperU2_integral_eq {t : ℝ} (ht_lo : Real.exp (-1) ≤ t) (ht_hi : t ≤ asympThreshold 1) :
    (∫ s in t..(asympThreshold 1),
        t ^ 2 * (upperU1 s + (upperC1 * s + s * (Real.log s) ^ 2 / 2)) / s ^ 3) +
      (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
        upperC1 * t + t * (Real.log t) ^ 2 / 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have htne : t ≠ 0 := ne_of_gt ht0
  have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  have ht1_ne : asympThreshold 1 ≠ 0 := ne_of_gt ht1_pos
  have ht1_le : asympThreshold 1 ≤ 1 := le_of_lt (asympThreshold_lt_one le_rfl)
  have hderiv1 : ∀ s ∈ uIcc t (asympThreshold 1),
      HasDerivAt
        (fun x : ℝ ↦ t ^ 2 * (-upperC1 / x - (Real.log x) ^ 2 / (2 * x)))
        (t ^ 2 * (upperU1 s + (upperC1 * s + s * (Real.log s) ^ 2 / 2)) / s ^ 3) s := by
    intro s hs
    rw [uIcc_of_le ht_hi] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    have hlog2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log s * s⁻¹) s := by
      convert hlog.pow 2 using 1; norm_num
    have hquot1 : HasDerivAt (fun x : ℝ ↦ -upperC1 / x) (upperC1 / s ^ 2) s := by
      convert (hasDerivAt_inv hs0).const_mul (-upperC1) using 1
      · ext x; ring
      · ring
    have hquot2 :
        HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / (2 * x))
          ((2 * Real.log s - (Real.log s) ^ 2) / (2 * s ^ 2)) s := by
      have hden : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs0
      convert hlog2.div hden h2s using 1
      field_simp [hs0]
    convert (hquot1.sub hquot2).const_mul (t ^ 2) using 1
    unfold upperU1; field_simp [hs0]; ring
  have hint1 :
      IntervalIntegrable
        (fun s : ℝ ↦ t ^ 2 * (upperU1 s + (upperC1 * s + s * (Real.log s) ^ 2 / 2)) / s ^ 3)
        volume t (asympThreshold 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht_hi]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
    unfold upperU1
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv1 hint1]
  have hint2 : (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
      t ^ 2 * (1 / asympThreshold 1 - 1 / 1) := by
    have : (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
        t ^ 2 * ∫ s in (asympThreshold 1)..1, (1 : ℝ) / s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    rw [this, integral_inv_sq ht1_pos ht1_le]
  rw [hint2]
  have hlog_t1 : Real.log (asympThreshold 1) = -asympThreshold 1 := by
    linarith [neg_log_asympThreshold_one]
  rw [hlog_t1, upperC1]; field_simp [htne, ht1_ne]; ring

private theorem upperUNeg1_integral_tail {a : ℝ} (t : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∫ s in a..1, t * (s * (1 - s)) / s ^ 2) = t * (a - 1 - Real.log a) := by
  have hderiv : ∀ s ∈ uIcc a 1,
      HasDerivAt (fun x : ℝ ↦ t * (Real.log x - x)) (t * (s * (1 - s)) / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le ha1] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    convert ((Real.hasDerivAt_log hs0).sub (hasDerivAt_id s)).const_mul t using 1
    · ext x; rfl
    · field_simp [hs0]
  have hint : IntervalIntegrable (fun s : ℝ ↦ t * (s * (1 - s)) / s ^ 2) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha1]
    intro s hs
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hs.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one]; ring

/-- Integral formula (32)–(33) for $u(t, -1)$ on $[t_1, 1]$:
$\int_t^1 \frac{t s(1 - s)}{s^2}\,ds = t(t - 1 - \ln t)$. -/
theorem upperUNeg1_integral_ge_t1 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ s in t..1, t * (s * (1 - s)) / s ^ 2) = t * (t - 1 - Real.log t) :=
  upperUNeg1_integral_tail t ht0 ht1

/-- Integral formula (32)–(33) for $u(t, -1)$ on $[e^{-1}, t_1]$:
$\int_t^{t_1} \frac{t(c_1 s + \frac{1}{2} s \ln^2 s)}{s^2}\,ds +
\int_{t_1}^1 \frac{t s(1 - s)}{s^2}\,ds =
c_2 t - c_1 t \ln t - \frac{t \ln^3 t}{6}$. -/
theorem upperUNeg1_integral_lt_t1 {t : ℝ} (ht_lo : Real.exp (-1) ≤ t)
    (ht_hi : t ≤ asympThreshold 1) :
    (∫ s in t..(asympThreshold 1), t * (upperC1 * s + s * (Real.log s) ^ 2 / 2) / s ^ 2) +
      (∫ s in (asympThreshold 1)..1, t * (s * (1 - s)) / s ^ 2) =
        upperC2 * t - upperC1 * t * Real.log t - t * (Real.log t) ^ 3 / 6 := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  have ht1_le : asympThreshold 1 ≤ 1 := le_of_lt (asympThreshold_lt_one le_rfl)
  have hderiv : ∀ s ∈ uIcc t (asympThreshold 1),
      HasDerivAt
        (fun x : ℝ ↦ t * (upperC1 * Real.log x + (Real.log x) ^ 3 / 6))
        (t * (upperC1 * s + s * (Real.log s) ^ 2 / 2) / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le ht_hi] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    have h1 : HasDerivAt (fun x : ℝ ↦ upperC1 * Real.log x) (upperC1 * s⁻¹) s :=
      hlog.const_mul upperC1
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 3 / 6) ((Real.log s) ^ 2 * s⁻¹ / 2) s := by
      convert (hlog.pow 3).div_const 6 using 1; norm_num; ring
    convert (h1.add h2).const_mul t using 1; field_simp [hs0]
  have hint :
      IntervalIntegrable
        (fun s : ℝ ↦ t * (upperC1 * s + s * (Real.log s) ^ 2 / 2) / s ^ 2)
        volume t (asympThreshold 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht_hi]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint,
    upperUNeg1_integral_tail t ht1_pos ht1_le]
  have hlog_t1 : Real.log (asympThreshold 1) = -asympThreshold 1 := by
    linarith [neg_log_asympThreshold_one]
  rw [hlog_t1, upperC2, upperC1]; ring

/-- Value of $u(e^{-1}, -1)$ from the $[e^{-1}, t_1)$ branch:
$u(e^{-1}, -1) = e^{-1}(c_2 + c_1 + \frac{1}{6}) = e^{-1}(c_3 + 1)$. -/
theorem upperUNeg1_at_exp_neg_one :
    upperUNeg1 (Real.exp (-1)) = Real.exp (-1) * (upperC3 + 1) := by
  have hnot_lt_t0 : ¬(Real.exp (-1) < upperT0) := by
    rw [not_lt, upperT0]
    apply Real.exp_le_exp.mpr
    have ht1_lt : asympThreshold 1 < 1 := asympThreshold_lt_one le_rfl
    have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
    have : upperC3 < 0 := by unfold upperC3; nlinarith
    linarith
  have hlt_t1 : Real.exp (-1) < asympThreshold 1 := exp_neg_one_lt_asympThreshold le_rfl
  simp only [upperUNeg1, hnot_lt_t0, ↓reduceIte, lt_irrefl, hlt_t1, Real.log_exp]
  unfold upperC2 upperC1 upperC3; ring

/-- Pre-threshold integral formula (34) for $u(t, -1)$ on $[t_0^u, e^{-1}]$:
$\int_t^{e^{-1}} \frac{t}{s}\,ds + e t u(e^{-1}, -1) = c_3 t - t \ln t$. -/
theorem upperUNeg1_integral_pre_threshold {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ Real.exp (-1)) :
    (∫ s in t..(Real.exp (-1)), t / s) + Real.exp 1 * t * upperUNeg1 (Real.exp (-1)) =
      upperC3 * t - t * Real.log t := by
  have hcongr :
      (∫ s in t..(Real.exp (-1)), t / s) = t * ∫ s in t..(Real.exp (-1)), (1 : ℝ) / s := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
  rw [hcongr, integral_inv_pos ht0 ht_hi, Real.log_exp, upperUNeg1_at_exp_neg_one]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  calc
    t * (-1 - Real.log t) + Real.exp 1 * t * (Real.exp (-1) * (upperC3 + 1))
      = t * (-1 - Real.log t) + (Real.exp 1 * Real.exp (-1)) * (t * (upperC3 + 1)) := by ring
    _ = upperC3 * t - t * Real.log t := by rw [hexp]; ring

/-- At $t = t_0^u = \exp(c_3 - 1)$, $u(t_0^u, -1) = c_3 t_0^u - t_0^u \ln t_0^u = t_0^u$. -/
theorem upperUNeg1_at_upperT0 :
    upperC3 * upperT0 - upperT0 * Real.log upperT0 = upperT0 := by
  rw [upperT0, Real.log_exp]; ring

/-! ### Part 5: Subsection 5.2 — Memory-limited lower bound, Example 3, and Poisson error bound -/

/-- Closed-form boundary value $v^k(t, k) = \frac{(k^2 + k + 1)t_{k+1} - t_{k+1}^2}{(k + 1)^2}$ for
$e^{-1} \le t < t_{k+1}$ in the memory-$k$ approximation. -/
noncomputable def memTruncBoundaryVal (k : ℕ) : ℝ :=
  (((k : ℝ) ^ 2 + (k : ℝ) + 1) * asympThreshold (k + 1) - (asympThreshold (k + 1)) ^ 2) /
    ((k : ℝ) + 1) ^ 2

/-- Definitional unfolding of `memTruncBoundaryVal`. -/
theorem memTruncBoundaryVal_def (k : ℕ) :
    memTruncBoundaryVal k =
      (((k : ℝ) ^ 2 + (k : ℝ) + 1) * asympThreshold (k + 1) - (asympThreshold (k + 1)) ^ 2) /
        ((k : ℝ) + 1) ^ 2 := rfl

/-- Derivation of Equation (40): substituting the threshold identity
$-\ln t_{k+1} = \frac{k + t_{k+1}}{k + 1}$ into $w^a(t_{k+1}, k)$ yields
$\frac{(k^2 + k + 1)t_{k+1} - t_{k+1}^2}{(k + 1)^2}$. -/
theorem asympApproxW_at_asympThreshold_succ (k : ℕ) :
    asympApproxW (asympThreshold (k + 1)) k = memTruncBoundaryVal k := by
  rw [asympApproxW_eq, memTruncBoundaryVal_def]
  have hk1 : 1 ≤ k + 1 := by omega
  have hlog := neg_log_asympThreshold hk1
  have hlog' : Real.log (asympThreshold (k + 1)) =
      -(((k : ℝ) + asympThreshold (k + 1)) / ((k : ℝ) + 1)) := by
    push_cast at hlog; linear_combination -hlog
  rw [hlog']
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1_ne]; ring

/-- Constant $c_1 = \frac{1}{t_1} + t_1 - 2 \approx 0.330366$ in Example 3 ($k = 1$). -/
noncomputable def ex3C1 : ℝ :=
  1 / asympThreshold 1 + asympThreshold 1 - 2

/-- Constant $c_2 = -t_1 - \frac{1}{2}t_1^2 \approx -0.727969$ in Example 3 ($k = 1$). -/
noncomputable def ex3C2 : ℝ :=
  -asympThreshold 1 - (asympThreshold 1) ^ 2 / 2

/-- Constant $c_3 = \frac{3t_2 - t_2^2}{4} \approx 0.301210$ in Example 3 ($k = 1$). -/
noncomputable def ex3C3 : ℝ :=
  (3 * asympThreshold 2 - (asympThreshold 2) ^ 2) / 4

/-- Constant $c_4 = \frac{1 - 2t_2}{4} - \frac{1}{4t_2} + c_1 \approx -0.181843$ in Example 3
($k = 1$). -/
noncomputable def ex3C4 : ℝ :=
  (1 - 2 * asympThreshold 2) / 4 - 1 / (4 * asympThreshold 2) + ex3C1

/-- Constant $c_5 = c_2 + \frac{5(t_2^2 - 1)}{8} + t_2(2 - c_1 + c_4) \approx -0.499690$ in
Example 3 ($k = 1$). -/
noncomputable def ex3C5 : ℝ :=
  ex3C2 + 5 * ((asympThreshold 2) ^ 2 - 1) / 8 + asympThreshold 2 * (2 - ex3C1 + ex3C4)

/-- Constant $c_6 = c_5 - 1 - c_4 e^{-1} + e c_3 \approx -0.614019$ in Example 3 ($k = 1$). -/
noncomputable def ex3C6 : ℝ :=
  ex3C5 - 1 - ex3C4 * Real.exp (-1) + Real.exp 1 * ex3C3

/-- Threshold $t_0^1 = e^{-1 + c_6} \approx 0.199086$ giving the $k = 1$ lower bound on the
asymptotic value of the game to Player 2. -/
noncomputable def ex3T0 : ℝ :=
  Real.exp (-1 + ex3C6)

/-- Example 3, Equations (45)–(46): for $t \in [t_1, 1]$,
$\int_t^1 \frac{t w^a(s, 0)}{s^2}\,ds = t(t - 1 - \ln t)$. -/
theorem ex3_v1_neg1_ge_t1 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ s in t..1, t * asympApproxW s 0 / s ^ 2) = t * (t - 1 - Real.log t) := by
  have hcongr :
      (∫ s in t..1, t * asympApproxW s 0 / s ^ 2) =
        (∫ s in t..1, t * (s * (1 - s)) / s ^ 2) := by
    congr 1; ext s; simp [asympApproxW_eq]
  rw [hcongr, upperUNeg1_integral_ge_t1 ht0 ht1]

/-- Example 3, Equations (47)–(50): for
$t \in [t_2, t_1]$,
$\int_t^{t_1} \frac{2t^2 w^a(s, 1)}{s^3}\,ds + \int_{t_1}^1 \frac{t^2}{s^2}\,ds =
t^2\left(\ln t - 1 - \ln t_1 + \frac{1 + \ln t_1}{t_1}\right) - t \ln t$. -/
theorem ex3_v1_zero_t2_to_t1_raw {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ asympThreshold 1) :
    (∫ s in t..(asympThreshold 1), 2 * t ^ 2 * asympApproxW s 1 / s ^ 3) +
      (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
        t ^ 2 * (Real.log t - 1 - Real.log (asympThreshold 1) +
          (1 + Real.log (asympThreshold 1)) / asympThreshold 1) - t * Real.log t := by
  have htne : t ≠ 0 := ne_of_gt ht0
  have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  have ht1_ne : asympThreshold 1 ≠ 0 := ne_of_gt ht1_pos
  have ht1_le : asympThreshold 1 ≤ 1 := le_of_lt (asympThreshold_lt_one le_rfl)
  have hderiv : ∀ s ∈ uIcc t (asympThreshold 1),
      HasDerivAt
        (fun x : ℝ ↦ t ^ 2 * (Real.log x / x - Real.log x))
        (2 * t ^ 2 * asympApproxW s 1 / s ^ 3) s := by
    intro s hs
    rw [uIcc_of_le ht_hi] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    have hq : HasDerivAt (fun x : ℝ ↦ Real.log x / x) ((1 - Real.log s) / s ^ 2) s := by
      convert hlog.div (hasDerivAt_id s) hs0 using 1
      · ext x; rfl
      · simp only [id_eq]; field_simp [hs0]
    convert (hq.sub hlog).const_mul (t ^ 2) using 1
    rw [asympApproxW_eq]; push_cast; field_simp [hs0]; ring
  have hint :
      IntervalIntegrable
        (fun s : ℝ ↦ 2 * t ^ 2 * asympApproxW s 1 / s ^ 3)
        volume t (asympThreshold 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht_hi]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
    unfold asympApproxW asympZ asympY
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hint2 : (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
      t ^ 2 * (1 / asympThreshold 1 - 1 / 1) := by
    have : (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
        t ^ 2 * ∫ s in (asympThreshold 1)..1, (1 : ℝ) / s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    rw [this, integral_inv_sq ht1_pos ht1_le]
  rw [hint2]; field_simp [htne, ht1_ne]; ring

/-- Example 3, Equation (51): using $-\ln t_1 = t_1$, on $[t_2, t_1]$ one has
$v^1(t, 0) = t^2 \ln t - t \ln t + c_1 t^2$. -/
theorem ex3_v1_zero_t2_to_t1 {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ asympThreshold 1) :
    (∫ s in t..(asympThreshold 1), 2 * t ^ 2 * asympApproxW s 1 / s ^ 3) +
      (∫ s in (asympThreshold 1)..1, t ^ 2 / s ^ 2) =
        t ^ 2 * Real.log t - t * Real.log t + ex3C1 * t ^ 2 := by
  rw [ex3_v1_zero_t2_to_t1_raw ht0 ht_hi]
  have hlog : Real.log (asympThreshold 1) = -asympThreshold 1 := by
    linarith [neg_log_asympThreshold_one]
  have ht1_ne : asympThreshold 1 ≠ 0 := ne_of_gt (asympThreshold_pos le_rfl)
  rw [hlog, ex3C1]; field_simp [ht1_ne]; ring

/-- Example 3, Equations (49) and (52): on $[t_2, t_1]$,
$\frac{t v^1(t_1, -1)}{t_1} + \int_t^{t_1} \frac{t(s^2 \ln s - s \ln s + c_1 s^2)}{s^2}\,ds =
\frac{t \ln^2 t}{2} - t^2 \ln t + (1 - c_1) t^2 + c_2 t$. -/
theorem ex3_v1_neg1_t2_to_t1 {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ asympThreshold 1) :
    t * (asympThreshold 1 * (asympThreshold 1 - 1 - Real.log (asympThreshold 1))) /
        asympThreshold 1 +
      (∫ s in t..(asympThreshold 1),
        t * (s ^ 2 * Real.log s - s * Real.log s + ex3C1 * s ^ 2) / s ^ 2) =
      t * (Real.log t) ^ 2 / 2 - t ^ 2 * Real.log t + (1 - ex3C1) * t ^ 2 + ex3C2 * t := by
  have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  have ht1_ne : asympThreshold 1 ≠ 0 := ne_of_gt ht1_pos
  have hderiv : ∀ s ∈ uIcc t (asympThreshold 1),
      HasDerivAt
        (fun x : ℝ ↦ t * (x * Real.log x - x - (Real.log x) ^ 2 / 2 + ex3C1 * x))
        (t * (s ^ 2 * Real.log s - s * Real.log s + ex3C1 * s ^ 2) / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le ht_hi] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log s + s * s⁻¹) s :=
      (hasDerivAt_id s).mul hlog
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (Real.log s * s⁻¹) s := by
      convert (hlog.pow 2).div_const 2 using 1; norm_num; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ ex3C1 * x) ex3C1 s := by
      simpa using (hasDerivAt_id s).const_mul ex3C1
    convert (((h1.sub (hasDerivAt_id s)).sub h2).add h3).const_mul t using 1
    · ext x; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · field_simp [hs0]; ring
  have hint :
      IntervalIntegrable
        (fun s : ℝ ↦ t * (s ^ 2 * Real.log s - s * Real.log s + ex3C1 * s ^ 2) / s ^ 2)
        volume t (asympThreshold 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht_hi]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog : Real.log (asympThreshold 1) = -asympThreshold 1 := by
    linarith [neg_log_asympThreshold_one]
  rw [hlog, ex3C2, ex3C1]; field_simp [ht1_ne]; ring

/-- Example 3, Equation (53): the boundary constant $c_3 = \frac{3t_2 - t_2^2}{4}$
equals `memTruncBoundaryVal 1`. -/
theorem ex3C3_eq_memTruncBoundaryVal : ex3C3 = memTruncBoundaryVal 1 := by
  unfold ex3C3 memTruncBoundaryVal
  norm_num

/-- Example 3, Equations (54)–(55): on $[e^{-1}, t_2]$,
$\int_t^{t_2} \frac{2t^2 c_3}{s^3}\,ds + \frac{t^2 v^1(t_2, 0)}{t_2^2} = c_3 + c_4 t^2$. -/
theorem ex3_v1_zero_exp_to_t2 {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ asympThreshold 2) :
    (∫ s in t..(asympThreshold 2), 2 * t ^ 2 * ex3C3 / s ^ 3) +
      t ^ 2 * ((asympThreshold 2) ^ 2 * Real.log (asympThreshold 2) -
        asympThreshold 2 * Real.log (asympThreshold 2) + ex3C1 * (asympThreshold 2) ^ 2) /
          (asympThreshold 2) ^ 2 =
      ex3C3 + ex3C4 * t ^ 2 := by
  have htne : t ≠ 0 := ne_of_gt ht0
  have ht2_pos : 0 < asympThreshold 2 := asympThreshold_pos (by decide)
  have ht2_ne : asympThreshold 2 ≠ 0 := ne_of_gt ht2_pos
  have hcongr :
      (∫ s in t..(asympThreshold 2), 2 * t ^ 2 * ex3C3 / s ^ 3) =
        (t ^ 2 * ex3C3) * ∫ s in t..(asympThreshold 2), (2 : ℝ) / s ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    ring
  rw [hcongr, integral_inv_cube ht0 ht_hi]
  have hlog2 : Real.log (asympThreshold 2) = -(1 + asympThreshold 2) / 2 := by
    linarith [neg_log_asympThreshold_two]
  rw [hlog2, ex3C4, ex3C3]
  field_simp [htne, ht2_ne]
  ring

/-- Example 3, Equations (56)–(57): on $[e^{-1}, t_2]$,
$\frac{t v^1(t_2, -1)}{t_2} + \int_t^{t_2} \frac{t(c_3 + c_4 s^2)}{s^2}\,ds =
c_3 - c_4 t^2 + c_5 t$. -/
theorem ex3_v1_neg1_exp_to_t2 {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ asympThreshold 2) :
    t * (asympThreshold 2 * (Real.log (asympThreshold 2)) ^ 2 / 2 -
        (asympThreshold 2) ^ 2 * Real.log (asympThreshold 2) +
        (1 - ex3C1) * (asympThreshold 2) ^ 2 + ex3C2 * asympThreshold 2) /
      asympThreshold 2 +
      (∫ s in t..(asympThreshold 2), t * (ex3C3 + ex3C4 * s ^ 2) / s ^ 2) =
      ex3C3 - ex3C4 * t ^ 2 + ex3C5 * t := by
  have htne : t ≠ 0 := ne_of_gt ht0
  have ht2_pos : 0 < asympThreshold 2 := asympThreshold_pos (by decide)
  have ht2_ne : asympThreshold 2 ≠ 0 := ne_of_gt ht2_pos
  have hderiv : ∀ s ∈ uIcc t (asympThreshold 2),
      HasDerivAt
        (fun x : ℝ ↦ t * (-ex3C3 / x + ex3C4 * x))
        (t * (ex3C3 + ex3C4 * s ^ 2) / s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le ht_hi] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ -ex3C3 / x) (ex3C3 / s ^ 2) s := by
      convert (hasDerivAt_inv hs0).const_mul (-ex3C3) using 1
      · ext x
        ring
      · ring
    have h2 : HasDerivAt (fun x : ℝ ↦ ex3C4 * x) ex3C4 s := by
      simpa using (hasDerivAt_id s).const_mul ex3C4
    convert (h1.add h2).const_mul t using 1
    field_simp [hs0]
  have hint :
      IntervalIntegrable
        (fun s : ℝ ↦ t * (ex3C3 + ex3C4 * s ^ 2) / s ^ 2)
        volume t (asympThreshold 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht_hi]
    intro s hs
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hs.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog2 : Real.log (asympThreshold 2) = -(1 + asympThreshold 2) / 2 := by
    linarith [neg_log_asympThreshold_two]
  rw [hlog2, ex3C5, ex3C3]
  field_simp [htne, ht2_ne]
  ring

/-- Example 3, Equations (58)–(59): on $[t_0^1, e^{-1}]$,
$e t (c_3 - c_4 e^{-2} + c_5 e^{-1}) + \int_t^{e^{-1}} \frac{t}{s}\,ds = -t \ln t + c_6 t$. -/
theorem ex3_v1_neg1_pre_threshold {t : ℝ} (ht0 : 0 < t) (ht_hi : t ≤ Real.exp (-1)) :
    Real.exp 1 * t * (ex3C3 - ex3C4 * (Real.exp (-1)) ^ 2 + ex3C5 * Real.exp (-1)) +
      (∫ s in t..(Real.exp (-1)), t / s) =
      -t * Real.log t + ex3C6 * t := by
  have hcongr :
      (∫ s in t..(Real.exp (-1)), t / s) = t * ∫ s in t..(Real.exp (-1)), (1 : ℝ) / s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    ring
  rw [hcongr, integral_inv_pos ht0 ht_hi, Real.log_exp, ex3C6]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.exp 1 * t * (ex3C3 - ex3C4 * (Real.exp (-1)) ^ 2 + ex3C5 * Real.exp (-1)) +
        t * (-1 - Real.log t)
      = Real.exp 1 * ex3C3 * t -
          (Real.exp 1 * Real.exp (-1)) * (ex3C4 * Real.exp (-1) * t) +
          (Real.exp 1 * Real.exp (-1)) * (ex3C5 * t) + t * (-1 - Real.log t) := by ring
    _ = -t * Real.log t + (ex3C5 - 1 - ex3C4 * Real.exp (-1) + Real.exp 1 * ex3C3) * t := by
      rw [hexp]; ring

/-- Example 3, Equation (60): at $t = t_0^1 = e^{-1 + c_6}$,
$-t_0^1 \ln t_0^1 + c_6 t_0^1 = t_0^1$. -/
theorem ex3_v1_neg1_at_ex3T0 :
    -ex3T0 * Real.log ex3T0 + ex3C6 * ex3T0 = ex3T0 := by
  rw [ex3T0, Real.log_exp]
  ring

/-- Poisson arrival rate parameter $\lambda_k = 2(1 + \ln t_{k+1})$ of objects of relative rank
at most `2` in the interval $(e^{-1}, t_{k+1})$. -/
noncomputable def poissonParam (k : ℕ) : ℝ :=
  2 * (1 + Real.log (asympThreshold (k + 1)))

/-- Definitional unfolding of `poissonParam`. -/
theorem poissonParam_def (k : ℕ) :
    poissonParam k = 2 * (1 + Real.log (asympThreshold (k + 1))) := rfl

/-- Boundary identity $\lambda_k = \frac{2(1 - t_{k+1})}{k + 1}$ from
$-\ln t_{k+1} = \frac{k + t_{k+1}}{k + 1}$. -/
theorem poissonParam_eq (k : ℕ) :
    poissonParam k = 2 * (1 - asympThreshold (k + 1)) / ((k : ℝ) + 1) := by
  rw [poissonParam_def]
  have hk1 : 1 ≤ k + 1 := by omega
  have hlog := neg_log_asympThreshold hk1
  have hlog' : Real.log (asympThreshold (k + 1)) =
      -(((k : ℝ) + asympThreshold (k + 1)) / ((k : ℝ) + 1)) := by
    push_cast at hlog
    linear_combination -hlog
  rw [hlog']
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1_ne]
  ring

/-- The Poisson parameter $\lambda_k$ is strictly positive for every $k \in \mathbb{N}$. -/
theorem poissonParam_pos (k : ℕ) : 0 < poissonParam k := by
  rw [poissonParam_eq]
  have hlt : 0 < 1 - asympThreshold (k + 1) :=
    sub_pos.mpr (asympThreshold_lt_one (by omega))
  positivity

/-- Poisson tail upper bound $1 - \sum_{i=0}^{k+1} \frac{e^{-\lambda_k} \lambda_k^i}{i!}$ on the
probability of at least $k + 2$ objects of relative rank `1` or `2` appearing in
$(e^{-1}, t_{k+1})$. -/
noncomputable def poissonTailBound (k : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range (k + 2),
    Real.exp (-poissonParam k) * (poissonParam k) ^ i / (Nat.factorial i : ℝ)

/-- Conditional reward gap $t_{k+1} - v^k(t_{k+1}, k) = \frac{k t_{k+1} + t_{k+1}^2}{(k + 1)^2}$
between Player A (unlimited candidate memory) and Player B (memory truncated at $k$). -/
theorem asympThreshold_sub_memTruncBoundaryVal (k : ℕ) :
    asympThreshold (k + 1) - memTruncBoundaryVal k =
      ((k : ℝ) * asympThreshold (k + 1) + (asympThreshold (k + 1)) ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  rw [memTruncBoundaryVal_def]
  have hk1_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hk1_ne]
  ring

/-- Upper bound
$\frac{k t_{k+1} + t_{k+1}^2}{(k + 1)^2}
\left(1 - \sum_{i=0}^{k+1} \frac{e^{-\lambda_k}\lambda_k^i}{i!}\right)$
on the value loss $v^\infty(0, -1) - v^k(0, -1)$ caused by restricting Player 2's candidate memory
to $k$. -/
noncomputable def memTruncErrorBound (k : ℕ) : ℝ :=
  (((k : ℝ) * asympThreshold (k + 1) + (asympThreshold (k + 1)) ^ 2) / ((k : ℝ) + 1) ^ 2) *
    poissonTailBound k

/-- Pre-threshold gap propagation (Equations (64)–(65), `\label{bound4}`–`\label{bound5}`): if
$v^k_{-1}(t) = -t \ln t + c_7 t$ on $[t_0^k, e^{-1}]$ (with $t_0^k = e^{c_7 - 1}$) and
$v^\infty_{-1}(t) = -t \ln t + c_8 t$ on $[t_0^\infty, e^{-1}]$ (with $t_0^\infty = e^{c_8 - 1}$)
satisfy $c_7 < c_8 < 0$, then $t_0^k < t_0^\infty < e^{-1}$ and the initial value gap satisfies
$0 < t_0^\infty - t_0^k \le (-e^{-1}\ln(e^{-1}) + c_8 e^{-1}) -
(-e^{-1}\ln(e^{-1}) + c_7 e^{-1})$. -/
theorem pre_threshold_gap_propagation {c7 c8 : ℝ} (hc : c7 < c8) (hc8 : c8 < 0) :
    let t0_k := Real.exp (c7 - 1)
    let t0_inf := Real.exp (c8 - 1)
    let v_k := fun t : ℝ ↦ -t * Real.log t + c7 * t
    let v_inf := fun t : ℝ ↦ -t * Real.log t + c8 * t
    t0_k < t0_inf ∧
      t0_inf < Real.exp (-1) ∧
      0 < t0_inf - t0_k ∧
      t0_inf - t0_k ≤ v_inf (Real.exp (-1)) - v_k (Real.exp (-1)) := by
  dsimp only
  have hlt1 : Real.exp (c7 - 1) < Real.exp (c8 - 1) := Real.exp_lt_exp.mpr (by linarith)
  have hlt2 : Real.exp (c8 - 1) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  refine ⟨hlt1, hlt2, sub_pos.mpr hlt1, ?_⟩
  have hv_inf : -Real.exp (c8 - 1) * Real.log (Real.exp (c8 - 1)) + c8 * Real.exp (c8 - 1) =
      Real.exp (c8 - 1) := by
    rw [Real.log_exp]
    ring
  have hv_k_le :
      -Real.exp (c8 - 1) * Real.log (Real.exp (c8 - 1)) + c7 * Real.exp (c8 - 1) ≤
        Real.exp (c7 - 1) := by
    rw [Real.log_exp]
    have h1 :
        -Real.exp (c8 - 1) * (c8 - 1) + c7 * Real.exp (c8 - 1) =
          Real.exp (c8 - 1) * (1 - (c8 - c7)) := by
      ring
    rw [h1]
    have hexp_bound : 1 - (c8 - c7) ≤ Real.exp (-(c8 - c7)) := by
      have := Real.add_one_le_exp (-(c8 - c7))
      linarith
    calc
      Real.exp (c8 - 1) * (1 - (c8 - c7))
        ≤ Real.exp (c8 - 1) * Real.exp (-(c8 - c7)) :=
          mul_le_mul_of_nonneg_left hexp_bound (le_of_lt (Real.exp_pos _))
      _ = Real.exp (c7 - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hdiff_at_t0inf :
      Real.exp (c8 - 1) - Real.exp (c7 - 1) ≤ (c8 - c7) * Real.exp (c8 - 1) := by
    linarith
  have hdiff_at_exp :
      (-Real.exp (-1) * Real.log (Real.exp (-1)) + c8 * Real.exp (-1)) -
        (-Real.exp (-1) * Real.log (Real.exp (-1)) + c7 * Real.exp (-1)) =
      (c8 - c7) * Real.exp (-1) := by
    ring
  rw [hdiff_at_exp]
  have hmono : (c8 - c7) * Real.exp (c8 - 1) ≤ (c8 - c7) * Real.exp (-1) :=
    mul_le_mul_of_nonneg_left (le_of_lt hlt2) (by linarith)
  linarith

end Papers.arxiv_2409_04153
