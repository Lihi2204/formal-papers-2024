module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Le,
   "Generative Modeling with Diffusion", arXiv:2412.10948 (v1),
   https://arxiv.org/abs/2412.10948. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.10948/README.md.
-/

public import «Papers».arxiv_2412_10948.Schedule

/-!
# Linear-$\beta$ Time Discretization and Cumulative-Time Repair

This module formalizes Appendix B (`\label{sec:time_discretization}`, Algorithm 3
`\label{discretization_algo}`) of Justin Le, *"Generative Modeling with Diffusion"*,
`arXiv:2412.10948v1`, including the linear-$\beta$ noise schedule, the literal Algorithm 3
formula, its discrepancy with $\beta(t_n) = \sqrt{1 - e^{-2t_n}}$, and the repaired cumulative-time
discretization.

## Main declarations

* `Papers.«arxiv-2412.10948».linearBetaSchedule`, `linearBetaSchedule_def`,
  `linearBetaSchedule_apply`, `linearBetaSchedule_one`, `linearBetaSchedule_self`,
  `strictMonoOn_linearBetaSchedule`, `linearBetaSchedule_pos`, `linearBetaSchedule_lt_one`,
  `linearBetaSchedule_bounds`.
* `Papers.«arxiv-2412.10948».algo3StepSize`, `algo3StepSize_def`, `algo3StepSize_apply`,
  `Papers.«arxiv-2412.10948».algo3Time`, `algo3Time_def`, `algo3Time_apply`, `algo3Time_zero`,
  `strictMonoOn_algo3StepSize`, `betaSchedule_algo3Time_one`, `betaSchedule_algo3Time_one_ne`.
* `Papers.«arxiv-2412.10948».repairedScheduleTime`, `repairedScheduleTime_def`,
  `repairedScheduleTime_apply`, `repairedScheduleTime_zero`, `repairedScheduleTime_of_pos`,
  `strictMonoOn_repairedScheduleTime`.
* `Papers.«arxiv-2412.10948».repairedScheduleStepSize`, `repairedScheduleStepSize_def`,
  `repairedScheduleStepSize_apply`, `repairedScheduleStepSize_pos`,
  `Papers.«arxiv-2412.10948».repairedTimeGrid`, `repairedTimeGrid_numSteps`,
  `repairedTimeGrid_stepSize`, `repairedTimeGrid_timePoint_eq`, `repairedTimeGrid_beta_eq`,
  `strictMonoOn_repairedScheduleStepSize_ge_two`, `repairedScheduleStep1_lt_step2_iff`,
  `repairedScheduleStep1_lt_step2_of_le`, `repairedScheduleStep2_lt_step1_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10948v1`):
* Appendix B (`\label{sec:time_discretization}`, Algorithm 3 `\label{discretization_algo}`):
  `linearBetaSchedule`, `algo3StepSize`, `algo3Time`, `repairedScheduleTime`,
  `repairedScheduleStepSize`, and `repairedTimeGrid`.

## Formalization notes

* In Appendix B (Algorithm 3, `\label{discretization_algo}`) of `arXiv:2412.10948v1`, the step
  sizes are specified as $\Delta t_n = -\frac{1}{2}\ln(1 - \beta_n)$ and summed into
  $t_n = \sum_{k=1}^n \Delta t_k$, omitting the square on $\beta_n$ in
  $\beta_n = \sqrt{1 - e^{-2t_n}}$ and applying the cumulative-time inverse formula to $\Delta t_n$
  rather than $t_n$. Consequently, $\beta(t_1) = \sqrt{\beta_1} \ne \beta_1$ for
  $0 < \beta_1 < 1$ (`betaSchedule_algo3Time_one_ne`). Defining cumulative times $t_0 = 0$ and
  $t_n = -\frac{1}{2}\ln(1 - \beta_n^2)$ for $n \ge 1$ (`repairedScheduleTime`) with increments
  $\Delta t_n = t_n - t_{n-1}$ (`repairedScheduleStepSize`) recovers $\beta(t_n) = \beta_n$ for
  all $1 \le n \le N$ (`repairedTimeGrid_beta_eq`).
* In Appendix B (`\label{sec:time_discretization}`) of `arXiv:2412.10948v1`, the text states
  that $\Delta t_n$ increases with respect to $n$. For the repaired cumulative schedule,
  $\Delta t_n$ is strictly increasing for $2 \le n \le N$
  (`strictMonoOn_repairedScheduleStepSize_ge_two`), whereas $\Delta t_1 < \Delta t_2$ holds for
  $N \ge 3$ if and only if $\beta_1^2(1 - \beta_1^2) < 2\beta_1 h + h^2$ where
  $h = (\beta_N - \beta_1)/(N - 1)$ (`repairedScheduleStep1_lt_step2_iff`), which holds whenever
  $\beta_1 \le h$ (`repairedScheduleStep1_lt_step2_of_le`) but fails for
  $(N, \beta_1, \beta_3) = (3, 1/2, 3/4)$ (`repairedScheduleStep2_lt_step1_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_10948

section LinearBetaDiscretization

/-- Linear noise schedule $\beta_n = \beta_1 + \frac{\beta_N - \beta_1}{N - 1}(n - 1)$
interpolating linearly from $\beta_1$ at $n = 1$ to $\beta_N$ at $n = N$. -/
def linearBetaSchedule (N : ℕ) (β₁ βN : ℝ) (n : ℕ) : ℝ :=
  β₁ + (βN - β₁) / ((N : ℝ) - 1) * ((n : ℝ) - 1)

/-- Definitional function equality for `linearBetaSchedule`. -/
theorem linearBetaSchedule_def (N : ℕ) (β₁ βN : ℝ) :
    linearBetaSchedule N β₁ βN =
      fun n : ℕ ↦ β₁ + (βN - β₁) / ((N : ℝ) - 1) * ((n : ℝ) - 1) := rfl

/-- Pointwise evaluation of `linearBetaSchedule`. -/
@[simp, grind =]
theorem linearBetaSchedule_apply (N : ℕ) (β₁ βN : ℝ) (n : ℕ) :
    linearBetaSchedule N β₁ βN n = β₁ + (βN - β₁) / ((N : ℝ) - 1) * ((n : ℝ) - 1) := rfl

/-- Evaluation of `linearBetaSchedule` at $n = 1$ equals $\beta_1$. -/
theorem linearBetaSchedule_one (N : ℕ) (β₁ βN : ℝ) :
    linearBetaSchedule N β₁ βN 1 = β₁ := by
  simp

/-- Evaluation of `linearBetaSchedule` at $n = N$ equals $\beta_N$ for $N \ge 2$. -/
theorem linearBetaSchedule_self {N : ℕ} (hN : 2 ≤ N) (β₁ βN : ℝ) :
    linearBetaSchedule N β₁ βN N = βN := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  rw [linearBetaSchedule_apply, div_mul_cancel₀ _ hN1]
  ring

/-- Strict monotonicity of `linearBetaSchedule N β₁ βN` on $\{1, \ldots, N\}$ for
$N \ge 2$ and $\beta_1 < \beta_N$. -/
theorem strictMonoOn_linearBetaSchedule {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ} (hβ : β₁ < βN) :
    StrictMonoOn (linearBetaSchedule N β₁ βN) (Set.Icc 1 N) := by
  intro m _ n _ hmn
  simp only [linearBetaSchedule_apply]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  have hstep : 0 < (βN - β₁) / ((N : ℝ) - 1) := div_pos (sub_pos.mpr hβ) hN1
  have hmnR : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  nlinarith

/-- Strict positivity of `linearBetaSchedule N β₁ βN n` for $N \ge 2$,
$0 < \beta_1 < \beta_N$, and $1 \le n$. -/
theorem linearBetaSchedule_pos {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) {n : ℕ} (hn₁ : 1 ≤ n) :
    0 < linearBetaSchedule N β₁ βN n := by
  rw [linearBetaSchedule_apply]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  have hstep : 0 < (βN - β₁) / ((N : ℝ) - 1) := div_pos (sub_pos.mpr hβ) hN1
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn₁
  have hmul : 0 ≤ (βN - β₁) / ((N : ℝ) - 1) * ((n : ℝ) - 1) :=
    mul_nonneg hstep.le (sub_nonneg.mpr hnR)
  linarith

/-- Strict upper bound `linearBetaSchedule N β₁ βN n < 1` for $N \ge 2$,
$\beta_1 < \beta_N < 1$, and $n \le N$. -/
theorem linearBetaSchedule_lt_one {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ : β₁ < βN) (hβN : βN < 1) {n : ℕ} (hnN : n ≤ N) :
    linearBetaSchedule N β₁ βN n < 1 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  have hstep : 0 < (βN - β₁) / ((N : ℝ) - 1) := div_pos (sub_pos.mpr hβ) hN1
  have hnR : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have hle : linearBetaSchedule N β₁ βN n ≤ linearBetaSchedule N β₁ βN N := by
    simp only [linearBetaSchedule_apply]
    nlinarith
  rw [linearBetaSchedule_self hN] at hle
  linarith

/-- Two-sided open-unit-interval bounds $0 < \beta_n < 1$ for `linearBetaSchedule`
when $N \ge 2$, $0 < \beta_1 < \beta_N < 1$, and $1 \le n \le N$. -/
theorem linearBetaSchedule_bounds {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) {n : ℕ} (hn₁ : 1 ≤ n) (hnN : n ≤ N) :
    0 < linearBetaSchedule N β₁ βN n ∧ linearBetaSchedule N β₁ βN n < 1 :=
  ⟨linearBetaSchedule_pos hN hβ₁ hβ hn₁, linearBetaSchedule_lt_one hN hβ hβN hnN⟩

/-- Literal step-size expression $\Delta t_n = -\frac{1}{2}\ln(1 - \beta_n)$ written in
Appendix B (Algorithm 3) of `arXiv:2412.10948v1`. -/
def algo3StepSize (N : ℕ) (β₁ βN : ℝ) (n : ℕ) : ℝ :=
  -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n)

/-- Definitional function equality for `algo3StepSize`. -/
theorem algo3StepSize_def (N : ℕ) (β₁ βN : ℝ) :
    algo3StepSize N β₁ βN = fun n ↦ -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n) := rfl

/-- Pointwise evaluation of `algo3StepSize`. -/
@[simp, grind =]
theorem algo3StepSize_apply (N : ℕ) (β₁ βN : ℝ) (n : ℕ) :
    algo3StepSize N β₁ βN n = -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n) := rfl

/-- Literal cumulative time sum $t_n = \sum_{k=1}^n \Delta t_k$ from Appendix B (Algorithm 3) of
`arXiv:2412.10948v1`. -/
def algo3Time (N : ℕ) (β₁ βN : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, algo3StepSize N β₁ βN k

/-- Definitional function equality for `algo3Time`. -/
theorem algo3Time_def (N : ℕ) (β₁ βN : ℝ) :
    algo3Time N β₁ βN = fun n ↦ ∑ k ∈ Finset.Icc 1 n, algo3StepSize N β₁ βN k := rfl

/-- Pointwise evaluation of `algo3Time`. -/
@[simp, grind =]
theorem algo3Time_apply (N : ℕ) (β₁ βN : ℝ) (n : ℕ) :
    algo3Time N β₁ βN n = ∑ k ∈ Finset.Icc 1 n, algo3StepSize N β₁ βN k := rfl

/-- At $n = 0$, the empty sum `algo3Time N β₁ βN 0` vanishes. -/
theorem algo3Time_zero (N : ℕ) (β₁ βN : ℝ) : algo3Time N β₁ βN 0 = 0 := by
  simp

/-- Strict monotonicity of `algo3StepSize N β₁ βN` on $\{1, \ldots, N\}$ for
$N \ge 2$ and $\beta_1 < \beta_N < 1$. -/
theorem strictMonoOn_algo3StepSize {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ : β₁ < βN) (hβN : βN < 1) :
    StrictMonoOn (algo3StepSize N β₁ βN) (Set.Icc 1 N) := by
  intro m hm n hn hmn
  simp only [Set.mem_Icc] at hm hn
  simp only [algo3StepSize_apply]
  have hlt : linearBetaSchedule N β₁ βN m < linearBetaSchedule N β₁ βN n :=
    strictMonoOn_linearBetaSchedule hN hβ hm hn hmn
  have hn1 : linearBetaSchedule N β₁ βN n < 1 :=
    linearBetaSchedule_lt_one hN hβ hβN hn.2
  have hlog : Real.log (1 - linearBetaSchedule N β₁ βN n) <
      Real.log (1 - linearBetaSchedule N β₁ βN m) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

/-- At step $n = 1$, evaluating `betaSchedule` at `algo3Time` yields
$\sqrt{\beta_1}$ rather than $\beta_1$ for $\beta_1 < 1$. -/
theorem betaSchedule_algo3Time_one (N : ℕ) {β₁ : ℝ}
    (hβ₁ : β₁ < 1) (βN : ℝ) :
    betaSchedule (algo3Time N β₁ βN 1) = Real.sqrt β₁ := by
  rw [algo3Time_apply, Finset.Icc_self, Finset.sum_singleton, algo3StepSize_apply,
    linearBetaSchedule_one, betaSchedule_apply]
  have h2 : -2 * (-(1 / 2) * Real.log (1 - β₁)) = Real.log (1 - β₁) := by ring
  rw [h2, Real.exp_log (by linarith)]
  have hsub : 1 - (1 - β₁) = β₁ := by ring
  rw [hsub]

/-- Discrepancy witness for Algorithm 3: for $0 < \beta_1 < 1$,
$\beta(t_1^{\mathrm{algo3}}) \ne \beta_1$. -/
theorem betaSchedule_algo3Time_one_ne (N : ℕ) {β₁ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁' : β₁ < 1) (βN : ℝ) :
    betaSchedule (algo3Time N β₁ βN 1) ≠ linearBetaSchedule N β₁ βN 1 := by
  rw [betaSchedule_algo3Time_one N hβ₁' βN, linearBetaSchedule_one]
  intro heq
  have hsq : Real.sqrt β₁ ^ 2 = β₁ ^ 2 := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt hβ₁.le] at hsq
  nlinarith

/-- Repaired cumulative discrete time point $t_0 = 0$ and
$t_n = -\frac{1}{2}\ln(1 - \beta_n^2)$ for $n \ge 1$ under the linear $\beta$-schedule. -/
def repairedScheduleTime (N : ℕ) (β₁ βN : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2)

/-- Definitional function equality for `repairedScheduleTime`. -/
theorem repairedScheduleTime_def (N : ℕ) (β₁ βN : ℝ) :
    repairedScheduleTime N β₁ βN =
      fun n ↦ if n = 0 then 0 else -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2) :=
  rfl

/-- Pointwise evaluation of `repairedScheduleTime`. -/
@[simp, grind =]
theorem repairedScheduleTime_apply (N : ℕ) (β₁ βN : ℝ) (n : ℕ) :
    repairedScheduleTime N β₁ βN n =
      if n = 0 then 0 else -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2) :=
  rfl

/-- Initial repaired cumulative time $t_0 = 0$. -/
theorem repairedScheduleTime_zero (N : ℕ) (β₁ βN : ℝ) :
    repairedScheduleTime N β₁ βN 0 = 0 := by
  simp

/-- Formula $t_n = -\frac{1}{2}\ln(1 - \beta_n^2)$ for `repairedScheduleTime` when
$n > 0$. -/
theorem repairedScheduleTime_of_pos (N : ℕ) (β₁ βN : ℝ) {n : ℕ} (hn : 0 < n) :
    repairedScheduleTime N β₁ βN n =
      -(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2) := by
  simp [hn.ne']

/-- Strict monotonicity of `repairedScheduleTime N β₁ βN` on $\{0, \ldots, N\}$ for
$N \ge 2$ and $0 < \beta_1 < \beta_N < 1$. -/
theorem strictMonoOn_repairedScheduleTime {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) :
    StrictMonoOn (repairedScheduleTime N β₁ βN) (Set.Iic N) := by
  intro m hm n hn hmn
  simp only [Set.mem_Iic] at hm hn
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmn
  have hn_bounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN hn_pos hn
  rw [repairedScheduleTime_of_pos N β₁ βN hn_pos]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [repairedScheduleTime_zero]
    have hlog_neg : Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2) < 0 := by
      rw [Real.log_neg_iff (by nlinarith)]
      nlinarith
    linarith
  · rw [repairedScheduleTime_of_pos N β₁ βN hm_pos]
    have hm_bounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN hm_pos hm
    have hlt : linearBetaSchedule N β₁ βN m < linearBetaSchedule N β₁ βN n :=
      strictMonoOn_linearBetaSchedule hN hβ ⟨hm_pos, hm⟩ ⟨hn_pos, hn⟩ hmn
    have hsq_lt : linearBetaSchedule N β₁ βN m ^ 2 < linearBetaSchedule N β₁ βN n ^ 2 := by
      nlinarith [hm_bounds.1]
    have hlog_lt : Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2) <
        Real.log (1 - linearBetaSchedule N β₁ βN m ^ 2) :=
      Real.log_lt_log (by nlinarith) (by linarith)
    linarith

/-- Repaired discrete step size $\Delta t_{i+1} = t_{i+1} - t_i$ for
$i \in \{0, \ldots, N - 1\}$. -/
def repairedScheduleStepSize (N : ℕ) (β₁ βN : ℝ) (i : Fin N) : ℝ :=
  repairedScheduleTime N β₁ βN (i.1 + 1) - repairedScheduleTime N β₁ βN i.1

/-- Definitional function equality for `repairedScheduleStepSize`. -/
theorem repairedScheduleStepSize_def (N : ℕ) (β₁ βN : ℝ) :
    repairedScheduleStepSize N β₁ βN =
      fun i ↦ repairedScheduleTime N β₁ βN (i.1 + 1) - repairedScheduleTime N β₁ βN i.1 :=
  rfl

/-- Pointwise evaluation of `repairedScheduleStepSize`. -/
@[simp, grind =]
theorem repairedScheduleStepSize_apply (N : ℕ) (β₁ βN : ℝ) (i : Fin N) :
    repairedScheduleStepSize N β₁ βN i =
      repairedScheduleTime N β₁ βN (i.1 + 1) - repairedScheduleTime N β₁ βN i.1 :=
  rfl

/-- Strict positivity of every repaired step size $\Delta t_{i+1} > 0$ for $N \ge 2$ and
$0 < \beta_1 < \beta_N < 1$. -/
theorem repairedScheduleStepSize_pos {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) (i : Fin N) :
    0 < repairedScheduleStepSize N β₁ βN i := by
  rw [repairedScheduleStepSize_apply, sub_pos]
  exact strictMonoOn_repairedScheduleTime hN hβ₁ hβ hβN (Nat.le_of_lt i.2) i.2
    (Nat.lt_succ_self i.1)

/-- `TimeGrid` induced by the repaired linear-$\beta$ time discretization for $N \ge 2$ and
$0 < \beta_1 < \beta_N < 1$. -/
def repairedTimeGrid {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) : TimeGrid where
  numSteps := N
  stepSize := repairedScheduleStepSize N β₁ βN
  stepSize_pos := repairedScheduleStepSize_pos hN hβ₁ hβ hβN

/-- Step count of `repairedTimeGrid`. -/
@[simp]
theorem repairedTimeGrid_numSteps {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) :
    (repairedTimeGrid hN hβ₁ hβ hβN).numSteps = N := rfl

/-- Step sizes of `repairedTimeGrid`. -/
@[simp]
theorem repairedTimeGrid_stepSize {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) (i : Fin N) :
    (repairedTimeGrid hN hβ₁ hβ hβN).stepSize i = repairedScheduleStepSize N β₁ βN i := rfl

/-- Cumulative time points of `repairedTimeGrid` agree with `repairedScheduleTime`
for all $n \le N$. -/
theorem repairedTimeGrid_timePoint_eq {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) {n : ℕ} (hn : n ≤ N) :
    (repairedTimeGrid hN hβ₁ hβ hβN).timePoint n = repairedScheduleTime N β₁ βN n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < (repairedTimeGrid hN hβ₁ hβ hβN).numSteps := hn
    rw [TimeGrid.timePoint_succ _ hk_lt]
    change (repairedTimeGrid hN hβ₁ hβ hβN).timePoint k +
        repairedScheduleStepSize N β₁ βN ⟨k, hn⟩ = repairedScheduleTime N β₁ βN (k + 1)
    rw [ih (Nat.le_of_lt hn), repairedScheduleStepSize_apply]
    ring

/-- The repaired `TimeGrid` reproduces the target linear schedule
`(repairedTimeGrid hN hβ₁ hβ hβN).beta n = linearBetaSchedule N β₁ βN n` for all $1 \le n \le N$. -/
theorem repairedTimeGrid_beta_eq {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) {n : ℕ} (hn₁ : 1 ≤ n) (hnN : n ≤ N) :
    (repairedTimeGrid hN hβ₁ hβ hβN).beta n = linearBetaSchedule N β₁ βN n := by
  have hbounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN hn₁ hnN
  rw [TimeGrid.beta_apply, repairedTimeGrid_timePoint_eq hN hβ₁ hβ hβN hnN,
    repairedScheduleTime_of_pos N β₁ βN hn₁, betaSchedule_apply]
  have hexp_arg :
      -2 * (-(1 / 2) * Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2)) =
        Real.log (1 - linearBetaSchedule N β₁ βN n ^ 2) := by
    ring
  rw [hexp_arg, Real.exp_log (by nlinarith)]
  have hsub : 1 - (1 - linearBetaSchedule N β₁ βN n ^ 2) =
      linearBetaSchedule N β₁ βN n ^ 2 := by
    ring
  rw [hsub, Real.sqrt_sq hbounds.1.le]

private lemma repairedScheduleStepSize_eq_half_log_div {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) {k : ℕ} (hk₁ : 1 ≤ k) (hkN : k < N) :
    repairedScheduleStepSize N β₁ βN ⟨k, hkN⟩ =
      (1 / 2) * Real.log
        ((1 - linearBetaSchedule N β₁ βN k ^ 2) /
          (1 - linearBetaSchedule N β₁ βN (k + 1) ^ 2)) := by
  have hk_bounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN hk₁ (Nat.le_of_lt hkN)
  have hk1_bounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN (by omega) hkN
  rw [repairedScheduleStepSize_apply, repairedScheduleTime_of_pos N β₁ βN (by omega),
    repairedScheduleTime_of_pos N β₁ βN hk₁,
    Real.log_div (by nlinarith) (by nlinarith)]
  ring

private lemma half_log_ratio_lt {bm bm1 bn bn1 h : ℝ}
    (hbm_pos : 0 < bm) (hh_pos : 0 < h) (hbm1 : bm1 = bm + h) (hbn1 : bn1 = bn + h)
    (hbm1_le_bn : bm1 ≤ bn) (hbn1_lt : bn1 < 1) :
    (1 / 2) * Real.log ((1 - bm ^ 2) / (1 - bm1 ^ 2)) <
      (1 / 2) * Real.log ((1 - bn ^ 2) / (1 - bn1 ^ 2)) := by
  have hbm_lt_bn : bm < bn := by linarith
  have hbm1_pos : 0 < bm1 := by linarith
  have hbm1_lt_one : bm1 < 1 := by linarith
  have hbn_pos : 0 < bn := by linarith
  have hbn_lt_one : bn < 1 := by linarith
  have hnum_lt : bm1 ^ 2 - bm ^ 2 < bn1 ^ 2 - bn ^ 2 := by
    rw [hbm1, hbn1]
    nlinarith
  have hden_lt : 1 - bn1 ^ 2 < 1 - bm1 ^ 2 := by nlinarith
  have hden_n1_pos : 0 < 1 - bn1 ^ 2 := by nlinarith
  have hden_m1_pos : 0 < 1 - bm1 ^ 2 := by nlinarith
  have hnum_n_nonneg : 0 ≤ bn1 ^ 2 - bn ^ 2 := by
    rw [hbn1]
    nlinarith
  have hfrac_lt :
      (bm1 ^ 2 - bm ^ 2) / (1 - bm1 ^ 2) < (bn1 ^ 2 - bn ^ 2) / (1 - bn1 ^ 2) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt hden_m1_pos)
      (div_le_div_of_nonneg_left hnum_n_nonneg hden_n1_pos hden_lt.le)
  have hratio_m :
      (1 - bm ^ 2) / (1 - bm1 ^ 2) = 1 + (bm1 ^ 2 - bm ^ 2) / (1 - bm1 ^ 2) := by
    field_simp [hden_m1_pos.ne']
    ring
  have hratio_n :
      (1 - bn ^ 2) / (1 - bn1 ^ 2) = 1 + (bn1 ^ 2 - bn ^ 2) / (1 - bn1 ^ 2) := by
    field_simp [hden_n1_pos.ne']
    ring
  have hratio_pos : 0 < (1 - bm ^ 2) / (1 - bm1 ^ 2) :=
    div_pos (by nlinarith) hden_m1_pos
  have hlog_lt :
      Real.log ((1 - bm ^ 2) / (1 - bm1 ^ 2)) < Real.log ((1 - bn ^ 2) / (1 - bn1 ^ 2)) :=
    Real.log_lt_log hratio_pos (by linarith [hratio_m, hratio_n, hfrac_lt])
  linarith

/-- For $N \ge 2$ and $0 < \beta_1 < \beta_N < 1$, the repaired step sizes $\Delta t_n$ are
strictly increasing for $2 \le n \le N$ (corresponding to indices $i \in \mathrm{Fin}\ N$ with
$1 \le i$). -/
theorem strictMonoOn_repairedScheduleStepSize_ge_two {N : ℕ} (hN : 2 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) :
    StrictMonoOn (repairedScheduleStepSize N β₁ βN) {i : Fin N | 1 ≤ i.1} := by
  intro i hi j hj hij
  simp only [Set.mem_ofPred_eq] at hi hj
  rcases i with ⟨m, hmN⟩
  rcases j with ⟨n, hnN⟩
  change m < n at hij
  change 1 ≤ m at hi
  change 1 ≤ n at hj
  rw [repairedScheduleStepSize_eq_half_log_div hN hβ₁ hβ hβN hi hmN,
    repairedScheduleStepSize_eq_half_log_div hN hβ₁ hβ hβN hj hnN]
  have hm_bounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN hi (Nat.le_of_lt hmN)
  have hn1_bounds := linearBetaSchedule_bounds hN hβ₁ hβ hβN (by omega) hnN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  set h : ℝ := (βN - β₁) / ((N : ℝ) - 1)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hβ) hN1
  have hm_succ : linearBetaSchedule N β₁ βN (m + 1) = linearBetaSchedule N β₁ βN m + h := by
    simp only [linearBetaSchedule_apply, h, Nat.cast_add, Nat.cast_one]
    ring
  have hn_succ : linearBetaSchedule N β₁ βN (n + 1) = linearBetaSchedule N β₁ βN n + h := by
    simp only [linearBetaSchedule_apply, h, Nat.cast_add, Nat.cast_one]
    ring
  have hbm1_le_bn : linearBetaSchedule N β₁ βN (m + 1) ≤ linearBetaSchedule N β₁ βN n := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hmn | hmn
    · have hmn' : m + 1 = n := hmn
      rw [hmn']
    · exact (strictMonoOn_linearBetaSchedule hN hβ
        ⟨by omega, hmN⟩ ⟨hj, Nat.le_of_lt hnN⟩ hmn).le
  exact half_log_ratio_lt hm_bounds.1 hh_pos hm_succ hn_succ hbm1_le_bn hn1_bounds.2

/-- For $N \ge 3$ and $0 < \beta_1 < \beta_N < 1$, the first repaired increment is strictly
smaller than the second ($\Delta t_1 < \Delta t_2$) if and only if
$\beta_1^2(1 - \beta_1^2) < 2\beta_1 h + h^2$, where $h = (\beta_N - \beta_1)/(N - 1)$. -/
theorem repairedScheduleStep1_lt_step2_iff {N : ℕ} (hN : 3 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1) :
    repairedScheduleStepSize N β₁ βN ⟨0, by omega⟩ <
        repairedScheduleStepSize N β₁ βN ⟨1, by omega⟩ ↔
      β₁ ^ 2 * (1 - β₁ ^ 2) <
        2 * β₁ * ((βN - β₁) / ((N : ℝ) - 1)) + ((βN - β₁) / ((N : ℝ) - 1)) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hb2_bounds :=
    linearBetaSchedule_bounds hN2 hβ₁ hβ hβN (n := 2) (by omega) (by omega)
  set h : ℝ := (βN - β₁) / ((N : ℝ) - 1)
  have hb2_eq : linearBetaSchedule N β₁ βN 2 = β₁ + h := by
    simp only [linearBetaSchedule_apply, h, Nat.cast_ofNat]
    ring
  have hstep1 :
      repairedScheduleStepSize N β₁ βN ⟨0, by omega⟩ = -(1 / 2) * Real.log (1 - β₁ ^ 2) := by
    simp [repairedScheduleStepSize_apply]
  have hstep2 :
      repairedScheduleStepSize N β₁ βN ⟨1, by omega⟩ =
        -(1 / 2) * Real.log (1 - (β₁ + h) ^ 2) - (-(1 / 2) * Real.log (1 - β₁ ^ 2)) := by
    rw [repairedScheduleStepSize_apply,
      repairedScheduleTime_of_pos N β₁ βN (n := 2) (by omega),
      repairedScheduleTime_of_pos N β₁ βN (n := 1) (by omega),
      linearBetaSchedule_one, hb2_eq]
  rw [hstep1, hstep2]
  have h1b_pos : 0 < 1 - β₁ ^ 2 := by nlinarith
  have h1bh_pos : 0 < 1 - (β₁ + h) ^ 2 := by
    rw [← hb2_eq]
    nlinarith [hb2_bounds.1, hb2_bounds.2]
  have hlog_pow : Real.log ((1 - β₁ ^ 2) ^ 2) = 2 * Real.log (1 - β₁ ^ 2) := by
    rw [Real.log_pow]
    norm_num
  calc
    -(1 / 2) * Real.log (1 - β₁ ^ 2) <
        -(1 / 2) * Real.log (1 - (β₁ + h) ^ 2) - (-(1 / 2) * Real.log (1 - β₁ ^ 2))
      ↔ Real.log (1 - (β₁ + h) ^ 2) < 2 * Real.log (1 - β₁ ^ 2) := by
        constructor <;> intro hlt <;> linarith
    _ ↔ Real.log (1 - (β₁ + h) ^ 2) < Real.log ((1 - β₁ ^ 2) ^ 2) := by
        rw [hlog_pow]
    _ ↔ 1 - (β₁ + h) ^ 2 < (1 - β₁ ^ 2) ^ 2 :=
        Real.log_lt_log_iff h1bh_pos (sq_pos_of_pos h1b_pos)
    _ ↔ β₁ ^ 2 * (1 - β₁ ^ 2) < 2 * β₁ * h + h ^ 2 := by
        constructor <;> intro hlt <;> linarith

/-- Sufficient condition $\beta_1 \le (\beta_N - \beta_1)/(N - 1)$ ensuring
$\Delta t_1 < \Delta t_2$ for the repaired linear-$\beta$ schedule with $N \ge 3$ and
$0 < \beta_1 < \beta_N < 1$. -/
theorem repairedScheduleStep1_lt_step2_of_le {N : ℕ} (hN : 3 ≤ N) {β₁ βN : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < βN) (hβN : βN < 1)
    (hle : β₁ ≤ (βN - β₁) / ((N : ℝ) - 1)) :
    repairedScheduleStepSize N β₁ βN ⟨0, by omega⟩ <
      repairedScheduleStepSize N β₁ βN ⟨1, by omega⟩ := by
  rw [repairedScheduleStep1_lt_step2_iff hN hβ₁ hβ hβN]
  set h : ℝ := (βN - β₁) / ((N : ℝ) - 1)
  have h1 : β₁ ^ 2 * (1 - β₁ ^ 2) < β₁ ^ 2 :=
    mul_lt_of_lt_one_right (sq_pos_of_pos hβ₁) (by nlinarith)
  have h2 : β₁ ^ 2 ≤ h ^ 2 := by nlinarith
  have h3 : 0 < 2 * β₁ * h := by nlinarith
  linarith

/-- Concrete counterexample $(N, \beta_1, \beta_3) = (3, 1/2, 3/4)$ showing that
$\Delta t_2 < \Delta t_1$ can occur when $\beta_1 > (\beta_N - \beta_1)/(N - 1)$. -/
theorem repairedScheduleStep2_lt_step1_witness :
    repairedScheduleStepSize 3 (1 / 2) (3 / 4) ⟨1, by omega⟩ <
      repairedScheduleStepSize 3 (1 / 2) (3 / 4) ⟨0, by omega⟩ := by
  have hb2_eq : linearBetaSchedule 3 (1 / 2) (3 / 4) 2 = 5 / 8 := by
    simp only [linearBetaSchedule_apply]
    norm_num
  have hstep1 :
      repairedScheduleStepSize 3 (1 / 2) (3 / 4) ⟨0, by omega⟩ =
        -(1 / 2) * Real.log (3 / 4) := by
    simp only [repairedScheduleStepSize_apply, repairedScheduleTime_zero, sub_zero]
    rw [repairedScheduleTime_of_pos 3 (1 / 2) (3 / 4) (by omega), linearBetaSchedule_one]
    norm_num
  have hstep2 :
      repairedScheduleStepSize 3 (1 / 2) (3 / 4) ⟨1, by omega⟩ =
        -(1 / 2) * Real.log (39 / 64) - (-(1 / 2) * Real.log (3 / 4)) := by
    simp only [repairedScheduleStepSize_apply]
    rw [repairedScheduleTime_of_pos 3 (1 / 2) (3 / 4) (by omega),
      repairedScheduleTime_of_pos 3 (1 / 2) (3 / 4) (by omega),
      linearBetaSchedule_one, hb2_eq]
    norm_num
  rw [hstep1, hstep2]
  have hlog : Real.log (9 / 16) < Real.log (39 / 64) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hpow : Real.log (9 / 16) = 2 * Real.log (3 / 4) := by
    have h9 : (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
    rw [h9, Real.log_pow]
    norm_num
  linarith

end LinearBetaDiscretization

end Papers.arxiv_2412_10948
