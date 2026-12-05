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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Continuous and Discrete Noise Schedules for Diffusion Models

This module formalizes the continuous forward-process noise schedules $\gamma(t)$ and $\beta(t)$
and discrete time grids $\{t_n\}_{n=0}^N$ from Justin Le, *"Generative Modeling with Diffusion"*,
`arXiv:2412.10948v1`.

## Main declarations

* **Continuous noise schedules**:
  * `Papers.«arxiv-2412.10948».gammaSchedule`, `gammaSchedule_def`, `gammaSchedule_apply`,
    `gammaSchedule_zero`, `gammaSchedule_pos`, `gammaSchedule_le_one`, `gammaSchedule_lt_one`,
    `gammaSchedule_add`, `continuous_gammaSchedule`, `strictAnti_gammaSchedule`,
    `tendsto_gammaSchedule_atTop`.
  * `Papers.«arxiv-2412.10948».betaSchedule`, `betaSchedule_def`, `betaSchedule_apply`,
    `betaSchedule_zero`, `betaSchedule_nonneg`, `betaSchedule_sq`,
    `gammaSchedule_sq_add_betaSchedule_sq`, `betaSchedule_pos`, `betaSchedule_lt_one`,
    `continuous_betaSchedule`, `strictMonoOn_betaSchedule`, `tendsto_betaSchedule_atTop`,
    `betaSchedule_semigroup_sq`.
* **Discrete time grids**:
  * `Papers.«arxiv-2412.10948».TimeGrid`, `TimeGrid.timePoint`, `TimeGrid.timePoint_def`,
    `TimeGrid.timePoint_apply`, `TimeGrid.timePoint_zero`, `TimeGrid.timePoint_succ`,
    `TimeGrid.timePoint_nonneg`, `TimeGrid.timePoint_pos`, `TimeGrid.strictMonoOn_timePoint`,
    `TimeGrid.timePoint_sub_nonneg`.
  * `TimeGrid.gamma`, `TimeGrid.gamma_def`, `TimeGrid.gamma_apply`, `TimeGrid.gamma_zero`,
    `TimeGrid.gamma_pos`, `TimeGrid.gamma_le_one`, `TimeGrid.gamma_lt_one`, `TimeGrid.gamma_succ`.
  * `TimeGrid.beta`, `TimeGrid.beta_def`, `TimeGrid.beta_apply`, `TimeGrid.beta_zero`,
    `TimeGrid.beta_nonneg`, `TimeGrid.beta_pos`, `TimeGrid.beta_lt_one`, `TimeGrid.beta_sq_succ`,
    `TimeGrid.gamma_sq_add_beta_sq`.
  * `TimeGrid.stepGamma`, `TimeGrid.stepGamma_def`, `TimeGrid.stepGamma_apply`,
    `TimeGrid.stepGamma_pos`, `TimeGrid.stepGamma_lt_one`.
  * `TimeGrid.stepBeta`, `TimeGrid.stepBeta_def`, `TimeGrid.stepBeta_apply`,
    `TimeGrid.stepBeta_pos`, `TimeGrid.stepBeta_lt_one`, `TimeGrid.stepGamma_sq_add_stepBeta_sq`.
  * `Papers.«arxiv-2412.10948».exampleTimeGrid`, `exampleTimeGrid_timePoint_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10948v1`):
* Section 2.1 (`\label{sec:forward}`, `\eqref{eq:gamma_def}`, `\eqref{eq:beta_def}`):
  `gammaSchedule` and `betaSchedule` with their analytic and asymptotic properties.
* Section 2.2 (`\label{sec:discretize}`, `\eqref{eq:Forward_Solution_Recursive}`):
  `TimeGrid` and its discrete schedule evaluations `timePoint`, `gamma`, `beta`, `stepGamma`,
  and `stepBeta`.
* Appendix C (`\label{sec:reverse_proof}`):
  `betaSchedule_semigroup_sq` and `TimeGrid.beta_sq_succ`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2412_10948

/-! ### Continuous Noise Schedules -/

section ContinuousSchedules

/-- Continuous signal attenuation schedule $\gamma(t) = e^{-t}$ of the forward
Ornstein--Uhlenbeck process. -/
def gammaSchedule (t : ℝ) : ℝ :=
  Real.exp (-t)

/-- Definitional function equality for `gammaSchedule`. -/
theorem gammaSchedule_def : gammaSchedule = fun t ↦ Real.exp (-t) := rfl

/-- Pointwise evaluation of `gammaSchedule`. -/
@[simp, grind =]
theorem gammaSchedule_apply (t : ℝ) : gammaSchedule t = Real.exp (-t) := rfl

/-- At $t = 0$, the attenuation schedule satisfies $\gamma(0) = 1$. -/
theorem gammaSchedule_zero : gammaSchedule 0 = 1 := by
  simp

/-- Strict positivity of $\gamma(t) = e^{-t}$ for all $t \in \mathbb{R}$. -/
theorem gammaSchedule_pos (t : ℝ) : 0 < gammaSchedule t := by
  rw [gammaSchedule_apply]
  exact Real.exp_pos (-t)

/-- For $t \ge 0$, the attenuation schedule satisfies $\gamma(t) \le 1$. -/
theorem gammaSchedule_le_one {t : ℝ} (ht : 0 ≤ t) : gammaSchedule t ≤ 1 := by
  rw [gammaSchedule_apply, Real.exp_le_one_iff]
  linarith

/-- For $t > 0$, the attenuation schedule satisfies $\gamma(t) < 1$. -/
theorem gammaSchedule_lt_one {t : ℝ} (ht : 0 < t) : gammaSchedule t < 1 := by
  rw [gammaSchedule_apply, Real.exp_lt_one_iff]
  linarith

/-- Multiplicative semigroup law $\gamma(s + t) = \gamma(s)\gamma(t)$. -/
theorem gammaSchedule_add (s t : ℝ) :
    gammaSchedule (s + t) = gammaSchedule s * gammaSchedule t := by
  simp only [gammaSchedule_apply, neg_add, Real.exp_add]

/-- Continuity of `gammaSchedule` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gammaSchedule : Continuous gammaSchedule := by
  rw [gammaSchedule_def]
  fun_prop

/-- Strict antitonicity of `gammaSchedule` on $\mathbb{R}$. -/
theorem strictAnti_gammaSchedule : StrictAnti gammaSchedule := by
  intro a b hab
  simp only [gammaSchedule_apply, Real.exp_lt_exp]
  linarith

/-- Asymptotic decay $\lim_{t \to \infty} \gamma(t) = 0$. -/
theorem tendsto_gammaSchedule_atTop : Tendsto gammaSchedule atTop (𝓝 0) := by
  rw [gammaSchedule_def]
  exact Real.tendsto_exp_neg_atTop_nhds_zero

/-- Continuous noise standard-deviation schedule $\beta(t) = \sqrt{1 - e^{-2t}}$ of the forward
Ornstein--Uhlenbeck process. -/
def betaSchedule (t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-2 * t))

/-- Definitional function equality for `betaSchedule`. -/
theorem betaSchedule_def : betaSchedule = fun t ↦ Real.sqrt (1 - Real.exp (-2 * t)) := rfl

/-- Pointwise evaluation of `betaSchedule`. -/
@[simp, grind =]
theorem betaSchedule_apply (t : ℝ) : betaSchedule t = Real.sqrt (1 - Real.exp (-2 * t)) := rfl

/-- At $t = 0$, the noise schedule vanishes: $\beta(0) = 0$. -/
theorem betaSchedule_zero : betaSchedule 0 = 0 := by
  simp

/-- Nonnegativity of `betaSchedule` on $\mathbb{R}$. -/
theorem betaSchedule_nonneg (t : ℝ) : 0 ≤ betaSchedule t := by
  rw [betaSchedule_apply]
  exact Real.sqrt_nonneg _

/-- For $t \ge 0$, the squared noise schedule satisfies $\beta(t)^2 = 1 - e^{-2t}$. -/
theorem betaSchedule_sq {t : ℝ} (ht : 0 ≤ t) :
    betaSchedule t ^ 2 = 1 - Real.exp (-2 * t) := by
  rw [betaSchedule_apply, Real.sq_sqrt]
  have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- Variance-preservation identity $\gamma(t)^2 + \beta(t)^2 = 1$ for $t \ge 0$. -/
theorem gammaSchedule_sq_add_betaSchedule_sq {t : ℝ} (ht : 0 ≤ t) :
    gammaSchedule t ^ 2 + betaSchedule t ^ 2 = 1 := by
  rw [gammaSchedule_apply, betaSchedule_sq ht, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * -t) = Real.exp (-2 * t) := by
    congr 1
    norm_num
  rw [hexp]
  ring

/-- For $t > 0$, the noise schedule is strictly positive: $\beta(t) > 0$. -/
theorem betaSchedule_pos {t : ℝ} (ht : 0 < t) : 0 < betaSchedule t := by
  rw [betaSchedule_apply, Real.sqrt_pos]
  have hexp : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- For all $t \in \mathbb{R}$, the noise schedule satisfies $\beta(t) < 1$. -/
theorem betaSchedule_lt_one (t : ℝ) : betaSchedule t < 1 := by
  rw [betaSchedule_apply, Real.sqrt_lt' one_pos]
  have hexp : 0 < Real.exp (-2 * t) := Real.exp_pos (-2 * t)
  linarith

/-- Continuity of `betaSchedule` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_betaSchedule : Continuous betaSchedule := by
  rw [betaSchedule_def]
  fun_prop

/-- Strict monotonicity of `betaSchedule` on $[0, \infty)$. -/
theorem strictMonoOn_betaSchedule : StrictMonoOn betaSchedule (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only [betaSchedule_apply]
  have hnonneg : 0 ≤ 1 - Real.exp (-2 * a) := by
    have hexp : Real.exp (-2 * a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  apply Real.sqrt_lt_sqrt hnonneg
  have hexp : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Asymptotic convergence $\lim_{t \to \infty} \beta(t) = 1$. -/
theorem tendsto_betaSchedule_atTop : Tendsto betaSchedule atTop (𝓝 1) := by
  rw [betaSchedule_def]
  have hmul : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  simpa using hsub.sqrt

/-- Semigroup variance identity
$\beta(s)^2 \gamma(\delta)^2 + \beta(\delta)^2 = \beta(s + \delta)^2$ for $s, \delta \ge 0$. -/
theorem betaSchedule_semigroup_sq {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    betaSchedule s ^ 2 * gammaSchedule δ ^ 2 + betaSchedule δ ^ 2 =
      betaSchedule (s + δ) ^ 2 := by
  rw [betaSchedule_sq hs, gammaSchedule_apply, betaSchedule_sq hδ,
    betaSchedule_sq (add_nonneg hs hδ), ← Real.exp_nat_mul]
  have h1 : Real.exp ((2 : ℕ) * -δ) = Real.exp (-2 * δ) := by
    congr 1
    norm_num
  have h2 : Real.exp (-2 * s) * Real.exp (-2 * δ) = Real.exp (-2 * (s + δ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1]
  calc
    (1 - Real.exp (-2 * s)) * Real.exp (-2 * δ) + (1 - Real.exp (-2 * δ))
      = 1 - Real.exp (-2 * s) * Real.exp (-2 * δ) := by ring
    _ = 1 - Real.exp (-2 * (s + δ)) := by rw [h2]

end ContinuousSchedules

/-! ### Discrete Time Grid -/

section DiscreteTimeGrid

/-- Discrete time grid $0 = t_0 < t_1 < \dots < t_N$ specified by a step count `numSteps` ($N$)
and strictly positive step sizes $\Delta t_1, \ldots, \Delta t_N > 0$. -/
@[ext]
structure TimeGrid where
  /-- Number of discrete time steps $N$. -/
  numSteps : ℕ
  /-- Positive step sizes $\Delta t_{i+1}$ for $i \in \{0, \ldots, N - 1\}$. -/
  stepSize : Fin numSteps → ℝ
  /-- Positivity of every step size $\Delta t_{i+1} > 0$. -/
  stepSize_pos : ∀ i, 0 < stepSize i

/-- Cumulative discrete time point $t_n = \sum_{k=1}^{\min(n, N)} \Delta t_k$, with $t_0 = 0$
and $t_n = t_N$ for $n \ge N$. -/
def TimeGrid.timePoint (G : TimeGrid) (n : ℕ) : ℝ :=
  ∑ i : Fin G.numSteps, if (i : ℕ) < n then G.stepSize i else 0

/-- Definitional function equality for `TimeGrid.timePoint`. -/
theorem TimeGrid.timePoint_def (G : TimeGrid) :
    G.timePoint = fun n ↦ ∑ i : Fin G.numSteps, if (i : ℕ) < n then G.stepSize i else 0 := rfl

/-- Pointwise evaluation of `TimeGrid.timePoint`. -/
@[simp, grind =]
theorem TimeGrid.timePoint_apply (G : TimeGrid) (n : ℕ) :
    G.timePoint n = ∑ i : Fin G.numSteps, if (i : ℕ) < n then G.stepSize i else 0 := rfl

/-- Initial discrete time $t_0 = 0$. -/
theorem TimeGrid.timePoint_zero (G : TimeGrid) : G.timePoint 0 = 0 := by
  simp

/-- One-step recurrence $t_{n+1} = t_n + \Delta t_{n+1}$ for $n < N$. -/
theorem TimeGrid.timePoint_succ (G : TimeGrid) {n : ℕ} (hn : n < G.numSteps) :
    G.timePoint (n + 1) = G.timePoint n + G.stepSize ⟨n, hn⟩ := by
  simp only [TimeGrid.timePoint_apply]
  have hsingle : G.stepSize ⟨n, hn⟩ =
      ∑ i : Fin G.numSteps, if i = ⟨n, hn⟩ then G.stepSize i else 0 := by
    simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : (i : ℕ) < n
  · have hne : i ≠ ⟨n, hn⟩ := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
    have hlt1 : (i : ℕ) < n + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hne, hlt1]
  · by_cases heq : (i : ℕ) = n
    · have hi : i = ⟨n, hn⟩ := Fin.ext heq
      simp [hi]
    · have hne : i ≠ ⟨n, hn⟩ := fun h ↦ heq (congrArg Fin.val h)
      have hlt1 : ¬((i : ℕ) < n + 1) := by omega
      simp [hlt, hne, hlt1]

/-- Nonnegativity of discrete time points $t_n \ge 0$ for all $n \in \mathbb{N}$. -/
theorem TimeGrid.timePoint_nonneg (G : TimeGrid) (n : ℕ) : 0 ≤ G.timePoint n := by
  rw [TimeGrid.timePoint_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact (G.stepSize_pos i).le
  · exact le_rfl

/-- Strict positivity of discrete time points $t_n > 0$ for $1 \le n \le N$. -/
theorem TimeGrid.timePoint_pos (G : TimeGrid) {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ G.numSteps) :
    0 < G.timePoint n := by
  rw [TimeGrid.timePoint_apply]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, lt_of_lt_of_le hn₀ hn⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (G.stepSize_pos i).le
    · exact le_rfl
  · simp [hn₀, G.stepSize_pos]

/-- Strict monotonicity of discrete time points $n \mapsto t_n$ on $\{0, \ldots, N\}$. -/
theorem TimeGrid.strictMonoOn_timePoint (G : TimeGrid) :
    StrictMonoOn G.timePoint (Set.Iic G.numSteps) := by
  intro m hm n hn hmn
  simp only [Set.mem_Iic] at hm hn
  simp only [TimeGrid.timePoint_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨m, lt_of_lt_of_le hmn hn⟩, Finset.mem_univ _, ?_⟩
  · by_cases him : (i : ℕ) < m
    · have hin : (i : ℕ) < n := lt_trans him hmn
      simp [him, hin]
    · by_cases hin : (i : ℕ) < n
      · simp [him, hin, (G.stepSize_pos i).le]
      · simp [him, hin]
  · simp [hmn, G.stepSize_pos]

/-- Monotonicity of discrete time points: $0 \le t_n - t_m$ whenever $m \le n$. -/
theorem TimeGrid.timePoint_sub_nonneg (G : TimeGrid) {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ G.timePoint n - G.timePoint m := by
  rw [sub_nonneg]
  simp only [TimeGrid.timePoint_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases him : (i : ℕ) < m
  · have hin : (i : ℕ) < n := lt_of_lt_of_le him hmn
    simp [him, hin]
  · by_cases hin : (i : ℕ) < n
    · simp [him, hin, (G.stepSize_pos i).le]
    · simp [him, hin]

/-- Discrete attenuation coefficient $\gamma_n = \gamma(t_n)$ at step $n$. -/
def TimeGrid.gamma (G : TimeGrid) (n : ℕ) : ℝ :=
  gammaSchedule (G.timePoint n)

/-- Definitional function equality for `TimeGrid.gamma`. -/
theorem TimeGrid.gamma_def (G : TimeGrid) :
    G.gamma = fun n ↦ gammaSchedule (G.timePoint n) := rfl

/-- Pointwise evaluation of `TimeGrid.gamma`. -/
@[simp, grind =]
theorem TimeGrid.gamma_apply (G : TimeGrid) (n : ℕ) :
    G.gamma n = gammaSchedule (G.timePoint n) := rfl

/-- Initial discrete attenuation $\gamma_0 = 1$. -/
theorem TimeGrid.gamma_zero (G : TimeGrid) : G.gamma 0 = 1 := by
  simp

/-- Positivity $\gamma_n > 0$ at every discrete step $n$. -/
theorem TimeGrid.gamma_pos (G : TimeGrid) (n : ℕ) : 0 < G.gamma n :=
  gammaSchedule_pos (G.timePoint n)

/-- Upper bound $\gamma_n \le 1$ at every discrete step $n$. -/
theorem TimeGrid.gamma_le_one (G : TimeGrid) (n : ℕ) : G.gamma n ≤ 1 :=
  gammaSchedule_le_one (G.timePoint_nonneg n)

/-- Strict upper bound $\gamma_n < 1$ for $1 \le n \le N$. -/
theorem TimeGrid.gamma_lt_one (G : TimeGrid) {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ G.numSteps) :
    G.gamma n < 1 :=
  gammaSchedule_lt_one (G.timePoint_pos hn₀ hn)

/-- Discrete noise standard deviation $\beta_n = \beta(t_n)$ at step $n$. -/
def TimeGrid.beta (G : TimeGrid) (n : ℕ) : ℝ :=
  betaSchedule (G.timePoint n)

/-- Definitional function equality for `TimeGrid.beta`. -/
theorem TimeGrid.beta_def (G : TimeGrid) :
    G.beta = fun n ↦ betaSchedule (G.timePoint n) := rfl

/-- Pointwise evaluation of `TimeGrid.beta`. -/
@[simp, grind =]
theorem TimeGrid.beta_apply (G : TimeGrid) (n : ℕ) :
    G.beta n = betaSchedule (G.timePoint n) := rfl

/-- Initial discrete noise standard deviation $\beta_0 = 0$. -/
theorem TimeGrid.beta_zero (G : TimeGrid) : G.beta 0 = 0 := by
  simp

/-- Nonnegativity $\beta_n \ge 0$ at every discrete step $n$. -/
theorem TimeGrid.beta_nonneg (G : TimeGrid) (n : ℕ) : 0 ≤ G.beta n :=
  betaSchedule_nonneg (G.timePoint n)

/-- Strict positivity $\beta_n > 0$ for $1 \le n \le N$. -/
theorem TimeGrid.beta_pos (G : TimeGrid) {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ G.numSteps) :
    0 < G.beta n :=
  betaSchedule_pos (G.timePoint_pos hn₀ hn)

/-- Strict upper bound $\beta_n < 1$ at every discrete step $n$. -/
theorem TimeGrid.beta_lt_one (G : TimeGrid) (n : ℕ) : G.beta n < 1 :=
  betaSchedule_lt_one (G.timePoint n)

/-- Single-step attenuation factor $\gamma(\Delta t_{n+1})$ for $n < N$. -/
def TimeGrid.stepGamma (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) : ℝ :=
  gammaSchedule (G.stepSize ⟨n, hn⟩)

/-- Definitional function equality for `TimeGrid.stepGamma`. -/
theorem TimeGrid.stepGamma_def (G : TimeGrid) :
    G.stepGamma = fun n hn ↦ gammaSchedule (G.stepSize ⟨n, hn⟩) := rfl

/-- Pointwise evaluation of `TimeGrid.stepGamma`. -/
@[simp, grind =]
theorem TimeGrid.stepGamma_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    G.stepGamma n hn = gammaSchedule (G.stepSize ⟨n, hn⟩) := rfl

/-- Positivity $\gamma(\Delta t_{n+1}) > 0$ for $n < N$. -/
theorem TimeGrid.stepGamma_pos (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    0 < G.stepGamma n hn :=
  gammaSchedule_pos (G.stepSize ⟨n, hn⟩)

/-- Strict upper bound $\gamma(\Delta t_{n+1}) < 1$ for $n < N$. -/
theorem TimeGrid.stepGamma_lt_one (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    G.stepGamma n hn < 1 :=
  gammaSchedule_lt_one (G.stepSize_pos ⟨n, hn⟩)

/-- Single-step noise standard deviation $\beta(\Delta t_{n+1})$ for $n < N$. -/
def TimeGrid.stepBeta (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) : ℝ :=
  betaSchedule (G.stepSize ⟨n, hn⟩)

/-- Definitional function equality for `TimeGrid.stepBeta`. -/
theorem TimeGrid.stepBeta_def (G : TimeGrid) :
    G.stepBeta = fun n hn ↦ betaSchedule (G.stepSize ⟨n, hn⟩) := rfl

/-- Pointwise evaluation of `TimeGrid.stepBeta`. -/
@[simp, grind =]
theorem TimeGrid.stepBeta_apply (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    G.stepBeta n hn = betaSchedule (G.stepSize ⟨n, hn⟩) := rfl

/-- Positivity $\beta(\Delta t_{n+1}) > 0$ for $n < N$. -/
theorem TimeGrid.stepBeta_pos (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    0 < G.stepBeta n hn :=
  betaSchedule_pos (G.stepSize_pos ⟨n, hn⟩)

/-- Strict upper bound $\beta(\Delta t_{n+1}) < 1$ for $n < N$. -/
theorem TimeGrid.stepBeta_lt_one (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    G.stepBeta n hn < 1 :=
  betaSchedule_lt_one (G.stepSize ⟨n, hn⟩)

/-- Recursive attenuation factorization $\gamma_{n+1} = \gamma_n \gamma(\Delta t_{n+1})$ for
$n < N$. -/
theorem TimeGrid.gamma_succ (G : TimeGrid) {n : ℕ} (hn : n < G.numSteps) :
    G.gamma (n + 1) = G.gamma n * G.stepGamma n hn := by
  rw [TimeGrid.gamma_apply, TimeGrid.timePoint_succ G hn, gammaSchedule_add]
  rfl

/-- Recursive variance identity $\beta_n^2 \gamma(\Delta t_{n+1})^2 + \beta(\Delta t_{n+1})^2 =
\beta_{n+1}^2$ for $n < N$. -/
theorem TimeGrid.beta_sq_succ (G : TimeGrid) {n : ℕ} (hn : n < G.numSteps) :
    G.beta n ^ 2 * G.stepGamma n hn ^ 2 + G.stepBeta n hn ^ 2 = G.beta (n + 1) ^ 2 := by
  rw [TimeGrid.beta_apply, TimeGrid.stepGamma_apply, TimeGrid.stepBeta_apply,
    TimeGrid.beta_apply, TimeGrid.timePoint_succ G hn]
  exact betaSchedule_semigroup_sq (G.timePoint_nonneg n) (G.stepSize_pos ⟨n, hn⟩).le

/-- Discrete variance-preservation identity $\gamma_n^2 + \beta_n^2 = 1$ at every step $n$. -/
theorem TimeGrid.gamma_sq_add_beta_sq (G : TimeGrid) (n : ℕ) :
    G.gamma n ^ 2 + G.beta n ^ 2 = 1 :=
  gammaSchedule_sq_add_betaSchedule_sq (G.timePoint_nonneg n)

/-- Single-step variance-preservation identity $\gamma(\Delta t_{n+1})^2 + \beta(\Delta t_{n+1})^2 =
1$ for $n < N$. -/
theorem TimeGrid.stepGamma_sq_add_stepBeta_sq (G : TimeGrid) (n : ℕ) (hn : n < G.numSteps) :
    G.stepGamma n hn ^ 2 + G.stepBeta n hn ^ 2 = 1 :=
  gammaSchedule_sq_add_betaSchedule_sq (G.stepSize_pos ⟨n, hn⟩).le

/-- Concrete non-degenerate 4-step `TimeGrid` witness with distinct positive step sizes
$0.1, 0.2, 0.3, 0.4$. -/
def exampleTimeGrid : TimeGrid where
  numSteps := 4
  stepSize := ![1 / 10, 2 / 10, 3 / 10, 4 / 10]
  stepSize_pos i := by
    fin_cases i <;> norm_num

/-- Total horizon $t_4 = 1$ of `exampleTimeGrid`. -/
theorem exampleTimeGrid_timePoint_four : exampleTimeGrid.timePoint 4 = 1 := by
  simp only [TimeGrid.timePoint_apply, exampleTimeGrid]
  norm_num [Fin.sum_univ_four]

end DiscreteTimeGrid

end Papers.arxiv_2412_10948
