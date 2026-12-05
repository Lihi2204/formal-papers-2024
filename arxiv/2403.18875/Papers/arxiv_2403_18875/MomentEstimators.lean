module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2403_18875.MomentODE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic Limit Moments, Explicit Trajectories, and Method-of-Moments Parameter Estimators

This module formalizes Section 3.2 (Theorem 1, `\label{th3}`, Eq. (3.2)), Appendix A.2
(`\label{eqC.2}`), Section 4.1 trajectory error bounds, and Section 4.4 of Bouzalmat,
de Saporta, and Manou-Abi (`arXiv:2403.18875v1`) under standard Lean axioms, building on
`SatisfiesEIMomentODE` from `Papers.«arxiv-2403.18875».MomentODE`. Global exponential Lyapunov
convergence, CTMC semigroup convergence (`Theorem 1`), Section 4.1 CTMC truncation bounds, and
numerical benchmarks are formalized in the companion module
`Papers.«arxiv-2403.18875».MomentLyapunov`.

## Main declarations

* Spectral properties & stationary limits: `eiSpectralDiscr`, `eiEigenvalueMinus`,
  `eiEigenvaluePlus`, `eiLimitExposed`, `eiLimitInfected`, `eiLimitIsolatedRate`,
  `eiLimitCrossMoment`, `eiLimitExposedSq`, `eiLimitInfectedSq`, `stationary_algebra`,
  `satisfiesEIMomentODE_stationary`.
* Explicit exponential trajectories (`\label{eqC.2}`): `eiTrajectoryExposed`,
  `eiTrajectoryInfected`, `eiTrajectoryIsolated`, `eiTrajectoryCrossMoment`, their ODE
  verification, convergence, and trajectory horizon truncation bounds.
* Method-of-moments estimators (`\label{th3}`, `\label{eq3.2}`): `estimateLambda`, `estimateMu`,
  `estimateAlpha`, `estimateNu`, `theorem1_moment_parameter_recovery`, `eiLimit_of_estimate`,
  and plug-in consistency `tendsto_moment_estimators`.
* Fast-incubation limit $\alpha \to +\infty$ (Section 4.4):
  `tendsto_eiLimitExposed_atTop_alpha`, `tendsto_eiLimitCrossMoment_mul_alpha_atTop`,
  `tendsto_eiLimitInfectedSq_atTop_alpha`, `eiLimitInfected_indep_alpha`,
  `eiLimitIsolatedRate_indep_alpha`.

## Source correspondence

* `\label{sec:moment}`, `\label{th3}`, `\label{eq3.2}` (Section 3.2, Theorem 1):
  `estimateLambda`, `estimateMu`, `estimateAlpha`, `estimateNu`,
  `theorem1_moment_parameter_recovery`, `eiLimit_of_estimate`, `tendsto_moment_estimators`.
* `\label{eqC.2}` (Appendix A.2): `eiSpectralDiscr`, `eiEigenvalueMinus`, `eiEigenvaluePlus`,
  `eiLimit*`, `eiTrajectory*`, `tendsto_eiTrajectory*_atTop`.
* `\label{sec:complete}`, `\label{sec:choice}` (Sections 4.1, 4.4): `abs_eiTrajectory*_le`,
  `tendsto_eiLimit*_atTop_alpha`, `eiLimit*_indep_alpha`.
-/

public section

namespace Papers.arxiv_2403_18875

/-! ### Appendix A.2: Characteristic Eigenvalues and Spectral Properties -/

/-- Characteristic discriminant $\Delta = (\mu - \alpha)^2 + 4 \alpha \lambda$ of the linear
first-moment differential equation system for $(\mathbb{E}[E_t], \mathbb{E}[I_t])$. -/
def eiSpectralDiscr (lam mu alpha : ℝ) : ℝ := (mu - alpha) ^ 2 + 4 * alpha * lam
theorem eiSpectralDiscr_def (lam mu alpha : ℝ) :
    eiSpectralDiscr lam mu alpha = (mu - alpha) ^ 2 + 4 * alpha * lam := by rfl

/-- The spectral discriminant `eiSpectralDiscr lam mu alpha` is non-negative whenever
$\lambda \ge 0$ and $\alpha \ge 0$. -/
theorem eiSpectralDiscr_nonneg {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 0 ≤ alpha) (mu : ℝ) :
    0 ≤ eiSpectralDiscr lam mu alpha := by rw [eiSpectralDiscr_def]; positivity

/-- Algebraically equivalent form $(\mu + \alpha)^2 - 4 \alpha (\mu - \lambda)$ of the spectral
discriminant `eiSpectralDiscr lam mu alpha`. -/
theorem eiSpectralDiscr_eq_add_sq_sub (lam mu alpha : ℝ) :
    eiSpectralDiscr lam mu alpha = (mu + alpha) ^ 2 - 4 * alpha * (mu - lam) := by
  rw [eiSpectralDiscr_def]; ring

/-- Under the stability condition $\lambda < \mu$ with $\alpha > 0$, the spectral discriminant
is strictly bounded above by $(\mu + \alpha)^2$. -/
theorem eiSpectralDiscr_lt_add_sq {lam mu alpha : ℝ}
    (hlam_lt : lam < mu) (halpha : 0 < alpha) :
    eiSpectralDiscr lam mu alpha < (mu + alpha) ^ 2 := by
  rw [eiSpectralDiscr_eq_add_sq_sub]
  have hpos : 0 < 4 * alpha * (mu - lam) := by
    have : 0 < mu - lam := sub_pos.mpr hlam_lt; positivity
  linarith

/-- Smaller characteristic eigenvalue
$r_- = -\frac{\mu + \alpha + \sqrt{(\mu - \alpha)^2 + 4 \alpha \lambda}}{2}$ of the exposed-infected
moment system. -/
noncomputable def eiEigenvalueMinus (lam mu alpha : ℝ) : ℝ :=
  -(mu + alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) / 2
theorem eiEigenvalueMinus_def (lam mu alpha : ℝ) :
    eiEigenvalueMinus lam mu alpha =
      -(mu + alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) / 2 := by rfl

/-- Larger characteristic eigenvalue
$r_+ = \frac{-\mu - \alpha + \sqrt{(\mu - \alpha)^2 + 4 \alpha \lambda}}{2}$ of the exposed-infected
moment system. -/
noncomputable def eiEigenvaluePlus (lam mu alpha : ℝ) : ℝ :=
  (-mu - alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) / 2
theorem eiEigenvaluePlus_def (lam mu alpha : ℝ) :
    eiEigenvaluePlus lam mu alpha =
      (-mu - alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) / 2 := by rfl

/-- Doubling `eiEigenvalueMinus` yields the second-moment decay rate
$-(\mu + \alpha + \sqrt{(\mu - \alpha)^2 + 4 \alpha \lambda})$. -/
@[simp, grind =]
theorem two_mul_eiEigenvalueMinus (lam mu alpha : ℝ) :
    2 * eiEigenvalueMinus lam mu alpha =
      -(mu + alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) := by
  rw [eiEigenvalueMinus_def]; ring

/-- Doubling `eiEigenvaluePlus` yields the second-moment decay rate
$-\mu - \alpha + \sqrt{(\mu - \alpha)^2 + 4 \alpha \lambda}$. -/
@[simp, grind =]
theorem two_mul_eiEigenvaluePlus (lam mu alpha : ℝ) :
    2 * eiEigenvaluePlus lam mu alpha =
      -mu - alpha + Real.sqrt (eiSpectralDiscr lam mu alpha) := by
  rw [eiEigenvaluePlus_def]; ring

/-- Trace identity $r_+ + r_- = -(\mu + \alpha)$ for the two characteristic eigenvalues. -/
@[simp, grind =]
theorem eiEigenvaluePlus_add_eiEigenvalueMinus (lam mu alpha : ℝ) :
    eiEigenvaluePlus lam mu alpha + eiEigenvalueMinus lam mu alpha = -(mu + alpha) := by
  rw [eiEigenvaluePlus_def, eiEigenvalueMinus_def]; ring

/-- Determinant identity $r_+ r_- = \alpha (\mu - \lambda)$ for the two characteristic eigenvalues
whenever the spectral discriminant is non-negative. -/
theorem eiEigenvaluePlus_mul_eiEigenvalueMinus {lam mu alpha : ℝ}
    (hd : 0 ≤ eiSpectralDiscr lam mu alpha) :
    eiEigenvaluePlus lam mu alpha * eiEigenvalueMinus lam mu alpha = alpha * (mu - lam) := by
  rw [eiEigenvaluePlus_def, eiEigenvalueMinus_def]
  have hsq := Real.mul_self_sqrt hd
  calc (-mu - alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) / 2 *
        (-(mu + alpha + Real.sqrt (eiSpectralDiscr lam mu alpha)) / 2)
      = ((mu + alpha) ^ 2 - Real.sqrt (eiSpectralDiscr lam mu alpha) *
          Real.sqrt (eiSpectralDiscr lam mu alpha)) / 4 := by ring
    _ = ((mu + alpha) ^ 2 - eiSpectralDiscr lam mu alpha) / 4 := by rw [hsq]
    _ = alpha * (mu - lam) := by rw [eiSpectralDiscr_def]; ring

/-- Characteristic equation $(r_- + \alpha)(r_- + \mu) = \alpha \lambda$ for `eiEigenvalueMinus`. -/
theorem eiEigenvalueMinus_add_alpha_mul_add_mu {lam mu alpha : ℝ}
    (hd : 0 ≤ eiSpectralDiscr lam mu alpha) :
    (eiEigenvalueMinus lam mu alpha + alpha) * (eiEigenvalueMinus lam mu alpha + mu) =
      alpha * lam := by
  linear_combination -eiEigenvaluePlus_mul_eiEigenvalueMinus hd +
    eiEigenvalueMinus lam mu alpha * eiEigenvaluePlus_add_eiEigenvalueMinus lam mu alpha

/-- Characteristic equation $(r_+ + \alpha)(r_+ + \mu) = \alpha \lambda$ for `eiEigenvaluePlus`. -/
theorem eiEigenvaluePlus_add_alpha_mul_add_mu {lam mu alpha : ℝ}
    (hd : 0 ≤ eiSpectralDiscr lam mu alpha) :
    (eiEigenvaluePlus lam mu alpha + alpha) * (eiEigenvaluePlus lam mu alpha + mu) =
      alpha * lam := by
  linear_combination -eiEigenvaluePlus_mul_eiEigenvalueMinus hd +
    eiEigenvaluePlus lam mu alpha * eiEigenvaluePlus_add_eiEigenvalueMinus lam mu alpha

/-- The smaller eigenvalue `eiEigenvalueMinus` never exceeds the larger eigenvalue
`eiEigenvaluePlus`. -/
theorem eiEigenvalueMinus_le_eiEigenvaluePlus (lam mu alpha : ℝ) :
    eiEigenvalueMinus lam mu alpha ≤ eiEigenvaluePlus lam mu alpha := by
  rw [eiEigenvalueMinus_def, eiEigenvaluePlus_def]
  linarith [Real.sqrt_nonneg (eiSpectralDiscr lam mu alpha)]

/-- Under the stability condition $\lambda < \mu$ with $\mu > 0$ and $\alpha > 0$, the larger
characteristic eigenvalue `eiEigenvaluePlus lam mu alpha` is strictly negative. -/
theorem eiEigenvaluePlus_neg {lam mu alpha : ℝ}
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) :
    eiEigenvaluePlus lam mu alpha < 0 := by
  rw [eiEigenvaluePlus_def]
  have hsqrt : Real.sqrt (eiSpectralDiscr lam mu alpha) < mu + alpha :=
    (Real.sqrt_lt' (by linarith)).mpr (eiSpectralDiscr_lt_add_sq hlam_lt halpha)
  linarith

/-- For positive rates $\mu > 0$ and $\alpha > 0$, the smaller characteristic eigenvalue
`eiEigenvalueMinus lam mu alpha` is strictly negative. -/
theorem eiEigenvalueMinus_neg (lam : ℝ) {mu alpha : ℝ}
    (hmu : 0 < mu) (halpha : 0 < alpha) :
    eiEigenvalueMinus lam mu alpha < 0 := by
  rw [eiEigenvalueMinus_def]; linarith [Real.sqrt_nonneg (eiSpectralDiscr lam mu alpha)]

/-! ### Appendix A.2: Asymptotic Limit Moments and Stationary Moment Solution -/

/-- Asymptotic limit moment $E^* = \frac{\mu \nu}{\alpha (\mu - \lambda)}$ of the exposed count
$\mathbb{E}[E_t]$ as $t \to +\infty$ under $\lambda < \mu$. -/
noncomputable def eiLimitExposed (lam mu alpha nu : ℝ) : ℝ := mu * nu / (alpha * (mu - lam))
theorem eiLimitExposed_def (lam mu alpha nu : ℝ) :
    eiLimitExposed lam mu alpha nu = mu * nu / (alpha * (mu - lam)) := by rfl

/-- Asymptotic limit moment $I^* = \frac{\nu}{\mu - \lambda}$ of the infected count
$\mathbb{E}[I_t]$ as $t \to +\infty$ under $\lambda < \mu$. -/
noncomputable def eiLimitInfected (lam mu _alpha nu : ℝ) : ℝ := nu / (mu - lam)
theorem eiLimitInfected_def (lam mu alpha nu : ℝ) :
    eiLimitInfected lam mu alpha nu = nu / (mu - lam) := by rfl

/-- Asymptotic linear growth rate $N^\star = \frac{\mu \nu}{\mu - \lambda}$ of the expected
cumulative isolated cases $\frac{1}{t}\mathbb{E}[Y_{(0,t]}]$ as $t \to +\infty$ under
$\lambda < \mu$. -/
noncomputable def eiLimitIsolatedRate (lam mu _alpha nu : ℝ) : ℝ := mu * nu / (mu - lam)
theorem eiLimitIsolatedRate_def (lam mu alpha nu : ℝ) :
    eiLimitIsolatedRate lam mu alpha nu = mu * nu / (mu - lam) := by rfl

/-- Asymptotic limit cross-moment
$R^* = \frac{\mu \nu ((\mu + \alpha)\nu + \alpha \lambda)}{\alpha (\mu - \lambda)^2 (\mu + \alpha)}$
of $\mathbb{E}[E_t I_t]$ as $t \to +\infty$ under $\lambda < \mu$. -/
noncomputable def eiLimitCrossMoment (lam mu alpha nu : ℝ) : ℝ :=
  mu * nu * ((mu + alpha) * nu + alpha * lam) / (alpha * (mu - lam) ^ 2 * (mu + alpha))
theorem eiLimitCrossMoment_def (lam mu alpha nu : ℝ) :
    eiLimitCrossMoment lam mu alpha nu =
      mu * nu * ((mu + alpha) * nu + alpha * lam) /
        (alpha * (mu - lam) ^ 2 * (mu + alpha)) := by rfl

/-- Stationary limit second moment $(E^2)^* = (\frac{\nu}{\alpha} + 1) E^* + \frac{\lambda}{\alpha}
R^*$ of $\mathbb{E}[E_t^2]$ as $t \to +\infty$ under $\lambda < \mu$. -/
noncomputable def eiLimitExposedSq (lam mu alpha nu : ℝ) : ℝ :=
  (nu / alpha + 1) * eiLimitExposed lam mu alpha nu +
    (lam / alpha) * eiLimitCrossMoment lam mu alpha nu
theorem eiLimitExposedSq_def (lam mu alpha nu : ℝ) :
    eiLimitExposedSq lam mu alpha nu =
      (nu / alpha + 1) * eiLimitExposed lam mu alpha nu +
        (lam / alpha) * eiLimitCrossMoment lam mu alpha nu := by rfl

/-- Stationary limit second moment $(I^2)^* = I^* + \frac{\alpha}{\mu} R^*$ of $\mathbb{E}[I_t^2]$
as $t \to +\infty$ under $\lambda < \mu$. -/
noncomputable def eiLimitInfectedSq (lam mu alpha nu : ℝ) : ℝ :=
  eiLimitInfected lam mu alpha nu + (alpha / mu) * eiLimitCrossMoment lam mu alpha nu
theorem eiLimitInfectedSq_def (lam mu alpha nu : ℝ) :
    eiLimitInfectedSq lam mu alpha nu =
      eiLimitInfected lam mu alpha nu + (alpha / mu) * eiLimitCrossMoment lam mu alpha nu := by rfl

/-- Under $\lambda < \mu$ and positive rates $\mu, \alpha, \nu > 0$, the asymptotic limit moments
$E^*, I^*, N^\star$ are strictly positive. -/
theorem eiLimitMoments_pos {lam mu alpha nu : ℝ}
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) (hnu : 0 < nu) :
    0 < eiLimitExposed lam mu alpha nu ∧
      0 < eiLimitInfected lam mu alpha nu ∧
      0 < eiLimitIsolatedRate lam mu alpha nu := by
  have hsub : 0 < mu - lam := sub_pos.mpr hlam_lt
  rw [eiLimitExposed_def, eiLimitInfected_def, eiLimitIsolatedRate_def]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Stationary algebraic identities satisfied by the six asymptotic limit moments
$(E^*, I^*, N^\star, (E^2)^*, R^*, (I^2)^*)$ when $\lambda \ne \mu$ and
$\alpha, \mu, \mu + \alpha \ne 0$. -/
theorem stationary_algebra {lam mu alpha : ℝ} (nu : ℝ)
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hmu_alpha : mu + alpha ≠ 0) :
    (-alpha * eiLimitExposed lam mu alpha nu + lam * eiLimitInfected lam mu alpha nu + nu = 0) ∧
      (alpha * eiLimitExposed lam mu alpha nu - mu * eiLimitInfected lam mu alpha nu = 0) ∧
      (mu * eiLimitInfected lam mu alpha nu = eiLimitIsolatedRate lam mu alpha nu) ∧
      ((2 * nu + alpha) * eiLimitExposed lam mu alpha nu + lam * eiLimitInfected lam mu alpha nu -
          2 * alpha * eiLimitExposedSq lam mu alpha nu +
          2 * lam * eiLimitCrossMoment lam mu alpha nu + nu = 0) ∧
      (-alpha * eiLimitExposed lam mu alpha nu + nu * eiLimitInfected lam mu alpha nu +
          alpha * eiLimitExposedSq lam mu alpha nu -
          (mu + alpha) * eiLimitCrossMoment lam mu alpha nu +
          lam * eiLimitInfectedSq lam mu alpha nu = 0) ∧
      (alpha * eiLimitExposed lam mu alpha nu + mu * eiLimitInfected lam mu alpha nu +
          2 * alpha * eiLimitCrossMoment lam mu alpha nu -
          2 * mu * eiLimitInfectedSq lam mu alpha nu = 0) := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eiLimitExposed_def, eiLimitInfected_def]; field_simp; ring
  · rw [eiLimitExposed_def, eiLimitInfected_def]; field_simp; ring
  · rw [eiLimitInfected_def, eiLimitIsolatedRate_def]; ring
  · rw [eiLimitExposedSq_def, eiLimitExposed_def, eiLimitInfected_def, eiLimitCrossMoment_def]
    field_simp; ring
  · rw [eiLimitExposedSq_def, eiLimitInfectedSq_def, eiLimitExposed_def, eiLimitInfected_def,
      eiLimitCrossMoment_def]
    field_simp; ring
  · rw [eiLimitInfectedSq_def, eiLimitExposed_def, eiLimitInfected_def, eiLimitCrossMoment_def]
    field_simp; ring

/-- Whenever $\lambda \ne \mu$, $\alpha \ne 0$, $\mu \ne 0$, and $\mu + \alpha \ne 0$, the
stationary trajectories $(E^*, I^*, c_5 + N^\star t, (E^2)^*, R^*, (I^2)^*)$ form an exact solution
of the six-dimensional moment differential equation system `SatisfiesEIMomentODE`. -/
theorem satisfiesEIMomentODE_stationary {lam mu alpha nu : ℝ} (c5 : ℝ)
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hmu_alpha : mu + alpha ≠ 0) :
    SatisfiesEIMomentODE lam mu alpha nu
      (fun _ ↦ eiLimitExposed lam mu alpha nu)
      (fun _ ↦ eiLimitInfected lam mu alpha nu)
      (fun t ↦ c5 + eiLimitIsolatedRate lam mu alpha nu * t)
      (fun _ ↦ eiLimitExposedSq lam mu alpha nu)
      (fun _ ↦ eiLimitCrossMoment lam mu alpha nu)
      (fun _ ↦ eiLimitInfectedSq lam mu alpha nu) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stationary_algebra nu hlam_ne halpha hmu hmu_alpha
  rw [satisfiesEIMomentODE_iff]
  intro t
  refine ⟨by rw [h1]; exact hasDerivAt_const t _, by rw [h2]; exact hasDerivAt_const t _, ?_,
    by rw [h4]; exact hasDerivAt_const t _, by rw [h5]; exact hasDerivAt_const t _,
    by rw [h6]; exact hasDerivAt_const t _⟩
  rw [h3]
  have hd : HasDerivAt (fun u ↦ c5 + eiLimitIsolatedRate lam mu alpha nu * u)
      (0 + eiLimitIsolatedRate lam mu alpha nu * 1) t :=
    (hasDerivAt_const t c5).add ((hasDerivAt_id t).const_mul _)
  simpa only [zero_add, mul_one] using hd

/-! ### Appendix A.2 & Section 4.1: Explicit Exponential Moment Trajectories and Convergence -/

/-- Explicit time-dependent trajectory
$\mathbb{E}[E_t] = c_1 e^{r_- t} + c_2 e^{r_+ t} + E^*$ for the expected exposed count when
$\lambda \ne \mu$. -/
noncomputable def eiTrajectoryExposed (lam mu alpha nu c1 c2 t : ℝ) : ℝ :=
  c1 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
    c2 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
    eiLimitExposed lam mu alpha nu

theorem eiTrajectoryExposed_def (lam mu alpha nu c1 c2 t : ℝ) :
    eiTrajectoryExposed lam mu alpha nu c1 c2 t =
      c1 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c2 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
        eiLimitExposed lam mu alpha nu := by rfl

/-- Explicit time-dependent trajectory
$\mathbb{E}[I_t] = c_3 e^{r_- t} + c_4 e^{r_+ t} + I^*$ for the expected infected count when
$\lambda \ne \mu$. -/
noncomputable def eiTrajectoryInfected (lam mu alpha nu c3 c4 t : ℝ) : ℝ :=
  c3 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
    c4 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
    eiLimitInfected lam mu alpha nu

theorem eiTrajectoryInfected_def (lam mu alpha nu c3 c4 t : ℝ) :
    eiTrajectoryInfected lam mu alpha nu c3 c4 t =
      c3 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c4 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
        eiLimitInfected lam mu alpha nu := by rfl

/-- Explicit time-dependent trajectory
$\mathbb{E}[Y_{(0,t]}] = c_5 + c_6 e^{r_- t} + c_7 e^{r_+ t} + N^\star t$ for the expected
cumulative isolated count when $\lambda \ne \mu$. -/
noncomputable def eiTrajectoryIsolated (lam mu alpha nu c5 c6 c7 t : ℝ) : ℝ :=
  c5 + c6 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
    c7 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
    eiLimitIsolatedRate lam mu alpha nu * t

theorem eiTrajectoryIsolated_def (lam mu alpha nu c5 c6 c7 t : ℝ) :
    eiTrajectoryIsolated lam mu alpha nu c5 c6 c7 t =
      c5 + c6 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c7 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
        eiLimitIsolatedRate lam mu alpha nu * t := by rfl

/-- Explicit time-dependent five-exponential trajectory
$\mathbb{E}[E_t I_t] = c_8 e^{-(\mu + \alpha)t} + c_9 e^{r_- t} + c_{10} e^{r_+ t} +
c_{11} e^{2 r_- t} + c_{12} e^{2 r_+ t} + R^*$ for the expected cross-moment when
$\lambda \ne \mu$. -/
noncomputable def eiTrajectoryCrossMoment
    (lam mu alpha nu c8 c9 c10 c11 c12 t : ℝ) : ℝ :=
  c8 * Real.exp (-(mu + alpha) * t) +
    c9 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
    c10 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
    c11 * Real.exp (2 * eiEigenvalueMinus lam mu alpha * t) +
    c12 * Real.exp (2 * eiEigenvaluePlus lam mu alpha * t) +
    eiLimitCrossMoment lam mu alpha nu

theorem eiTrajectoryCrossMoment_def (lam mu alpha nu c8 c9 c10 c11 c12 t : ℝ) :
    eiTrajectoryCrossMoment lam mu alpha nu c8 c9 c10 c11 c12 t =
      c8 * Real.exp (-(mu + alpha) * t) +
        c9 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c10 * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
        c11 * Real.exp (2 * eiEigenvalueMinus lam mu alpha * t) +
        c12 * Real.exp (2 * eiEigenvaluePlus lam mu alpha * t) +
        eiLimitCrossMoment lam mu alpha nu := by rfl

private theorem hasDerivAt_const_mul_exp_mul (c r t : ℝ) :
    HasDerivAt (fun u ↦ c * Real.exp (r * u)) (c * r * Real.exp (r * t)) t := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * t) * (r * 1)) t :=
    HasDerivAt.exp ((hasDerivAt_id t).const_mul r)
  convert hexp.const_mul c using 1; ring

private theorem eigenvector_dual {lam mu alpha r c1 c3 : ℝ}
    (hchar : (r + alpha) * (r + mu) = alpha * lam)
    (hc : (r + alpha) * c1 = lam * c3) (hlam : lam ≠ 0) (halpha : alpha ≠ 0) :
    alpha * c1 = (r + mu) * c3 := by
  have hr_ne : r + alpha ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hchar; exact mul_ne_zero halpha hlam hchar.symm
  apply mul_left_cancel₀ hr_ne
  calc
    (r + alpha) * (alpha * c1) = alpha * ((r + alpha) * c1) := by ring
    _ = alpha * (lam * c3) := by rw [hc]
    _ = (alpha * lam) * c3 := by ring
    _ = (r + alpha) * ((r + mu) * c3) := by rw [← hchar]; ring

/-- When the mode amplitudes $(c_1, c_2, c_3, c_4)$ satisfy the eigenvector relations
$(r_- + \alpha) c_1 = \lambda c_3$ and $(r_+ + \alpha) c_2 = \lambda c_4$ (with $\lambda \ne \mu$
and $\alpha \ne 0$), `eiTrajectoryExposed` satisfies the first moment differential equation
$\frac{d}{dt}\mathbb{E}[E_t] = -\alpha \mathbb{E}[E_t] + \lambda \mathbb{E}[I_t] + \nu$. -/
theorem hasDerivAt_eiTrajectoryExposed {lam mu alpha nu c1 c2 c3 c4 : ℝ}
    (hc13 : (eiEigenvalueMinus lam mu alpha + alpha) * c1 = lam * c3)
    (hc24 : (eiEigenvaluePlus lam mu alpha + alpha) * c2 = lam * c4)
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (t : ℝ) :
    HasDerivAt (eiTrajectoryExposed lam mu alpha nu c1 c2)
      (-alpha * eiTrajectoryExposed lam mu alpha nu c1 c2 t +
        lam * eiTrajectoryInfected lam mu alpha nu c3 c4 t + nu) t := by
  have hd1 := hasDerivAt_const_mul_exp_mul c1 (eiEigenvalueMinus lam mu alpha) t
  have hd2 := hasDerivAt_const_mul_exp_mul c2 (eiEigenvaluePlus lam mu alpha) t
  have hd3 := hasDerivAt_const t (eiLimitExposed lam mu alpha nu)
  have hd : HasDerivAt (eiTrajectoryExposed lam mu alpha nu c1 c2)
      (c1 * eiEigenvalueMinus lam mu alpha * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c2 * eiEigenvaluePlus lam mu alpha * Real.exp (eiEigenvaluePlus lam mu alpha * t) + 0) t :=
    (hd1.add hd2).add hd3
  have hstat : -alpha * eiLimitExposed lam mu alpha nu +
      lam * eiLimitInfected lam mu alpha nu + nu = 0 := by
    have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
    rw [eiLimitExposed_def, eiLimitInfected_def]; field_simp; ring
  convert hd using 1
  rw [eiTrajectoryExposed_def, eiTrajectoryInfected_def]
  linear_combination
    hstat - Real.exp (eiEigenvalueMinus lam mu alpha * t) * hc13 -
      Real.exp (eiEigenvaluePlus lam mu alpha * t) * hc24

/-- When the mode amplitudes $(c_1, c_2, c_3, c_4)$ satisfy the eigenvector relations
$(r_- + \alpha) c_1 = \lambda c_3$ and $(r_+ + \alpha) c_2 = \lambda c_4$ (with non-negative
discriminant and $\lambda \ne 0, \alpha \ne 0, \lambda \ne \mu$), `eiTrajectoryInfected` satisfies
the second moment differential equation
$\frac{d}{dt}\mathbb{E}[I_t] = \alpha \mathbb{E}[E_t] - \mu \mathbb{E}[I_t]$. -/
theorem hasDerivAt_eiTrajectoryInfected {lam mu alpha nu c1 c2 c3 c4 : ℝ}
    (hc13 : (eiEigenvalueMinus lam mu alpha + alpha) * c1 = lam * c3)
    (hc24 : (eiEigenvaluePlus lam mu alpha + alpha) * c2 = lam * c4)
    (hd : 0 ≤ eiSpectralDiscr lam mu alpha)
    (hlam : lam ≠ 0) (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (t : ℝ) :
    HasDerivAt (eiTrajectoryInfected lam mu alpha nu c3 c4)
      (alpha * eiTrajectoryExposed lam mu alpha nu c1 c2 t -
        mu * eiTrajectoryInfected lam mu alpha nu c3 c4 t) t := by
  have hdual1 := eigenvector_dual (eiEigenvalueMinus_add_alpha_mul_add_mu hd) hc13 hlam halpha
  have hdual2 := eigenvector_dual (eiEigenvaluePlus_add_alpha_mul_add_mu hd) hc24 hlam halpha
  have hd1 := hasDerivAt_const_mul_exp_mul c3 (eiEigenvalueMinus lam mu alpha) t
  have hd2 := hasDerivAt_const_mul_exp_mul c4 (eiEigenvaluePlus lam mu alpha) t
  have hd3 := hasDerivAt_const t (eiLimitInfected lam mu alpha nu)
  have hderiv : HasDerivAt (eiTrajectoryInfected lam mu alpha nu c3 c4)
      (c3 * eiEigenvalueMinus lam mu alpha * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c4 * eiEigenvaluePlus lam mu alpha * Real.exp (eiEigenvaluePlus lam mu alpha * t) + 0) t :=
    (hd1.add hd2).add hd3
  have hstat : alpha * eiLimitExposed lam mu alpha nu -
      mu * eiLimitInfected lam mu alpha nu = 0 := by
    have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
    rw [eiLimitExposed_def, eiLimitInfected_def]; field_simp; ring
  convert hderiv using 1
  rw [eiTrajectoryExposed_def, eiTrajectoryInfected_def]
  linear_combination
    hstat + Real.exp (eiEigenvalueMinus lam mu alpha * t) * hdual1 +
      Real.exp (eiEigenvaluePlus lam mu alpha * t) * hdual2

/-- When the isolated-trajectory amplitudes satisfy $r_- c_6 = \mu c_3$ and $r_+ c_7 = \mu c_4$,
`eiTrajectoryIsolated` satisfies the third moment differential equation
$\frac{d}{dt}\mathbb{E}[Y_{(0,t]}] = \mu \mathbb{E}[I_t]$. -/
theorem hasDerivAt_eiTrajectoryIsolated {lam mu alpha nu c3 c4 c5 c6 c7 : ℝ}
    (hc63 : eiEigenvalueMinus lam mu alpha * c6 = mu * c3)
    (hc74 : eiEigenvaluePlus lam mu alpha * c7 = mu * c4) (t : ℝ) :
    HasDerivAt (eiTrajectoryIsolated lam mu alpha nu c5 c6 c7)
      (mu * eiTrajectoryInfected lam mu alpha nu c3 c4 t) t := by
  have hd0 := hasDerivAt_const t c5
  have hd1 := hasDerivAt_const_mul_exp_mul c6 (eiEigenvalueMinus lam mu alpha) t
  have hd2 := hasDerivAt_const_mul_exp_mul c7 (eiEigenvaluePlus lam mu alpha) t
  have hd3 : HasDerivAt (fun u ↦ eiLimitIsolatedRate lam mu alpha nu * u)
      (eiLimitIsolatedRate lam mu alpha nu * 1) t := (hasDerivAt_id t).const_mul _
  have hderiv : HasDerivAt (eiTrajectoryIsolated lam mu alpha nu c5 c6 c7)
      (0 + c6 * eiEigenvalueMinus lam mu alpha * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c7 * eiEigenvaluePlus lam mu alpha * Real.exp (eiEigenvaluePlus lam mu alpha * t) +
        eiLimitIsolatedRate lam mu alpha nu * 1) t := ((hd0.add hd1).add hd2).add hd3
  have hstat : eiLimitIsolatedRate lam mu alpha nu = mu * eiLimitInfected lam mu alpha nu := by
    rw [eiLimitIsolatedRate_def, eiLimitInfected_def]; ring
  convert hderiv using 1
  rw [eiTrajectoryInfected_def, hstat]
  linear_combination
    -Real.exp (eiEigenvalueMinus lam mu alpha * t) * hc63 -
      Real.exp (eiEigenvaluePlus lam mu alpha * t) * hc74

private theorem tendsto_const_mul_exp_neg_atTop (c : ℝ) {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (r * t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ r * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hr Filter.tendsto_id
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul c

/-- Under the stability condition $\lambda < \mu$ (with $\mu > 0$ and $\alpha > 0$), the expected
exposed count trajectory `eiTrajectoryExposed` converges to `eiLimitExposed` as $t \to +\infty$. -/
theorem tendsto_eiTrajectoryExposed_atTop {lam mu alpha : ℝ} (nu c1 c2 : ℝ)
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) :
    Filter.Tendsto (eiTrajectoryExposed lam mu alpha nu c1 c2)
      Filter.atTop (nhds (eiLimitExposed lam mu alpha nu)) := by
  have hsum : Filter.Tendsto (eiTrajectoryExposed lam mu alpha nu c1 c2)
      Filter.atTop (nhds (0 + 0 + eiLimitExposed lam mu alpha nu)) :=
    ((tendsto_const_mul_exp_neg_atTop c1 (eiEigenvalueMinus_neg lam hmu halpha)).add
      (tendsto_const_mul_exp_neg_atTop c2 (eiEigenvaluePlus_neg hlam_lt hmu halpha))).add
      tendsto_const_nhds
  simpa only [zero_add] using hsum

/-- Under the stability condition $\lambda < \mu$ (with $\mu > 0$ and $\alpha > 0$), the expected
infected count trajectory `eiTrajectoryInfected` converges to `eiLimitInfected` as
$t \to +\infty$. -/
theorem tendsto_eiTrajectoryInfected_atTop {lam mu alpha : ℝ} (nu c3 c4 : ℝ)
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) :
    Filter.Tendsto (eiTrajectoryInfected lam mu alpha nu c3 c4)
      Filter.atTop (nhds (eiLimitInfected lam mu alpha nu)) := by
  have hsum : Filter.Tendsto (eiTrajectoryInfected lam mu alpha nu c3 c4)
      Filter.atTop (nhds (0 + 0 + eiLimitInfected lam mu alpha nu)) :=
    ((tendsto_const_mul_exp_neg_atTop c3 (eiEigenvalueMinus_neg lam hmu halpha)).add
      (tendsto_const_mul_exp_neg_atTop c4 (eiEigenvaluePlus_neg hlam_lt hmu halpha))).add
      tendsto_const_nhds
  simpa only [zero_add] using hsum

/-- Under the stability condition $\lambda < \mu$ (with $\mu > 0$ and $\alpha > 0$), the
time-averaged expected isolated count $\frac{1}{t}\mathbb{E}[Y_{(0,t]}]$ along
`eiTrajectoryIsolated` converges to `eiLimitIsolatedRate` as $t \to +\infty$. -/
theorem tendsto_eiTrajectoryIsolated_div_atTop {lam mu alpha : ℝ} (nu c5 c6 c7 : ℝ)
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) :
    Filter.Tendsto (fun t ↦ eiTrajectoryIsolated lam mu alpha nu c5 c6 c7 t / t)
      Filter.atTop (nhds (eiLimitIsolatedRate lam mu alpha nu)) := by
  have hnum : Filter.Tendsto
      (fun t : ℝ ↦ c5 + c6 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c7 * Real.exp (eiEigenvaluePlus lam mu alpha * t)) Filter.atTop (nhds c5) := by
    simpa using ((tendsto_const_nhds (x := c5)).add
      (tendsto_const_mul_exp_neg_atTop c6 (eiEigenvalueMinus_neg lam hmu halpha))).add
      (tendsto_const_mul_exp_neg_atTop c7 (eiEigenvaluePlus_neg hlam_lt hmu halpha))
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ (c5 + c6 * Real.exp (eiEigenvalueMinus lam mu alpha * t) +
        c7 * Real.exp (eiEigenvaluePlus lam mu alpha * t)) / t +
        eiLimitIsolatedRate lam mu alpha nu)
      Filter.atTop (nhds (0 + eiLimitIsolatedRate lam mu alpha nu)) :=
    (hnum.div_atTop Filter.tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with t ht
  rw [eiTrajectoryIsolated_def]; field_simp

/-- Under the stability condition $\lambda < \mu$ (with $\mu > 0$ and $\alpha > 0$), the expected
cross-moment trajectory `eiTrajectoryCrossMoment` converges to `eiLimitCrossMoment` as
$t \to +\infty$. -/
theorem tendsto_eiTrajectoryCrossMoment_atTop {lam mu alpha : ℝ}
    (nu c8 c9 c10 c11 c12 : ℝ)
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) :
    Filter.Tendsto (eiTrajectoryCrossMoment lam mu alpha nu c8 c9 c10 c11 c12)
      Filter.atTop (nhds (eiLimitCrossMoment lam mu alpha nu)) := by
  have hrm := eiEigenvalueMinus_neg lam hmu halpha
  have hrp := eiEigenvaluePlus_neg hlam_lt hmu halpha
  have h2rm : 2 * eiEigenvalueMinus lam mu alpha < 0 := by linarith
  have h2rp : 2 * eiEigenvaluePlus lam mu alpha < 0 := by linarith
  have hsum : Filter.Tendsto (eiTrajectoryCrossMoment lam mu alpha nu c8 c9 c10 c11 c12)
      Filter.atTop (nhds (0 + 0 + 0 + 0 + 0 + eiLimitCrossMoment lam mu alpha nu)) :=
    ((((((tendsto_const_mul_exp_neg_atTop c8 (by linarith : -(mu + alpha) < 0)).add
      (tendsto_const_mul_exp_neg_atTop c9 hrm)).add
      (tendsto_const_mul_exp_neg_atTop c10 hrp)).add
      (tendsto_const_mul_exp_neg_atTop c11 h2rm)).add
      (tendsto_const_mul_exp_neg_atTop c12 h2rp)).add
      tendsto_const_nhds)
  simpa only [zero_add] using hsum

private theorem abs_add_mul_exp_le (c1 c2 : ℝ) {r1 r2 t : ℝ} (hr : r1 ≤ r2) (ht : 0 ≤ t) :
    |c1 * Real.exp (r1 * t) + c2 * Real.exp (r2 * t)| ≤ (|c1| + |c2|) * Real.exp (r2 * t) := by
  have hexp_le : Real.exp (r1 * t) ≤ Real.exp (r2 * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht)
  calc |c1 * Real.exp (r1 * t) + c2 * Real.exp (r2 * t)|
      ≤ |c1 * Real.exp (r1 * t)| + |c2 * Real.exp (r2 * t)| := abs_add_le _ _
    _ = |c1| * Real.exp (r1 * t) + |c2| * Real.exp (r2 * t) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    _ ≤ |c1| * Real.exp (r2 * t) + |c2| * Real.exp (r2 * t) := by gcongr
    _ = (|c1| + |c2|) * Real.exp (r2 * t) := by ring

/-- Exponential horizon truncation error bound for the exposed moment at horizon $t \ge 0$:
$|\mathbb{E}[E_t] - E^*| \le (|c_1| + |c_2|) e^{r_+ t}$, where $r_+ < 0$ when $\lambda < \mu$. -/
theorem abs_eiTrajectoryExposed_sub_eiLimitExposed_le
    (lam mu alpha nu c1 c2 : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |eiTrajectoryExposed lam mu alpha nu c1 c2 t - eiLimitExposed lam mu alpha nu| ≤
      (|c1| + |c2|) * Real.exp (eiEigenvaluePlus lam mu alpha * t) := by
  rw [eiTrajectoryExposed_def, add_sub_cancel_right]
  exact abs_add_mul_exp_le c1 c2 (eiEigenvalueMinus_le_eiEigenvaluePlus lam mu alpha) ht

/-- Exponential horizon truncation error bound for the infected moment at horizon $t \ge 0$:
$|\mathbb{E}[I_t] - I^*| \le (|c_3| + |c_4|) e^{r_+ t}$, where $r_+ < 0$ when $\lambda < \mu$. -/
theorem abs_eiTrajectoryInfected_sub_eiLimitInfected_le
    (lam mu alpha nu c3 c4 : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |eiTrajectoryInfected lam mu alpha nu c3 c4 t - eiLimitInfected lam mu alpha nu| ≤
      (|c3| + |c4|) * Real.exp (eiEigenvaluePlus lam mu alpha * t) := by
  rw [eiTrajectoryInfected_def, add_sub_cancel_right]
  exact abs_add_mul_exp_le c3 c4 (eiEigenvalueMinus_le_eiEigenvaluePlus lam mu alpha) ht

/-! ### Section 3.2: Method-of-Moments Parameter Estimators (Theorem 1, `\label{th3}`) -/

/-- Method-of-moments estimator
$\hat{\lambda} =
\frac{N^\star (\frac{R^*}{E^* I^*} - 1)(E^* + I^*)}{I^*(1 + (\frac{R^*}{E^* I^*} - 1)(E^* + I^*))}$
for the contact transmission rate $\lambda$ in terms of the limit moments
$(E^*, I^*, N^\star, R^*)$. -/
noncomputable def estimateLambda (eStar iStar nStar rStar : ℝ) : ℝ :=
  nStar * (rStar / (eStar * iStar) - 1) * (eStar + iStar) /
    (iStar * (1 + (rStar / (eStar * iStar) - 1) * (eStar + iStar)))
theorem estimateLambda_def (eStar iStar nStar rStar : ℝ) :
    estimateLambda eStar iStar nStar rStar =
      nStar * (rStar / (eStar * iStar) - 1) * (eStar + iStar) /
        (iStar * (1 + (rStar / (eStar * iStar) - 1) * (eStar + iStar))) := by rfl

/-- Method-of-moments estimator $\hat{\mu} = \frac{N^\star}{I^*}$ for the isolation rate $\mu$
in terms of the limit moments $(I^*, N^\star)$. -/
noncomputable def estimateMu (iStar nStar : ℝ) : ℝ := nStar / iStar
theorem estimateMu_def (iStar nStar : ℝ) : estimateMu iStar nStar = nStar / iStar := by rfl

/-- Method-of-moments estimator $\hat{\alpha} = \frac{N^\star}{E^*}$ for the incubation rate
$\alpha$ in terms of the limit moments $(E^*, N^\star)$. -/
noncomputable def estimateAlpha (eStar nStar : ℝ) : ℝ := nStar / eStar
theorem estimateAlpha_def (eStar nStar : ℝ) : estimateAlpha eStar nStar = nStar / eStar := by rfl

/-- Method-of-moments estimator $\hat{\nu} = I^* (\hat{\mu} - \hat{\lambda})$ for the exogenous
exposure rate $\nu$ in terms of the limit moments $(E^*, I^*, N^\star, R^*)$. -/
noncomputable def estimateNu (eStar iStar nStar rStar : ℝ) : ℝ :=
  iStar * (estimateMu iStar nStar - estimateLambda eStar iStar nStar rStar)
theorem estimateNu_def (eStar iStar nStar rStar : ℝ) :
    estimateNu eStar iStar nStar rStar =
      iStar * (estimateMu iStar nStar - estimateLambda eStar iStar nStar rStar) := by rfl

/-- Normalized covariance ratio identity
$\frac{R^*}{E^* I^*} - 1 = \frac{\alpha \lambda}{(\mu + \alpha)\nu}$
for the asymptotic limit moments. -/
theorem eiLimitCrossMoment_div_mul_sub_one {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0)
    (hmu_alpha : mu + alpha ≠ 0) :
    eiLimitCrossMoment lam mu alpha nu /
        (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1 =
      alpha * lam / ((mu + alpha) * nu) := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [eiLimitCrossMoment_def, eiLimitExposed_def, eiLimitInfected_def]; field_simp; ring

/-- Product identity $(\frac{R^*}{E^* I^*} - 1)(E^* + I^*) = \frac{\lambda}{\mu - \lambda}$ for the
asymptotic limit moments. -/
theorem eiLimitCrossMoment_ratio_mul_add {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0)
    (hmu_alpha : mu + alpha ≠ 0) :
    (eiLimitCrossMoment lam mu alpha nu /
        (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1) *
        (eiLimitExposed lam mu alpha nu + eiLimitInfected lam mu alpha nu) =
      lam / (mu - lam) := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [eiLimitCrossMoment_div_mul_sub_one hlam_ne halpha hmu hnu hmu_alpha,
    eiLimitExposed_def, eiLimitInfected_def]
  field_simp

/-- Shifted product identity
$1 + (\frac{R^*}{E^* I^*} - 1)(E^* + I^*) = \frac{\mu}{\mu - \lambda}$ for the asymptotic limit
moments. -/
theorem one_add_eiLimitCrossMoment_ratio_mul_add {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0)
    (hmu_alpha : mu + alpha ≠ 0) :
    1 + (eiLimitCrossMoment lam mu alpha nu /
        (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1) *
        (eiLimitExposed lam mu alpha nu + eiLimitInfected lam mu alpha nu) =
      mu / (mu - lam) := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [eiLimitCrossMoment_ratio_mul_add hlam_ne halpha hmu hnu hmu_alpha]; field_simp; ring

/-- The method-of-moments transmission rate estimator `estimateLambda` recovers $\lambda$ from the
asymptotic limit moments $(E^*, I^*, N^\star, R^*)$. -/
@[simp, grind =]
theorem estimateLambda_eiLimit {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0)
    (hmu_alpha : mu + alpha ≠ 0) :
    estimateLambda (eiLimitExposed lam mu alpha nu) (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) (eiLimitCrossMoment lam mu alpha nu) =
      lam := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [estimateLambda_def, mul_assoc (eiLimitIsolatedRate lam mu alpha nu),
    one_add_eiLimitCrossMoment_ratio_mul_add hlam_ne halpha hmu hnu hmu_alpha,
    eiLimitCrossMoment_ratio_mul_add hlam_ne halpha hmu hnu hmu_alpha,
    eiLimitIsolatedRate_def, eiLimitInfected_def]
  field_simp

/-- The method-of-moments isolation rate estimator `estimateMu` recovers $\mu$ from the asymptotic
limit moments $(I^*, N^\star)$. -/
@[simp, grind =]
theorem estimateMu_eiLimit {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (hnu : nu ≠ 0) :
    estimateMu (eiLimitInfected lam mu alpha nu) (eiLimitIsolatedRate lam mu alpha nu) = mu := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [estimateMu_def, eiLimitInfected_def, eiLimitIsolatedRate_def]; field_simp

/-- The method-of-moments incubation rate estimator `estimateAlpha` recovers $\alpha$ from the
asymptotic limit moments $(E^*, N^\star)$. -/
@[simp, grind =]
theorem estimateAlpha_eiLimit {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0) :
    estimateAlpha (eiLimitExposed lam mu alpha nu) (eiLimitIsolatedRate lam mu alpha nu) =
      alpha := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [estimateAlpha_def, eiLimitExposed_def, eiLimitIsolatedRate_def]; field_simp

/-- The method-of-moments exogenous exposure rate estimator `estimateNu` recovers $\nu$ from the
asymptotic limit moments $(E^*, I^*, N^\star, R^*)$. -/
@[simp, grind =]
theorem estimateNu_eiLimit {lam mu alpha nu : ℝ}
    (hlam_ne : lam ≠ mu) (halpha : alpha ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0)
    (hmu_alpha : mu + alpha ≠ 0) :
    estimateNu (eiLimitExposed lam mu alpha nu) (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) (eiLimitCrossMoment lam mu alpha nu) =
      nu := by
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  rw [estimateNu_def, estimateMu_eiLimit hlam_ne hnu,
    estimateLambda_eiLimit hlam_ne halpha hmu hnu hmu_alpha, eiLimitInfected_def]
  field_simp

/-- **Theorem 1 (`\label{th3}`, Eq. (3.2)) algebraic recovery**: exact recovery of all four
epidemiological parameters $(\lambda, \mu, \alpha, \nu)$ from the asymptotic limit moments
$(E^*, I^*, N^\star, R^*)$ under the stability condition $\lambda < \mu$ with
$\mu, \alpha, \nu > 0$ (under standard Lean axioms). -/
theorem theorem1_moment_parameter_recovery {lam mu alpha nu : ℝ}
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) (hnu : 0 < nu) :
    estimateLambda (eiLimitExposed lam mu alpha nu) (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) (eiLimitCrossMoment lam mu alpha nu) = lam ∧
      estimateMu (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) = mu ∧
      estimateAlpha (eiLimitExposed lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) = alpha ∧
      estimateNu (eiLimitExposed lam mu alpha nu) (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) (eiLimitCrossMoment lam mu alpha nu) = nu := by
  have hlam_ne : lam ≠ mu := ne_of_lt hlam_lt
  have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu
  have hnu_ne : nu ≠ 0 := ne_of_gt hnu
  have hmu_alpha : mu + alpha ≠ 0 := ne_of_gt (add_pos hmu halpha)
  exact ⟨estimateLambda_eiLimit hlam_ne halpha_ne hmu_ne hnu_ne hmu_alpha,
    estimateMu_eiLimit hlam_ne hnu_ne,
    estimateAlpha_eiLimit hlam_ne halpha_ne hmu_ne hnu_ne,
    estimateNu_eiLimit hlam_ne halpha_ne hmu_ne hnu_ne hmu_alpha⟩

/-- Converse bijection of the method-of-moments transformation: for any positive limit moments
$E^*, I^*, N^\star > 0$ satisfying $E^* I^* \le R^*$, the estimated parameters
$(\hat{\lambda}, \hat{\mu}, \hat{\alpha}, \hat{\nu})$ satisfy $0 \le \hat{\lambda} < \hat{\mu}$,
$\hat{\alpha} > 0$, $\hat{\nu} > 0$, and their limit moments equal $(E^*, I^*, N^\star, R^*)$. -/
theorem eiLimit_of_estimate {eStar iStar nStar rStar : ℝ}
    (he : 0 < eStar) (hi : 0 < iStar) (hn : 0 < nStar) (hr : eStar * iStar ≤ rStar) :
    0 ≤ estimateLambda eStar iStar nStar rStar ∧
      estimateLambda eStar iStar nStar rStar < estimateMu iStar nStar ∧
      0 < estimateAlpha eStar nStar ∧
      0 < estimateNu eStar iStar nStar rStar ∧
      eiLimitExposed (estimateLambda eStar iStar nStar rStar) (estimateMu iStar nStar)
        (estimateAlpha eStar nStar) (estimateNu eStar iStar nStar rStar) = eStar ∧
      eiLimitInfected (estimateLambda eStar iStar nStar rStar) (estimateMu iStar nStar)
        (estimateAlpha eStar nStar) (estimateNu eStar iStar nStar rStar) = iStar ∧
      eiLimitIsolatedRate (estimateLambda eStar iStar nStar rStar) (estimateMu iStar nStar)
        (estimateAlpha eStar nStar) (estimateNu eStar iStar nStar rStar) = nStar ∧
      eiLimitCrossMoment (estimateLambda eStar iStar nStar rStar) (estimateMu iStar nStar)
        (estimateAlpha eStar nStar) (estimateNu eStar iStar nStar rStar) = rStar := by
  have hei : 0 < eStar * iStar := mul_pos he hi
  have hratio : 0 ≤ rStar / (eStar * iStar) - 1 := by rw [sub_nonneg, one_le_div hei]; exact hr
  obtain ⟨q, hq⟩ : ∃ q, (rStar / (eStar * iStar) - 1) * (eStar + iStar) = q := ⟨_, rfl⟩
  have hq_nonneg : 0 ≤ q := by rw [← hq]; exact mul_nonneg hratio (add_nonneg he.le hi.le)
  have h1q_pos : 0 < 1 + q := by linarith
  have he_ne : eStar ≠ 0 := ne_of_gt he
  have hi_ne : iStar ≠ 0 := ne_of_gt hi
  have hn_ne : nStar ≠ 0 := ne_of_gt hn
  have h1q_ne : 1 + q ≠ 0 := ne_of_gt h1q_pos
  have hlam_q : estimateLambda eStar iStar nStar rStar = nStar * q / (iStar * (1 + q)) := by
    rw [estimateLambda_def, mul_assoc nStar, hq]
  have hsub_eq : estimateMu iStar nStar - estimateLambda eStar iStar nStar rStar =
      nStar / (iStar * (1 + q)) := by rw [estimateMu_def, hlam_q]; field_simp; ring
  have hnu_q : estimateNu eStar iStar nStar rStar = nStar / (1 + q) := by
    rw [estimateNu_def, hsub_eq]; field_simp
  have hdiff_pos : 0 < estimateMu iStar nStar - estimateLambda eStar iStar nStar rStar := by
    rw [hsub_eq]; positivity
  refine ⟨by rw [hlam_q]; positivity, sub_pos.mp hdiff_pos,
    by rw [estimateAlpha_def]; positivity, by rw [hnu_q]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [eiLimitExposed_def, hsub_eq, hnu_q, estimateAlpha_def, estimateMu_def]; field_simp
  · rw [eiLimitInfected_def, hsub_eq, hnu_q]; field_simp
  · rw [eiLimitIsolatedRate_def, hsub_eq, hnu_q, estimateMu_def]; field_simp
  · rw [eiLimitCrossMoment_def, hsub_eq, hnu_q, hlam_q, estimateAlpha_def, estimateMu_def]
    have hsum_ne : eStar + iStar ≠ 0 := ne_of_gt (add_pos he hi)
    have hq_rel : q * (eStar * iStar) = (rStar - eStar * iStar) * (eStar + iStar) := by
      rw [← hq]; field_simp
    field_simp
    linear_combination hq_rel

/-- Plug-in consistency of the moment estimators: if empirical moment estimators
$(\hat{E}_n, \hat{I}_n, \hat{N}_n, \hat{R}_n)$ converge along a filter $l$ to the true limit
moments $(E^*, I^*, N^\star, R^*)$ for parameters satisfying $\lambda < \mu$ and
$\mu, \alpha, \nu > 0$, then
$(\mathrm{estimateLambda}, \mathrm{estimateMu}, \mathrm{estimateAlpha}, \mathrm{estimateNu})$
converge along $l$ to $(\lambda, \mu, \alpha, \nu)$. -/
theorem tendsto_moment_estimators {ι : Type*} {l : Filter ι}
    {eHat iHat nHat rHat : ι → ℝ} {lam mu alpha nu : ℝ}
    (hlam_lt : lam < mu) (hmu : 0 < mu) (halpha : 0 < alpha) (hnu : 0 < nu)
    (he : Filter.Tendsto eHat l (nhds (eiLimitExposed lam mu alpha nu)))
    (hi : Filter.Tendsto iHat l (nhds (eiLimitInfected lam mu alpha nu)))
    (hn : Filter.Tendsto nHat l (nhds (eiLimitIsolatedRate lam mu alpha nu)))
    (hr : Filter.Tendsto rHat l (nhds (eiLimitCrossMoment lam mu alpha nu))) :
    Filter.Tendsto (fun k ↦ estimateLambda (eHat k) (iHat k) (nHat k) (rHat k)) l (nhds lam) ∧
      Filter.Tendsto (fun k ↦ estimateMu (iHat k) (nHat k)) l (nhds mu) ∧
      Filter.Tendsto (fun k ↦ estimateAlpha (eHat k) (nHat k)) l (nhds alpha) ∧
      Filter.Tendsto (fun k ↦ estimateNu (eHat k) (iHat k) (nHat k) (rHat k)) l (nhds nu) := by
  have hpos := eiLimitMoments_pos hlam_lt hmu halpha hnu
  have hrec := theorem1_moment_parameter_recovery hlam_lt hmu halpha hnu
  have he_ne : eiLimitExposed lam mu alpha nu ≠ 0 := ne_of_gt hpos.1
  have hi_ne : eiLimitInfected lam mu alpha nu ≠ 0 := ne_of_gt hpos.2.1
  have h1q_eq := one_add_eiLimitCrossMoment_ratio_mul_add (ne_of_lt hlam_lt) (ne_of_gt halpha)
    (ne_of_gt hmu) (ne_of_gt hnu) (ne_of_gt (add_pos hmu halpha))
  have h1q_pos : 0 < 1 + (eiLimitCrossMoment lam mu alpha nu /
      (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1) *
      (eiLimitExposed lam mu alpha nu + eiLimitInfected lam mu alpha nu) := by
    rw [h1q_eq]; have : 0 < mu - lam := sub_pos.mpr hlam_lt; positivity
  have hMu : Filter.Tendsto (fun k ↦ estimateMu (iHat k) (nHat k)) l (nhds mu) := by
    rw [← hrec.2.1]; exact hn.div hi hi_ne
  have hAlpha : Filter.Tendsto (fun k ↦ estimateAlpha (eHat k) (nHat k)) l (nhds alpha) := by
    rw [← hrec.2.2.1]; exact hn.div he he_ne
  have hRatio : Filter.Tendsto
      (fun k ↦ (rHat k / (eHat k * iHat k) - 1) * (eHat k + iHat k)) l
      (nhds ((eiLimitCrossMoment lam mu alpha nu /
        (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1) *
        (eiLimitExposed lam mu alpha nu + eiLimitInfected lam mu alpha nu))) :=
    ((hr.div (he.mul hi) (mul_ne_zero he_ne hi_ne)).sub tendsto_const_nhds).mul (he.add hi)
  have hLambda : Filter.Tendsto
      (fun k ↦ estimateLambda (eHat k) (iHat k) (nHat k) (rHat k)) l (nhds lam) := by
    rw [← hrec.1, estimateLambda_def]
    have hnum : Filter.Tendsto
        (fun k ↦ nHat k * (rHat k / (eHat k * iHat k) - 1) * (eHat k + iHat k)) l
        (nhds (eiLimitIsolatedRate lam mu alpha nu *
          (eiLimitCrossMoment lam mu alpha nu /
            (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1) *
          (eiLimitExposed lam mu alpha nu + eiLimitInfected lam mu alpha nu))) := by
      simpa only [mul_assoc] using hn.mul hRatio
    have hden : Filter.Tendsto
        (fun k ↦ iHat k * (1 + (rHat k / (eHat k * iHat k) - 1) * (eHat k + iHat k))) l
        (nhds (eiLimitInfected lam mu alpha nu *
          (1 + (eiLimitCrossMoment lam mu alpha nu /
            (eiLimitExposed lam mu alpha nu * eiLimitInfected lam mu alpha nu) - 1) *
            (eiLimitExposed lam mu alpha nu + eiLimitInfected lam mu alpha nu)))) :=
      hi.mul (tendsto_const_nhds.add hRatio)
    exact hnum.div hden (mul_ne_zero hi_ne (ne_of_gt h1q_pos))
  have hNu : Filter.Tendsto
      (fun k ↦ estimateNu (eHat k) (iHat k) (nHat k) (rHat k)) l (nhds nu) := by
    rw [← hrec.2.2.2, estimateNu_def, hrec.2.1, hrec.1]
    exact hi.mul (hMu.sub hLambda)
  exact ⟨hLambda, hMu, hAlpha, hNu⟩

/-! ### Section 4.4: Fast-Incubation Limit Equivalence ($\alpha \to +\infty$) -/

/-- In the rapid-incubation limit $\alpha \to +\infty$, the asymptotic exposed population mean
$E^*(\alpha) = \frac{\mu \nu}{\alpha (\mu - \lambda)}$ converges to $0$. -/
theorem tendsto_eiLimitExposed_atTop_alpha (lam mu nu : ℝ) :
    Filter.Tendsto (fun alpha ↦ eiLimitExposed lam mu alpha nu) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun alpha : ℝ ↦ (mu * nu / (mu - lam)) / alpha)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine h1.congr (fun alpha ↦ ?_)
  rw [eiLimitExposed_def, div_div, mul_comm (mu - lam) alpha]

/-- In the rapid-incubation limit $\alpha \to +\infty$, the scaled cross-moment
$\alpha R^*(\alpha)$ converges to $\frac{\mu \nu (\nu + \lambda)}{(\mu - \lambda)^2}$. -/
theorem tendsto_eiLimitCrossMoment_mul_alpha_atTop (lam mu nu : ℝ) :
    Filter.Tendsto (fun alpha ↦ alpha * eiLimitCrossMoment lam mu alpha nu)
      Filter.atTop (nhds (mu * nu * (nu + lam) / (mu - lam) ^ 2)) := by
  have hadd : Filter.Tendsto (fun alpha : ℝ ↦ mu + alpha) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop mu Filter.tendsto_id
  have hrat : Filter.Tendsto (fun alpha : ℝ ↦ 1 - mu / (mu + alpha))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hadd)
  rw [sub_zero] at hrat
  have hlim : Filter.Tendsto
      (fun alpha : ℝ ↦ (mu * nu / (mu - lam) ^ 2) * (nu + lam * (1 - mu / (mu + alpha))))
      Filter.atTop (nhds ((mu * nu / (mu - lam) ^ 2) * (nu + lam * 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hrat))
  have htarget : (mu * nu / (mu - lam) ^ 2) * (nu + lam * 1) =
      mu * nu * (nu + lam) / (mu - lam) ^ 2 := by ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    Filter.eventually_gt_atTop (-mu)] with alpha halpha hmu_alpha
  have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
  have hadd_ne : mu + alpha ≠ 0 := by linarith
  rw [eiLimitCrossMoment_def]
  have h1 : 1 - mu / (mu + alpha) = alpha / (mu + alpha) := by field_simp; ring
  rw [h1]
  calc
    mu * nu / (mu - lam) ^ 2 * (nu + lam * (alpha / (mu + alpha)))
      = (mu * nu * ((mu + alpha) * nu + alpha * lam) / (mu + alpha)) / (mu - lam) ^ 2 := by
        field_simp
    _ = alpha * (mu * nu * ((mu + alpha) * nu + alpha * lam) /
          (alpha * (mu - lam) ^ 2 * (mu + alpha))) := by
        rw [div_div, ← mul_div_mul_left _ _ halpha_ne]; ring

/-- In the rapid-incubation limit $\alpha \to +\infty$ (for $\mu \ne 0$), the stationary infected
second moment $(I^2)^*(\alpha)$ of the two-compartment model converges to
$\frac{\nu}{\mu - \lambda} + \frac{\nu (\nu + \lambda)}{(\mu - \lambda)^2}$, matching the stationary
second moment of the one-compartment linear birth-death-immigration (LBDI) model. -/
theorem tendsto_eiLimitInfectedSq_atTop_alpha (lam : ℝ) {mu : ℝ} (hmu : mu ≠ 0) (nu : ℝ) :
    Filter.Tendsto (fun alpha ↦ eiLimitInfectedSq lam mu alpha nu)
      Filter.atTop (nhds (nu / (mu - lam) + nu * (nu + lam) / (mu - lam) ^ 2)) := by
  have hcross := tendsto_eiLimitCrossMoment_mul_alpha_atTop lam mu nu
  have hsum := (tendsto_const_nhds (x := nu / (mu - lam))).add (hcross.const_mul (1 / mu))
  have htarget : nu / (mu - lam) + 1 / mu * (mu * nu * (nu + lam) / (mu - lam) ^ 2) =
      nu / (mu - lam) + nu * (nu + lam) / (mu - lam) ^ 2 := by field_simp
  rw [htarget] at hsum
  refine hsum.congr (fun alpha ↦ ?_)
  rw [eiLimitInfectedSq_def, eiLimitInfected_def]; ring

/-- The stationary infected mean $I^* = \frac{\nu}{\mu - \lambda}$ is invariant with respect to the
incubation rate $\alpha$, coinciding with the stationary mean of the one-compartment LBDI
model. -/
theorem eiLimitInfected_indep_alpha (lam mu alpha₁ alpha₂ nu : ℝ) :
    eiLimitInfected lam mu alpha₁ nu = eiLimitInfected lam mu alpha₂ nu := by rfl

/-- The asymptotic isolation rate $N^\star = \frac{\mu \nu}{\mu - \lambda}$ is invariant with
respect to the incubation rate $\alpha$, coinciding with the stationary isolation rate of the
one-compartment LBDI model. -/
theorem eiLimitIsolatedRate_indep_alpha (lam mu alpha₁ alpha₂ nu : ℝ) :
    eiLimitIsolatedRate lam mu alpha₁ nu = eiLimitIsolatedRate lam mu alpha₂ nu := by rfl

end Papers.arxiv_2403_18875

end
