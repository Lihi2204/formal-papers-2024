module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v1),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Parameter Estimation of Partially Observed Second-Order Diffusion Processes

This module defines the mathematical objects, finite-difference velocity approximations,
stochastic gradient descent (SGD) updates, Kalman filter updates, numerical benchmark dynamics,
and modified negative log-likelihood from Jan Albrecht and Sebastian Reich, *Parameter estimation
for partially observed second-order diffusion processes* (`arXiv:2406.14738v1`).

## Main declarations

* `Papers.arxiv_2406_14738.IsSecondOrderSDE`, `Papers.arxiv_2406_14738.IsSecondOrderRefProcess`:
  second-order stochastic differential equations (Eqs. (1)–(2)).
* `Papers.arxiv_2406_14738.ergodicLeastSquares`, `Papers.arxiv_2406_14738.fisherInfoMatrix`:
  ergodic least-squares functional and Fisher information matrix (Eq. (3)).
* `Papers.arxiv_2406_14738.sampleTime`, `Papers.arxiv_2406_14738.velHalfApprox`,
  `Papers.arxiv_2406_14738.velCenteredApprox`: discrete sampling times $t_n = n\tau$ and
  finite-difference velocity approximations $\tilde U_{n+1/2}$ and $\tilde U_n$
  (Eqs. (5), (7)).
* `Papers.arxiv_2406_14738.learningRate`, `Papers.arxiv_2406_14738.innovationDiscrete`,
  `Papers.arxiv_2406_14738.standardSGDStep`: standard discrete-time SGD
  (Eqs. (6), (8)).
* `Papers.arxiv_2406_14738.IsLinearOU`, `Papers.arxiv_2406_14738.continuousInnovation`,
  `Papers.arxiv_2406_14738.weightedInnovationDrift`, `Papers.arxiv_2406_14738.trueVelSGDStep`,
  `Papers.arxiv_2406_14738.trueVelSGDSum`, `Papers.arxiv_2406_14738.standardSGDStepOU`,
  `Papers.arxiv_2406_14738.discreteInnovSum`, `Papers.arxiv_2406_14738.shiftedSGDStepOU`,
  `Papers.arxiv_2406_14738.xiTilde`, `Papers.arxiv_2406_14738.rescaledInnovPartialSum`,
  `Papers.arxiv_2406_14738.diffusionEstimator`: Ornstein–Uhlenbeck test problem (Eq. (9)),
  continuous/discrete innovations (Eqs. (12), (16), (18), (20)), shifted OU SGD (Eq. (23)),
  rescaled velocity-difference innovation $\tilde\Xi_n$ (Eq. (25)), partial sum $Z_t$, and
  diffusion constant estimator $\sigma_N$ (Eq. (33)).
* `Papers.arxiv_2406_14738.shiftedSGDStep`, `Papers.arxiv_2406_14738.shiftedSGDStepAlt`:
  shifted unbiased discrete-time SGD updates (Eqs. (34)–(35)).
* `Papers.arxiv_2406_14738.unbiasedKalmanGain`,
  `Papers.arxiv_2406_14738.unbiasedKalmanMeanStep`,
  `Papers.arxiv_2406_14738.unbiasedKalmanCovStep`,
  `Papers.arxiv_2406_14738.unbiasedKalmanRun`: online unbiased Kalman filter updates
  (Eqs. (36)–(37)).
* `Papers.arxiv_2406_14738.cubicDampingDrift`, `Papers.arxiv_2406_14738.cubicDampingBasis`:
  nonlinear second-order numerical test problem (Section 5, Eq. (38)).
* `Papers.arxiv_2406_14738.modifiedNegLogLik`: corrected negative log-likelihood
  $\mathcal{L}(\theta,\sigma)$ (Eq. (39)).

## Source correspondence

* `draft_v1.tex`, Section 1: Eqs. (1)–(8).
* `draft_v1.tex`, Section 2: Eqs. (9)–(33).
* `draft_v1.tex`, Section 3: Eqs. (34)–(35).
* `draft_v1.tex`, Section 4: Eqs. (36)–(37).
* `draft_v1.tex`, Section 5: Eq. (38).
* `draft_v1.tex`, Section 6: Eq. (39).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Real InnerProductSpace

namespace Papers.arxiv_2406_14738

/-! ### Section 1: Second-order SDE, ergodic least squares, and finite-difference velocities -/

section Section1

/-- Pathwise integral formulation of the second-order stochastic differential equation
$\mathrm{d}U_t = f(X_t, U_t)\,\mathrm{d}t + F(X_t, U_t)\theta\,\mathrm{d}t +
\sqrt{\sigma}\,\mathrm{d}W_t$, $\mathrm{d}X_t = U_t\,\mathrm{d}t$ on $[0, \infty)$. -/
def IsSecondOrderSDE {Ω : Type*} {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ)
    (W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    X t ω - X s ω = (∫ r in s..t, U r ω) ∧
      U t ω - U s ω =
        (∫ r in s..t, f (X r ω) (U r ω)) +
          (∫ r in s..t, Matrix.toEuclideanLin (F (X r ω) (U r ω)) θ) +
          Real.sqrt σ • (W t ω - W s ω)

/-- Definitional characterization of `IsSecondOrderSDE`. -/
theorem isSecondOrderSDE_def {Ω : Type*} {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ)
    (W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderSDE f F θ σ W X U ↔
      ∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        X t ω - X s ω = (∫ r in s..t, U r ω) ∧
          U t ω - U s ω =
            (∫ r in s..t, f (X r ω) (U r ω)) +
              (∫ r in s..t, Matrix.toEuclideanLin (F (X r ω) (U r ω)) θ) +
              Real.sqrt σ • (W t ω - W s ω) :=
  Iff.rfl

/-- Pathwise integral formulation of the reference data process
$\mathrm{d}U_t^\dagger = g(X_t^\dagger, U_t^\dagger)\,\mathrm{d}t +
\sqrt{\sigma}\,\mathrm{d}W_t^\dagger$, $\mathrm{d}X_t^\dagger = U_t^\dagger\,\mathrm{d}t$. -/
def IsSecondOrderRefProcess {Ω : Type*} {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    X t ω - X s ω = (∫ r in s..t, U r ω) ∧
      U t ω - U s ω =
        (∫ r in s..t, g (X r ω) (U r ω)) + Real.sqrt σ • (W t ω - W s ω)

/-- Definitional characterization of `IsSecondOrderRefProcess`. -/
theorem isSecondOrderRefProcess_def {Ω : Type*} {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderRefProcess g σ W X U ↔
      ∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        X t ω - X s ω = (∫ r in s..t, U r ω) ∧
          U t ω - U s ω =
            (∫ r in s..t, g (X r ω) (U r ω)) + Real.sqrt σ • (W t ω - W s ω) :=
  Iff.rfl

/-- Ergodic least-squares objective
$\mathcal{L}(\theta) = \frac{1}{2}\mathbb{E}_\mu[\|g(X,U) - f(X,U) - F(X,U)\theta\|^2]$. -/
noncomputable def ergodicLeastSquares {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ z, ‖g z.1 z.2 - f z.1 z.2 - Matrix.toEuclideanLin (F z.1 z.2) θ‖ ^ 2 ∂μ

/-- Definitional expansion of `ergodicLeastSquares`. -/
theorem ergodicLeastSquares_def {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    ergodicLeastSquares μ g f F θ =
      (1 / 2 : ℝ) *
        ∫ z, ‖g z.1 z.2 - f z.1 z.2 - Matrix.toEuclideanLin (F z.1 z.2) θ‖ ^ 2 ∂μ := by
  rfl

/-- Fisher information matrix $\mathbb{E}_\mu[F(X, U)^\top F(X, U)]$. -/
noncomputable def fisherInfoMatrix {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ) :
    Matrix (Fin d_θ) (Fin d_θ) ℝ :=
  fun i j ↦ ∫ z, ((F z.1 z.2)ᵀ * F z.1 z.2) i j ∂μ

/-- Definitional expansion of `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ) :
    fisherInfoMatrix μ F = fun i j ↦ ∫ z, ((F z.1 z.2)ᵀ * F z.1 z.2) i j ∂μ := by
  rfl

@[simp]
theorem fisherInfoMatrix_apply {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (i j : Fin d_θ) :
    fisherInfoMatrix μ F i j = ∫ z, ((F z.1 z.2)ᵀ * F z.1 z.2) i j ∂μ := by
  rfl

/-- Uniform sampling grid time $t_n = n \tau$. -/
def sampleTime (τ : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) * τ

/-- Definitional expansion of `sampleTime`. -/
theorem sampleTime_def (τ : ℝ) (n : ℤ) : sampleTime τ n = (n : ℝ) * τ := by
  rfl

@[simp]
theorem sampleTime_zero (τ : ℝ) : sampleTime τ 0 = 0 := by
  simp [sampleTime]

theorem sampleTime_add_one (τ : ℝ) (n : ℤ) :
    sampleTime τ (n + 1) = sampleTime τ n + τ := by
  simp only [sampleTime, Int.cast_add, Int.cast_one]
  ring

theorem sampleTime_sub_one (τ : ℝ) (n : ℤ) :
    sampleTime τ (n - 1) = sampleTime τ n - τ := by
  simp only [sampleTime, Int.cast_sub, Int.cast_one]
  ring

theorem sampleTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {n : ℤ} (hn : 0 ≤ n) :
    0 ≤ sampleTime τ n := by
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_nonneg hn' hτ

/-- Half-step finite-difference velocity approximation
$\tilde U_{n+1/2} := (X_{t_{n+1}} - X_{t_n}) / \tau$. -/
noncomputable def velHalfApprox {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (n : ℤ) : E :=
  (1 / τ) • (X (sampleTime τ (n + 1)) - X (sampleTime τ n))

/-- Definitional expansion of `velHalfApprox`. -/
theorem velHalfApprox_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (n : ℤ) :
    velHalfApprox X τ n = (1 / τ) • (X (sampleTime τ (n + 1)) - X (sampleTime τ n)) := by
  rfl

/-- Centered finite-difference velocity approximation
$\tilde U_n := \frac{1}{2}(\tilde U_{n+1/2} + \tilde U_{n-1/2})$. -/
noncomputable def velCenteredApprox {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (n : ℤ) : E :=
  (1 / 2 : ℝ) • (velHalfApprox X τ n + velHalfApprox X τ (n - 1))

/-- Definitional expansion of `velCenteredApprox`. -/
theorem velCenteredApprox_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (n : ℤ) :
    velCenteredApprox X τ n =
      (1 / 2 : ℝ) • (velHalfApprox X τ n + velHalfApprox X τ (n - 1)) := by
  rfl

/-- Identity $\tilde U_n = \frac{1}{2\tau}(X_{t_{n+1}} - X_{t_{n-1}})$. -/
theorem velCenteredApprox_eq_central_diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (n : ℤ) :
    velCenteredApprox X τ n =
      (1 / (2 * τ)) • (X (sampleTime τ (n + 1)) - X (sampleTime τ (n - 1))) := by
  simp only [velCenteredApprox, velHalfApprox, sub_add_cancel]
  rw [← smul_add, sub_add_sub_cancel, smul_smul]
  congr 1
  ring

/-- Local time-average representation
$\tilde U_{n+1/2} = \frac{1}{\tau}\int_{t_n}^{t_{n+1}} U_t\,\mathrm{d}t$. -/
theorem velHalfApprox_eq_timeAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X U : ℝ → E} {τ : ℝ} {n : ℤ}
    (hX : X (sampleTime τ (n + 1)) - X (sampleTime τ n) =
      ∫ t in sampleTime τ n..sampleTime τ (n + 1), U t) :
    velHalfApprox X τ n = (1 / τ) • ∫ t in sampleTime τ n..sampleTime τ (n + 1), U t := by
  rw [velHalfApprox, hX]

/-- Diminishing learning rate $\alpha_t = c_1 / (c_2 + t)$. -/
noncomputable def learningRate (c₁ c₂ t : ℝ) : ℝ :=
  c₁ / (c₂ + t)

/-- Definitional expansion of `learningRate`. -/
theorem learningRate_def (c₁ c₂ t : ℝ) : learningRate c₁ c₂ t = c₁ / (c₂ + t) := by
  rfl

/-- Discrete-time innovation
$\Delta I_n(\theta) := (\tilde U_{n+1/2} - \tilde U_{n-1/2}) -
(f(X_{t_n}, \tilde U_n) + F(X_{t_n}, \tilde U_n)\theta)\tau$. -/
noncomputable def innovationDiscrete {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) : EuclideanSpace ℝ (Fin d) :=
  (velHalfApprox X τ n - velHalfApprox X τ (n - 1)) -
    τ • (f (X (sampleTime τ n)) (velCenteredApprox X τ n) +
      Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)

/-- Definitional expansion of `innovationDiscrete`. -/
theorem innovationDiscrete_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    innovationDiscrete f F X τ n θ =
      (velHalfApprox X τ n - velHalfApprox X τ (n - 1)) -
        τ • (f (X (sampleTime τ n)) (velCenteredApprox X τ n) +
          Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) := by
  rfl

/-- Standard discretized SGD update
$\theta_{n+1} := \theta_n + \alpha_{t_n} F(X_{t_n}, \tilde U_n)^\top \Delta I_n(\theta_n)$. -/
noncomputable def standardSGDStep {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) : EuclideanSpace ℝ (Fin d_θ) :=
  θ + learningRate c₁ c₂ (sampleTime τ n) •
    Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
      (innovationDiscrete f F X τ n θ)

/-- Definitional expansion of `standardSGDStep`. -/
theorem standardSGDStep_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    standardSGDStep f F X τ c₁ c₂ n θ =
      θ + learningRate c₁ c₂ (sampleTime τ n) •
        Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
          (innovationDiscrete f F X τ n θ) := by
  rfl

end Section1

/-! ### Section 2: Motivating linear Ornstein–Uhlenbeck example and rescaled innovations -/

section Section2

/-- One-dimensional linear Ornstein–Uhlenbeck velocity process
$\mathrm{d}U_t^\dagger = -\theta_\ast U_t^\dagger\,\mathrm{d}t +
\sqrt{\sigma}\,\mathrm{d}W_t^\dagger$, $\mathrm{d}X_t^\dagger = U_t^\dagger\,\mathrm{d}t$. -/
def IsLinearOU {Ω : Type*} (θ_star σ : ℝ) (W X U : ℝ → Ω → ℝ) : Prop :=
  ∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    X t ω - X s ω = (∫ r in s..t, U r ω) ∧
      U t ω - U s ω = -θ_star * (∫ r in s..t, U r ω) + Real.sqrt σ * (W t ω - W s ω)

/-- Definitional characterization of `IsLinearOU`. -/
theorem isLinearOU_def {Ω : Type*} (θ_star σ : ℝ) (W X U : ℝ → Ω → ℝ) :
    IsLinearOU θ_star σ W X U ↔
      ∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        X t ω - X s ω = (∫ r in s..t, U r ω) ∧
          U t ω - U s ω = -θ_star * (∫ r in s..t, U r ω) + Real.sqrt σ * (W t ω - W s ω) :=
  Iff.rfl

/-- Continuous-time SGD innovation process
$I_t = \int_0^t (\theta_s - \theta_\ast) U_s^\dagger\,\mathrm{d}s +
\sqrt{\sigma}(W_t^\dagger - W_0^\dagger)$. -/
noncomputable def continuousInnovation (θ : ℝ → ℝ) (θ_star σ : ℝ)
    (U W : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, (θ s - θ_star) * U s) + Real.sqrt σ * (W t - W 0)

/-- Definitional expansion of `continuousInnovation`. -/
theorem continuousInnovation_def (θ : ℝ → ℝ) (θ_star σ : ℝ) (U W : ℝ → ℝ) (t : ℝ) :
    continuousInnovation θ θ_star σ U W t =
      (∫ s in (0 : ℝ)..t, (θ s - θ_star) * U s) + Real.sqrt σ * (W t - W 0) := by
  rfl

/-- Drift part of the weighted continuous-time innovation integral
$\int_0^t \alpha_s U_s^\dagger (\theta_s - \theta_\ast) U_s^\dagger\,\mathrm{d}s$. -/
noncomputable def weightedInnovationDrift (α θ : ℝ → ℝ) (θ_star : ℝ)
    (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, α s * U s * ((θ s - θ_star) * U s)

/-- Definitional expansion of `weightedInnovationDrift`. -/
theorem weightedInnovationDrift_def (α θ : ℝ → ℝ) (θ_star : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    weightedInnovationDrift α θ θ_star U t =
      ∫ s in (0 : ℝ)..t, α s * U s * ((θ s - θ_star) * U s) := by
  rfl

/-- Discrete-time SGD update using exact velocity observations $U_{t_n}^\dagger$. -/
noncomputable def trueVelSGDStep (U : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  θ - learningRate c₁ c₂ (sampleTime τ n) * U (sampleTime τ n) *
    (U (sampleTime τ (n + 1)) - U (sampleTime τ n) +
      (θ / 2) * (U (sampleTime τ (n + 1)) + U (sampleTime τ n)) * τ)

/-- Definitional expansion of `trueVelSGDStep`. -/
theorem trueVelSGDStep_def (U : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℕ) (θ : ℝ) :
    trueVelSGDStep U τ c₁ c₂ n θ =
      θ - learningRate c₁ c₂ (sampleTime τ n) * U (sampleTime τ n) *
        (U (sampleTime τ (n + 1)) - U (sampleTime τ n) +
          (θ / 2) * (U (sampleTime τ (n + 1)) + U (sampleTime τ n)) * τ) := by
  rfl

/-- Discrete-time SGD sum using true velocity observations. -/
noncomputable def trueVelSGDSum (U : ℝ → ℝ) (θ : ℕ → ℝ) (τ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    U (sampleTime τ n) *
      (U (sampleTime τ (n + 1)) - U (sampleTime τ n) +
        (θ n / 2) * (U (sampleTime τ (n + 1)) + U (sampleTime τ n)) * τ)

/-- Definitional expansion of `trueVelSGDSum`. -/
theorem trueVelSGDSum_def (U : ℝ → ℝ) (θ : ℕ → ℝ) (τ : ℝ) (N : ℕ) :
    trueVelSGDSum U θ τ N =
      ∑ n ∈ Finset.range N,
        U (sampleTime τ n) *
          (U (sampleTime τ (n + 1)) - U (sampleTime τ n) +
            (θ n / 2) * (U (sampleTime τ (n + 1)) + U (sampleTime τ n)) * τ) := by
  rfl

/-- Standard discretized SGD step specialized to the 1D linear OU problem. -/
noncomputable def standardSGDStepOU (X : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℤ) (θ : ℝ) : ℝ :=
  θ - learningRate c₁ c₂ (sampleTime τ n) * velCenteredApprox X τ n *
    (velHalfApprox X τ n - velHalfApprox X τ (n - 1) + θ * velCenteredApprox X τ n * τ)

/-- Definitional expansion of `standardSGDStepOU`. -/
theorem standardSGDStepOU_def (X : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℤ) (θ : ℝ) :
    standardSGDStepOU X τ c₁ c₂ n θ =
      θ - learningRate c₁ c₂ (sampleTime τ n) * velCenteredApprox X τ n *
        (velHalfApprox X τ n - velHalfApprox X τ (n - 1) + θ * velCenteredApprox X τ n * τ) := by
  rfl

/-- Expanded position-difference form of `standardSGDStepOU`. -/
theorem standardSGDStepOU_eq_pos_diff (X : ℝ → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (c₁ c₂ : ℝ)
    (n : ℤ) (θ : ℝ) :
    standardSGDStepOU X τ c₁ c₂ n θ =
      θ - (learningRate c₁ c₂ (sampleTime τ n) / 2) *
        (X (sampleTime τ (n + 1)) - X (sampleTime τ (n - 1))) *
        ((X (sampleTime τ (n + 1)) - 2 * X (sampleTime τ n) + X (sampleTime τ (n - 1))) / τ ^ 2 +
          (θ / 2) * ((X (sampleTime τ (n + 1)) - X (sampleTime τ (n - 1))) / τ)) := by
  simp only [standardSGDStepOU, velCenteredApprox_eq_central_diff, velHalfApprox, smul_eq_mul,
    sub_add_cancel]
  field_simp
  ring

/-- Discrete position-only innovation sum $I_N$ for the 1D linear OU problem. -/
noncomputable def discreteInnovSum (X : ℝ → ℝ) (θ : ℤ → ℝ) (τ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
    ((X (sampleTime τ (n + 1)) - 2 * X (sampleTime τ n) + X (sampleTime τ (n - 1))) / τ ^ 2 +
      (θ n / 2) * ((X (sampleTime τ (n + 1)) - X (sampleTime τ (n - 1))) / τ)) * τ

/-- Definitional expansion of `discreteInnovSum`. -/
theorem discreteInnovSum_def (X : ℝ → ℝ) (θ : ℤ → ℝ) (τ : ℝ) (N : ℕ) :
    discreteInnovSum X θ τ N =
      ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        ((X (sampleTime τ (n + 1)) - 2 * X (sampleTime τ n) + X (sampleTime τ (n - 1))) / τ ^ 2 +
          (θ n / 2) * ((X (sampleTime τ (n + 1)) - X (sampleTime τ (n - 1))) / τ)) * τ := by
  rfl

/-- Shifted unbiased SGD step for the 1D linear OU problem (with corrected sign matching the
specialization of `shiftedSGDStep` to $f = 0, F(x, u) = [-u]$). -/
noncomputable def shiftedSGDStepOU (X : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℤ) (θ : ℝ) : ℝ :=
  θ - learningRate c₁ c₂ (sampleTime τ n) * velCenteredApprox X τ n *
    (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1) +
      θ * velCenteredApprox X τ (n + 2) * τ)

/-- Definitional expansion of `shiftedSGDStepOU`. -/
theorem shiftedSGDStepOU_def (X : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℤ) (θ : ℝ) :
    shiftedSGDStepOU X τ c₁ c₂ n θ =
      θ - learningRate c₁ c₂ (sampleTime τ n) * velCenteredApprox X τ n *
        (velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1) +
          θ * velCenteredApprox X τ (n + 2) * τ) := by
  rfl

/-- Normalized second-order velocity difference
$\tilde \Xi_n := \frac{1}{\sqrt{\sigma \tau}}(\tilde U_{n+1/2} - \tilde U_{n-1/2})$. -/
noncomputable def xiTilde (X : ℝ → ℝ) (σ τ : ℝ) (n : ℤ) : ℝ :=
  (1 / Real.sqrt (σ * τ)) * (velHalfApprox X τ n - velHalfApprox X τ (n - 1))

/-- Definitional expansion of `xiTilde`. -/
theorem xiTilde_def (X : ℝ → ℝ) (σ τ : ℝ) (n : ℤ) :
    xiTilde X σ τ n =
      (1 / Real.sqrt (σ * τ)) * (velHalfApprox X τ n - velHalfApprox X τ (n - 1)) := by
  rfl

/-- Rescaled partial-sum process $Z_t := 0$ for $t < \tau$ and
$Z_t := \sum_{k=1}^{\lfloor t/\tau \rfloor} \sqrt{\tau}\,\tilde\Xi_k$ for $t \ge \tau$. -/
noncomputable def rescaledInnovPartialSum (X : ℝ → ℝ) (σ τ t : ℝ) : ℝ :=
  if t < τ then 0
  else ∑ k ∈ Finset.Icc (1 : ℤ) ⌊t / τ⌋, Real.sqrt τ * xiTilde X σ τ k

/-- Definitional expansion of `rescaledInnovPartialSum`. -/
theorem rescaledInnovPartialSum_def (X : ℝ → ℝ) (σ τ t : ℝ) :
    rescaledInnovPartialSum X σ τ t =
      if t < τ then 0
      else ∑ k ∈ Finset.Icc (1 : ℤ) ⌊t / τ⌋, Real.sqrt τ * xiTilde X σ τ k := by
  rfl

/-- Diffusion constant estimator from quadratic variation of approximated velocities
$\sigma_N := \frac{3}{2\tau N} \sum_{n=1}^N \|\tilde U_{n+1/2} - \tilde U_{n-1/2}\|^2$. -/
noncomputable def diffusionEstimator {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (N : ℕ) : ℝ :=
  (3 / (2 * τ * (N : ℝ))) *
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖velHalfApprox X τ n - velHalfApprox X τ (n - 1)‖ ^ 2

/-- Definitional expansion of `diffusionEstimator`. -/
theorem diffusionEstimator_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (X : ℝ → E) (τ : ℝ) (N : ℕ) :
    diffusionEstimator X τ N =
      (3 / (2 * τ * (N : ℝ))) *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖velHalfApprox X τ n - velHalfApprox X τ (n - 1)‖ ^ 2 := by
  rfl

end Section2

/-! ### Section 3: Unbiased discrete-time SGD updates -/

section Section3

/-- General shifted discrete-time SGD update
$\theta_{n+1} = \theta_n + \alpha_{t_n} F(X_{t_n}, \tilde U_n)^\top \Delta I_{n+2}(\theta_n)$. -/
noncomputable def shiftedSGDStep {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) : EuclideanSpace ℝ (Fin d_θ) :=
  θ + learningRate c₁ c₂ (sampleTime τ n) •
    Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
      (innovationDiscrete f F X τ (n + 2) θ)

/-- Definitional expansion of `shiftedSGDStep`. -/
theorem shiftedSGDStep_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    shiftedSGDStep f F X τ c₁ c₂ n θ =
      θ + learningRate c₁ c₂ (sampleTime τ n) •
        Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
          (innovationDiscrete f F X τ (n + 2) θ) := by
  rfl

/-- Alternative shifted discrete-time SGD update evaluating the drift at $(X_{t_n}, \tilde U_n)$
while shifting the velocity difference to $\tilde U_{n+5/2} - \tilde U_{n+3/2}$. -/
noncomputable def shiftedSGDStepAlt {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) : EuclideanSpace ℝ (Fin d_θ) :=
  θ + learningRate c₁ c₂ (sampleTime τ n) •
    Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
      ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
        τ • (f (X (sampleTime τ n)) (velCenteredApprox X τ n) +
          Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ))

/-- Definitional expansion of `shiftedSGDStepAlt`. -/
theorem shiftedSGDStepAlt_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    shiftedSGDStepAlt f F X τ c₁ c₂ n θ =
      θ + learningRate c₁ c₂ (sampleTime τ n) •
        Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
          ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
            τ • (f (X (sampleTime τ n)) (velCenteredApprox X τ n) +
              Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)) := by
  rfl

end Section3

/-! ### Section 4: Unbiased Kalman filter -/

section Section4

/-- Unbiased Kalman gain
$K_n := \Sigma_n H_n^\top (H_n \Sigma_n H_n^\top + \frac{\sigma}{\tau} I_d)^{-1}$
where $H_n = F(X_{t_n}, \tilde U_n)$ (with dimensionally compatible transpose order). -/
noncomputable def unbiasedKalmanGain {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (σ τ : ℝ) : Matrix (Fin d_θ) (Fin d) ℝ :=
  ProbabilityTheory.kalmanFilterGain H ((σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) covMat

/-- Definitional expansion of `unbiasedKalmanGain`. -/
theorem unbiasedKalmanGain_def {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (σ τ : ℝ) :
    unbiasedKalmanGain H covMat σ τ =
      ProbabilityTheory.kalmanFilterGain H ((σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) covMat := by
  rfl

/-- Unbiased Kalman filter mean update
$m_{n+1} := m_n + K_n \frac{\Delta I_{n+2}(m_n)}{\tau}$. -/
noncomputable def unbiasedKalmanMeanStep {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (n : ℤ)
    (m : EuclideanSpace ℝ (Fin d_θ)) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ) :
    EuclideanSpace ℝ (Fin d_θ) :=
  m + Matrix.toEuclideanLin
    (unbiasedKalmanGain (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) covMat σ τ)
    ((1 / τ) • innovationDiscrete f F X τ (n + 2) m)

/-- Definitional expansion of `unbiasedKalmanMeanStep`. -/
theorem unbiasedKalmanMeanStep_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (n : ℤ)
    (m : EuclideanSpace ℝ (Fin d_θ)) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ) :
    unbiasedKalmanMeanStep f F X σ τ n m covMat =
      m + Matrix.toEuclideanLin
        (unbiasedKalmanGain (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) covMat σ τ)
        ((1 / τ) • innovationDiscrete f F X τ (n + 2) m) := by
  rfl

/-- Unbiased Kalman filter covariance update
$\Sigma_{n+1} := \Sigma_n - K_n H_n \Sigma_n = (I - K_n H_n)\Sigma_n$. -/
noncomputable def unbiasedKalmanCovStep {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (σ τ : ℝ) : Matrix (Fin d_θ) (Fin d_θ) ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov H ((σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) covMat

/-- Definitional expansion of `unbiasedKalmanCovStep`. -/
theorem unbiasedKalmanCovStep_def {d d_θ : ℕ}
    (H : Matrix (Fin d) (Fin d_θ) ℝ) (covMat : Matrix (Fin d_θ) (Fin d_θ) ℝ)
    (σ τ : ℝ) :
    unbiasedKalmanCovStep H covMat σ τ =
      ProbabilityTheory.kalmanMeasUpdateCov H
        ((σ / τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) covMat := by
  rfl

/-- Multi-step unbiased Kalman filter trajectory $(m_{1+k}, \Sigma_{1+k})$ initialized from
$(m_{\mathrm{prior}}, \Sigma_{\mathrm{prior}})$ at step $n = 1$. -/
noncomputable def unbiasedKalmanRun {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) (cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d_θ) × Matrix (Fin d_θ) (Fin d_θ) ℝ
  | 0 => (m_prior, cov_prior)
  | k + 1 =>
    let prev := unbiasedKalmanRun f F X σ τ m_prior cov_prior k
    let n : ℤ := (k : ℤ) + 1
    let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
    (unbiasedKalmanMeanStep f F X σ τ n prev.1 prev.2,
     unbiasedKalmanCovStep H prev.2 σ τ)

/-- Base case of `unbiasedKalmanRun`. -/
theorem unbiasedKalmanRun_zero {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) (cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ) :
    unbiasedKalmanRun f F X σ τ m_prior cov_prior 0 = (m_prior, cov_prior) := by
  rfl

/-- Step recurrence of `unbiasedKalmanRun`. -/
theorem unbiasedKalmanRun_succ {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ)
    (m_prior : EuclideanSpace ℝ (Fin d_θ)) (cov_prior : Matrix (Fin d_θ) (Fin d_θ) ℝ) (k : ℕ) :
    unbiasedKalmanRun f F X σ τ m_prior cov_prior (k + 1) =
      let prev := unbiasedKalmanRun f F X σ τ m_prior cov_prior k
      let n : ℤ := (k : ℤ) + 1
      let H := F (X (sampleTime τ n)) (velCenteredApprox X τ n)
      (unbiasedKalmanMeanStep f F X σ τ n prev.1 prev.2,
       unbiasedKalmanCovStep H prev.2 σ τ) := by
  rfl

end Section4

/-! ### Section 5 & Section 6: Nonlinear cubic-damping example and modified MLE -/

section Section5And6

/-- Drift function $f(x, u) = -x + u$ of the cubic-damping second-order SDE. -/
noncomputable def cubicDampingDrift (x u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  !₂[-x 0 + u 0]

/-- Definitional expansion of `cubicDampingDrift`. -/
theorem cubicDampingDrift_def (x u : EuclideanSpace ℝ (Fin 1)) :
    cubicDampingDrift x u = !₂[-x 0 + u 0] := by
  rfl

@[simp]
theorem cubicDampingDrift_apply (x u : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    cubicDampingDrift x u i = -x 0 + u 0 := by
  rw [Fin.eq_zero i, cubicDampingDrift]
  rfl

/-- Feature matrix $F(x, u) = [-u^3]$ of the cubic-damping second-order SDE. -/
def cubicDampingBasis (_x u : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![-(u 0 ^ 3)]

/-- Definitional expansion of `cubicDampingBasis`. -/
theorem cubicDampingBasis_def (x u : EuclideanSpace ℝ (Fin 1)) :
    cubicDampingBasis x u = !![-(u 0 ^ 3)] := by
  rfl

@[simp]
theorem cubicDampingBasis_apply (x u : EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    cubicDampingBasis x u i j = -(u 0 ^ 3) := by
  rw [Fin.eq_zero i, Fin.eq_zero j, cubicDampingBasis]
  rfl

/-- Corrected negative log-likelihood functional $\mathcal{L}(\theta, \sigma)$ for $N$
observations. -/
noncomputable def modifiedNegLogLik {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) : ℝ :=
  (1 / (2 * σ)) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        inner ℝ θ (Matrix.toEuclideanLin
          ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
            F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) -
    (1 / σ) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
          ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
            τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))) +
    (3 / (4 * τ * σ)) *
      (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
        ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2) +
    (((N : ℝ) - 3) / 2) * Real.log σ

/-- Definitional expansion of `modifiedNegLogLik`. -/
theorem modifiedNegLogLik_def {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (N : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ) :
    modifiedNegLogLik f F X τ N θ σ =
      (1 / (2 * σ)) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            inner ℝ θ (Matrix.toEuclideanLin
              ((F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ *
                F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) * τ) -
        (1 / σ) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            inner ℝ (Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ)
              ((velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)) -
                τ • f (X (sampleTime τ n)) (velCenteredApprox X τ n))) +
        (3 / (4 * τ * σ)) *
          (∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 3),
            ‖velHalfApprox X τ (n + 2) - velHalfApprox X τ (n + 1)‖ ^ 2) +
        (((N : ℝ) - 3) / 2) * Real.log σ := by
  rfl

end Section5And6

end Papers.arxiv_2406_14738
