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
public import Papers.arxiv_2403_18875.MarginalSemigroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Moment Differential Equations and Continuous-Time Markov Semigroup Expectations

This module formalizes Appendix A.2 (`\label{proof::Th3.1}`, `\label{eqC.1}`) of Bouzalmat,
de Saporta, and Manou-Abi (`arXiv:2403.18875v1`): the discrete generator difference operator
`eiyGeneratorOp`, its action on the six first- and second-order polynomial moment observables,
the continuous-time Markov semigroup expectation `eiyExpectation` (identified with the Bochner
integral against `eiyKernel`), and rigorous Kolmogorov moment differentiation on $[0, \infty)$
yielding the closed six-dimensional linear ODE system `SatisfiesEIMomentODEOn`.

## Main declarations

* `Papers.«arxiv-2403.18875».eiyGeneratorOp`: discrete infinitesimal generator difference operator
  acting on observables $\mathbb{N}^3 \to \mathbb{R}$, with rate-matrix expansions
  `sum_eiyRateMatrix_mul_eq_eiyGeneratorOp` and `tsum_eiyRateMatrix_mul_eq_eiyGeneratorOp`.
* `Papers.«arxiv-2403.18875».obsExposed`, `obsInfected`, `obsIsolated`, `obsExposedSq`,
  `obsExposedInfected`, `obsInfectedSq` and their generator actions `eiyGeneratorOp_obs*`.
* `Papers.«arxiv-2403.18875».SatisfiesEIMomentODE` and
  `Papers.«arxiv-2403.18875».SatisfiesEIMomentODEOn`: the six-dimensional linear ODE system on
  $\mathbb{R}$ and on $[0, \infty)$.
* `Papers.«arxiv-2403.18875».eiyExpectation`, `eiyExpectation_eq_integral`,
  `continuousOn_eiyExpectation`, `hasDerivWithinAt_eiyExpectation`, and
  `satisfiesEIMomentODEOn_eiyExpectation`: actual CTMC semigroup expectation, equivalence to the
  Bochner integral against `eiyKernel`, Kolmogorov moment evolution on $[0, \infty)$, and exact
  verification of the six-dimensional moment ODE system.

## Source correspondence

* `\label{proof::Th3.1}`, `\label{eqC.1}` (Appendix A.2, lines 584–613): `eiyGeneratorOp`,
  `eiyExpectation`, `hasDerivWithinAt_eiyExpectation`, `satisfiesEIMomentODEOn_eiyExpectation`.
-/

public section

namespace Papers.arxiv_2403_18875

open Filter MeasureTheory Topology intervalIntegral

/-! ### Appendix A.2: Discrete Generator Difference Operator and Polynomial Observables -/

/-- Discrete infinitesimal generator difference operator of the joint exposed-infected-isolated
Markov process $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$ acting on an observable
$f : \mathbb{N} \times \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ at state $s = (e, i, y)$. -/
def eiyGeneratorOp (lam mu alpha nu : ℝ) (f : ℕ × ℕ × ℕ → ℝ) (s : ℕ × ℕ × ℕ) : ℝ :=
  (lam * (s.2.1 : ℝ) + nu) * (f (s.1 + 1, s.2.1, s.2.2) - f s) +
    alpha * (s.1 : ℝ) * (f (s.1 - 1, s.2.1 + 1, s.2.2) - f s) +
    mu * (s.2.1 : ℝ) * (f (s.1, s.2.1 - 1, s.2.2 + 1) - f s)

theorem eiyGeneratorOp_def (lam mu alpha nu : ℝ) (f : ℕ × ℕ × ℕ → ℝ) (s : ℕ × ℕ × ℕ) :
    eiyGeneratorOp lam mu alpha nu f s =
      (lam * (s.2.1 : ℝ) + nu) * (f (s.1 + 1, s.2.1, s.2.2) - f s) +
        alpha * (s.1 : ℝ) * (f (s.1 - 1, s.2.1 + 1, s.2.2) - f s) +
        mu * (s.2.1 : ℝ) * (f (s.1, s.2.1 - 1, s.2.2 + 1) - f s) := by rfl

/-- Evaluation of `eiyGeneratorOp` at an explicit triple $(e, i, y) \in \mathbb{N}^3$. -/
theorem eiyGeneratorOp_apply (lam mu alpha nu : ℝ) (f : ℕ × ℕ × ℕ → ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu f (e, i, y) =
      (lam * (i : ℝ) + nu) * (f (e + 1, i, y) - f (e, i, y)) +
        alpha * (e : ℝ) * (f (e - 1, i + 1, y) - f (e, i, y)) +
        mu * (i : ℝ) * (f (e, i - 1, y + 1) - f (e, i, y)) := by rfl

/-- The finite sum $\sum_{s' \in \mathrm{eiyRateSupport}(s)} \tilde{Q}_{s, s'} f(s')$ equals
`eiyGeneratorOp lam mu alpha nu f s`. -/
theorem sum_eiyRateMatrix_mul_eq_eiyGeneratorOp (lam mu alpha nu : ℝ)
    (f : ℕ × ℕ × ℕ → ℝ) (s : ℕ × ℕ × ℕ) :
    ∑ s' ∈ eiyRateSupport s, eiyRateMatrix lam mu alpha nu s s' * f s' =
      eiyGeneratorOp lam mu alpha nu f s := by
  rcases s with ⟨_ | e, _ | i, y⟩ <;>
    rw [sum_eiyRateSupport, eiyRateMatrix_diag, eiyRateMatrix_expose, eiyGeneratorOp_apply]
  · have h1 : eiyRateMatrix lam mu alpha nu (0, 0, y) (0, 1, y) = 0 :=
      eiyRateMatrix_eq_zero_of_other _ _ _ _ 0 0 y _ (by simp) (by simp) (by simp) (by simp)
    have h2 : eiyRateMatrix lam mu alpha nu (0, 0, y) (0, 0, y + 1) = 0 :=
      eiyRateMatrix_eq_zero_of_other _ _ _ _ 0 0 y _ (by simp) (by simp) (by simp) (by simp)
    simp only [Nat.zero_sub, zero_add, h1, h2]; push_cast; ring
  · have h1 : eiyRateMatrix lam mu alpha nu (0, i + 1, y) (0, i + 2, y) = 0 :=
      eiyRateMatrix_eq_zero_of_other _ _ _ _ 0 (i + 1) y _ (by simp) (by simp) (by simp) (by simp)
    have h2 := eiyRateMatrix_isolate_succ lam mu alpha nu 0 i y
    simp only [Nat.zero_sub, Nat.add_sub_cancel, h1, h2]; push_cast; ring
  · have h1 := eiyRateMatrix_incubate_succ lam mu alpha nu e 0 y
    have h2 : eiyRateMatrix lam mu alpha nu (e + 1, 0, y) (e + 1, 0, y + 1) = 0 :=
      eiyRateMatrix_eq_zero_of_other _ _ _ _ (e + 1) 0 y _ (by simp) (by simp) (by simp) (by simp)
    simp only [Nat.zero_sub, Nat.add_sub_cancel, h1, h2]; push_cast; ring
  · have h1 := eiyRateMatrix_incubate_succ lam mu alpha nu e (i + 1) y
    have h2 := eiyRateMatrix_isolate_succ lam mu alpha nu (e + 1) i y
    simp only [Nat.add_sub_cancel, h1, h2]; push_cast; ring

/-- The infinite series $\sum_{s' \in \mathbb{N}^3} \tilde{Q}_{s, s'} f(s')$ equals
`eiyGeneratorOp lam mu alpha nu f s`. -/
theorem tsum_eiyRateMatrix_mul_eq_eiyGeneratorOp (lam mu alpha nu : ℝ)
    (f : ℕ × ℕ × ℕ → ℝ) (s : ℕ × ℕ × ℕ) :
    (∑' s' : ℕ × ℕ × ℕ, eiyRateMatrix lam mu alpha nu s s' * f s') =
      eiyGeneratorOp lam mu alpha nu f s := by
  rw [tsum_eq_sum (s := eiyRateSupport s), sum_eiyRateMatrix_mul_eq_eiyGeneratorOp]
  intro s' hs'
  rw [eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hs', zero_mul]

/-- The discrete generator difference operator `eiyGeneratorOp` vanishes on constant observables. -/
@[simp]
theorem eiyGeneratorOp_const (lam mu alpha nu c : ℝ) (s : ℕ × ℕ × ℕ) :
    eiyGeneratorOp lam mu alpha nu (fun _ ↦ c) s = 0 := by
  simp [eiyGeneratorOp_def]

/-- Exposed-count coordinate observable $f(e, i, y) = e$ on $\mathbb{N}^3$. -/
def obsExposed (s : ℕ × ℕ × ℕ) : ℝ := s.1
theorem obsExposed_def (s : ℕ × ℕ × ℕ) : obsExposed s = s.1 := by rfl
@[simp, grind =] theorem obsExposed_apply (e i y : ℕ) : obsExposed (e, i, y) = (e : ℝ) := by rfl

/-- Infected-count coordinate observable $f(e, i, y) = i$ on $\mathbb{N}^3$. -/
def obsInfected (s : ℕ × ℕ × ℕ) : ℝ := s.2.1
theorem obsInfected_def (s : ℕ × ℕ × ℕ) : obsInfected s = s.2.1 := by rfl
@[simp, grind =] theorem obsInfected_apply (e i y : ℕ) : obsInfected (e, i, y) = (i : ℝ) := by rfl

/-- Cumulative isolated-count coordinate observable $f(e, i, y) = y$ on $\mathbb{N}^3$. -/
def obsIsolated (s : ℕ × ℕ × ℕ) : ℝ := s.2.2
theorem obsIsolated_def (s : ℕ × ℕ × ℕ) : obsIsolated s = s.2.2 := by rfl
@[simp, grind =] theorem obsIsolated_apply (e i y : ℕ) : obsIsolated (e, i, y) = (y : ℝ) := by rfl

/-- Squared exposed-count observable $f(e, i, y) = e^2$ on $\mathbb{N}^3$. -/
def obsExposedSq (s : ℕ × ℕ × ℕ) : ℝ := (s.1 : ℝ) ^ 2
theorem obsExposedSq_def (s : ℕ × ℕ × ℕ) : obsExposedSq s = (s.1 : ℝ) ^ 2 := by rfl
@[simp, grind =]
theorem obsExposedSq_apply (e i y : ℕ) : obsExposedSq (e, i, y) = (e : ℝ) ^ 2 := by rfl

/-- Cross-product exposed-infected observable $f(e, i, y) = e i$ on $\mathbb{N}^3$. -/
def obsExposedInfected (s : ℕ × ℕ × ℕ) : ℝ := (s.1 : ℝ) * (s.2.1 : ℝ)
theorem obsExposedInfected_def (s : ℕ × ℕ × ℕ) :
    obsExposedInfected s = (s.1 : ℝ) * (s.2.1 : ℝ) := by rfl
@[simp, grind =]
theorem obsExposedInfected_apply (e i y : ℕ) :
    obsExposedInfected (e, i, y) = (e : ℝ) * (i : ℝ) := by rfl

/-- Squared infected-count observable $f(e, i, y) = i^2$ on $\mathbb{N}^3$. -/
def obsInfectedSq (s : ℕ × ℕ × ℕ) : ℝ := (s.2.1 : ℝ) ^ 2
theorem obsInfectedSq_def (s : ℕ × ℕ × ℕ) : obsInfectedSq s = (s.2.1 : ℝ) ^ 2 := by rfl
@[simp, grind =]
theorem obsInfectedSq_apply (e i y : ℕ) : obsInfectedSq (e, i, y) = (i : ℝ) ^ 2 := by rfl

/-- Generator action on $f(e, i, y) = e$: $(\tilde{Q} f)(e, i, y) = -\alpha e + \lambda i + \nu$. -/
@[simp, grind =]
theorem eiyGeneratorOp_obsExposed (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu obsExposed (e, i, y) =
      -alpha * (e : ℝ) + lam * (i : ℝ) + nu := by
  rcases e with _ | e <;> rcases i with _ | i <;> simp [eiyGeneratorOp_def] <;> ring

/-- Generator action on $f(e, i, y) = i$: $(\tilde{Q} f)(e, i, y) = \alpha e - \mu i$. -/
@[simp, grind =]
theorem eiyGeneratorOp_obsInfected (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu obsInfected (e, i, y) =
      alpha * (e : ℝ) - mu * (i : ℝ) := by
  rcases e with _ | e
  · rcases i with _ | i <;> simp [eiyGeneratorOp_def]
  · rcases i with _ | i <;> simp [eiyGeneratorOp_def]; ring

/-- Generator action on $f(e, i, y) = y$: $(\tilde{Q} f)(e, i, y) = \mu i$. -/
@[simp, grind =]
theorem eiyGeneratorOp_obsIsolated (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu obsIsolated (e, i, y) =
      mu * (i : ℝ) := by
  rcases e with _ | e <;> rcases i with _ | i <;> simp [eiyGeneratorOp_def]

/-- Generator action on $f(e, i, y) = e^2$. -/
@[simp, grind =]
theorem eiyGeneratorOp_obsExposedSq (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu obsExposedSq (e, i, y) =
      (2 * nu + alpha) * (e : ℝ) + lam * (i : ℝ) - 2 * alpha * ((e : ℝ) ^ 2) +
        2 * lam * ((e : ℝ) * (i : ℝ)) + nu := by
  rcases e with _ | e <;> rcases i with _ | i <;> simp [eiyGeneratorOp_def] <;> ring

/-- Generator action on $f(e, i, y) = e i$. -/
@[simp, grind =]
theorem eiyGeneratorOp_obsExposedInfected (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu obsExposedInfected (e, i, y) =
      -alpha * (e : ℝ) + nu * (i : ℝ) + alpha * ((e : ℝ) ^ 2) -
        (mu + alpha) * ((e : ℝ) * (i : ℝ)) + lam * ((i : ℝ) ^ 2) := by
  rcases e with _ | e <;> rcases i with _ | i <;> simp [eiyGeneratorOp_def] <;> ring

/-- Generator action on $f(e, i, y) = i^2$. -/
@[simp, grind =]
theorem eiyGeneratorOp_obsInfectedSq (lam mu alpha nu : ℝ) (e i y : ℕ) :
    eiyGeneratorOp lam mu alpha nu obsInfectedSq (e, i, y) =
      alpha * (e : ℝ) + mu * (i : ℝ) + 2 * alpha * ((e : ℝ) * (i : ℝ)) -
        2 * mu * ((i : ℝ) ^ 2) := by
  rcases e with _ | e <;> rcases i with _ | i <;> simp [eiyGeneratorOp_def] <;> ring

/-! ### Appendix A.2: Six-Dimensional Moment Differential Equation System -/

/-- Predicate stating that six real-valued moment trajectories satisfy the closed six-dimensional
linear ODE system for $(\mathbb{E}[E_t], \mathbb{E}[I_t], \mathbb{E}[Y_{(0,t]}],
\mathbb{E}[E_t^2], \mathbb{E}[E_t I_t], \mathbb{E}[I_t^2])$ for all $t \in \mathbb{R}$. -/
def SatisfiesEIMomentODE (lam mu alpha nu : ℝ)
    (mE mI mY mE2 mEI mI2 : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt mE (-alpha * mE t + lam * mI t + nu) t ∧
      HasDerivAt mI (alpha * mE t - mu * mI t) t ∧
      HasDerivAt mY (mu * mI t) t ∧
      HasDerivAt mE2
        ((2 * nu + alpha) * mE t + lam * mI t - 2 * alpha * mE2 t +
          2 * lam * mEI t + nu) t ∧
      HasDerivAt mEI
        (-alpha * mE t + nu * mI t + alpha * mE2 t - (mu + alpha) * mEI t +
          lam * mI2 t) t ∧
      HasDerivAt mI2
        (alpha * mE t + mu * mI t + 2 * alpha * mEI t - 2 * mu * mI2 t) t

@[simp, grind =]
theorem satisfiesEIMomentODE_iff (lam mu alpha nu : ℝ)
    (mE mI mY mE2 mEI mI2 : ℝ → ℝ) :
    SatisfiesEIMomentODE lam mu alpha nu mE mI mY mE2 mEI mI2 ↔
      ∀ t : ℝ,
        HasDerivAt mE (-alpha * mE t + lam * mI t + nu) t ∧
          HasDerivAt mI (alpha * mE t - mu * mI t) t ∧
          HasDerivAt mY (mu * mI t) t ∧
          HasDerivAt mE2
            ((2 * nu + alpha) * mE t + lam * mI t - 2 * alpha * mE2 t +
              2 * lam * mEI t + nu) t ∧
          HasDerivAt mEI
            (-alpha * mE t + nu * mI t + alpha * mE2 t - (mu + alpha) * mEI t +
              lam * mI2 t) t ∧
          HasDerivAt mI2
            (alpha * mE t + mu * mI t + 2 * alpha * mEI t - 2 * mu * mI2 t) t := by rfl

/-- Predicate stating that six real-valued moment trajectories satisfy the closed six-dimensional
linear ODE system on $[0, \infty)$ via `HasDerivWithinAt` on `Set.Ici 0`. -/
def SatisfiesEIMomentODEOn (lam mu alpha nu : ℝ)
    (mE mI mY mE2 mEI mI2 : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt mE (-alpha * mE t + lam * mI t + nu) (Set.Ici 0) t ∧
      HasDerivWithinAt mI (alpha * mE t - mu * mI t) (Set.Ici 0) t ∧
      HasDerivWithinAt mY (mu * mI t) (Set.Ici 0) t ∧
      HasDerivWithinAt mE2
        ((2 * nu + alpha) * mE t + lam * mI t - 2 * alpha * mE2 t +
          2 * lam * mEI t + nu) (Set.Ici 0) t ∧
      HasDerivWithinAt mEI
        (-alpha * mE t + nu * mI t + alpha * mE2 t - (mu + alpha) * mEI t +
          lam * mI2 t) (Set.Ici 0) t ∧
      HasDerivWithinAt mI2
        (alpha * mE t + mu * mI t + 2 * alpha * mEI t - 2 * mu * mI2 t) (Set.Ici 0) t

@[simp, grind =]
theorem satisfiesEIMomentODEOn_iff (lam mu alpha nu : ℝ)
    (mE mI mY mE2 mEI mI2 : ℝ → ℝ) :
    SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2 ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt mE (-alpha * mE t + lam * mI t + nu) (Set.Ici 0) t ∧
          HasDerivWithinAt mI (alpha * mE t - mu * mI t) (Set.Ici 0) t ∧
          HasDerivWithinAt mY (mu * mI t) (Set.Ici 0) t ∧
          HasDerivWithinAt mE2
            ((2 * nu + alpha) * mE t + lam * mI t - 2 * alpha * mE2 t +
              2 * lam * mEI t + nu) (Set.Ici 0) t ∧
          HasDerivWithinAt mEI
            (-alpha * mE t + nu * mI t + alpha * mE2 t - (mu + alpha) * mEI t +
              lam * mI2 t) (Set.Ici 0) t ∧
          HasDerivWithinAt mI2
            (alpha * mE t + mu * mI t + 2 * alpha * mEI t -
              2 * mu * mI2 t) (Set.Ici 0) t := by rfl

theorem SatisfiesEIMomentODE.toOn {lam mu alpha nu : ℝ} {mE mI mY mE2 mEI mI2 : ℝ → ℝ}
    (h : SatisfiesEIMomentODE lam mu alpha nu mE mI mY mE2 mEI mI2) :
    SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2 := fun t _ ↦
  let ⟨h1, h2, h3, h4, h5, h6⟩ := h t
  ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt, h3.hasDerivWithinAt,
    h4.hasDerivWithinAt, h5.hasDerivWithinAt, h6.hasDerivWithinAt⟩

private theorem eiyGeneratorOp_obs_linComb (lam mu alpha nu : ℝ) :
    (eiyGeneratorOp lam mu alpha nu obsExposed = fun r ↦ (-alpha) * obsExposed r +
      lam * obsInfected r + 0 * obsExposedSq r + 0 * obsExposedInfected r +
      0 * obsInfectedSq r + nu) ∧
    (eiyGeneratorOp lam mu alpha nu obsInfected = fun r ↦ alpha * obsExposed r +
      (-mu) * obsInfected r + 0 * obsExposedSq r + 0 * obsExposedInfected r +
      0 * obsInfectedSq r + 0) ∧
    (eiyGeneratorOp lam mu alpha nu obsIsolated = fun r ↦ 0 * obsExposed r +
      mu * obsInfected r + 0 * obsExposedSq r + 0 * obsExposedInfected r +
      0 * obsInfectedSq r + 0) ∧
    (eiyGeneratorOp lam mu alpha nu obsExposedSq = fun r ↦ (2 * nu + alpha) * obsExposed r +
      lam * obsInfected r + (-2 * alpha) * obsExposedSq r + (2 * lam) * obsExposedInfected r +
      0 * obsInfectedSq r + nu) ∧
    (eiyGeneratorOp lam mu alpha nu obsExposedInfected = fun r ↦ (-alpha) * obsExposed r +
      nu * obsInfected r + alpha * obsExposedSq r + (-(mu + alpha)) * obsExposedInfected r +
      lam * obsInfectedSq r + 0) ∧
    (eiyGeneratorOp lam mu alpha nu obsInfectedSq = fun r ↦ alpha * obsExposed r +
      mu * obsInfected r + 0 * obsExposedSq r + (2 * alpha) * obsExposedInfected r +
      (-2 * mu) * obsInfectedSq r + 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨e, i, y⟩; simp
  · ext ⟨e, i, y⟩; simp; ring
  · ext ⟨e, i, y⟩; simp
  · ext ⟨e, i, y⟩; simp; ring
  · ext ⟨e, i, y⟩; simp; ring
  · ext ⟨e, i, y⟩; simp; ring

/-- For any time-indexed linear expectation functional $E_t$ satisfying the Kolmogorov generator
evolution identity on $\mathbb{R}$, the six moment trajectories satisfy `SatisfiesEIMomentODE`. -/
theorem satisfiesEIMomentODE_of_expectation (lam mu alpha nu : ℝ)
    (E : ℝ → (ℕ × ℕ × ℕ → ℝ) → ℝ)
    (hderiv : ∀ (t : ℝ) (f : ℕ × ℕ × ℕ → ℝ),
      HasDerivAt (fun u ↦ E u f) (E t (eiyGeneratorOp lam mu alpha nu f)) t)
    (hlin : ∀ (t a b : ℝ) (f g : ℕ × ℕ × ℕ → ℝ),
      E t (fun s ↦ a * f s + b * g s) = a * E t f + b * E t g)
    (hconst : ∀ (t c : ℝ), E t (fun _ ↦ c) = c) :
    SatisfiesEIMomentODE lam mu alpha nu
      (fun t ↦ E t obsExposed) (fun t ↦ E t obsInfected) (fun t ↦ E t obsIsolated)
      (fun t ↦ E t obsExposedSq) (fun t ↦ E t obsExposedInfected)
      (fun t ↦ E t obsInfectedSq) := by
  intro t
  have hlc : ∀ aE aI aE2 aEI aI2 c : ℝ,
      E t (fun r ↦ aE * obsExposed r + aI * obsInfected r + aE2 * obsExposedSq r +
        aEI * obsExposedInfected r + aI2 * obsInfectedSq r + c) =
      aE * E t obsExposed + aI * E t obsInfected + aE2 * E t obsExposedSq +
        aEI * E t obsExposedInfected + aI2 * E t obsInfectedSq + c := by
    intro aE aI aE2 aEI aI2 c
    have hadd : ∀ f g, E t (fun r ↦ f r + g r) = E t f + E t g := fun f g ↦ by
      simpa using hlin t 1 1 f g
    have hsm : ∀ a f, E t (fun r ↦ a * f r) = a * E t f := fun a f ↦ by
      simpa using hlin t a 0 f (fun _ ↦ 0)
    rw [hadd, hadd, hadd, hadd, hadd, hsm, hsm, hsm, hsm, hsm, hconst]
  rcases eiyGeneratorOp_obs_linComb lam mu alpha nu with ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
  exact ⟨(hderiv t obsExposed).congr_deriv (by rw [hg1, hlc]; ring),
    (hderiv t obsInfected).congr_deriv (by rw [hg2, hlc]; ring),
    (hderiv t obsIsolated).congr_deriv (by rw [hg3, hlc]; ring),
    (hderiv t obsExposedSq).congr_deriv (by rw [hg4, hlc]; ring),
    (hderiv t obsExposedInfected).congr_deriv (by rw [hg5, hlc]; ring),
    (hderiv t obsInfectedSq).congr_deriv (by rw [hg6, hlc]; ring)⟩

/-! ### Continuous-Time Markov Semigroup Expectation and Kolmogorov Moment ODE -/

/-- Continuous-time Markov semigroup expectation
$\mathbb{E}_s[f(E_t, I_t, Y_{(0,t]})] = \sum_{s' \in \mathbb{N}^3} p_t(s, s') f(s')$
against the honest minimal transition probabilities `eiyTransitionProb`. -/
noncomputable def eiyExpectation (lam mu alpha nu : ℝ) (f : ℕ × ℕ × ℕ → ℝ)
    (t : ℝ) (s : ℕ × ℕ × ℕ) : ℝ :=
  ∑' s' : ℕ × ℕ × ℕ, eiyTransitionProb lam mu alpha nu t s s' * f s'

theorem eiyExpectation_def (lam mu alpha nu : ℝ) (f : ℕ × ℕ × ℕ → ℝ)
    (t : ℝ) (s : ℕ × ℕ × ℕ) :
    eiyExpectation lam mu alpha nu f t s =
      ∑' s' : ℕ × ℕ × ℕ, eiyTransitionProb lam mu alpha nu t s s' * f s' := by rfl

@[simp]
theorem eiyExpectation_zero (lam mu alpha nu : ℝ) (f : ℕ × ℕ × ℕ → ℝ) (s : ℕ × ℕ × ℕ) :
    eiyExpectation lam mu alpha nu f 0 s = f s := by
  rw [eiyExpectation_def, tsum_eq_single s]
  · simp [eiyTransitionProb_zero]
  · intro s' hs'; simp [eiyTransitionProb_zero, hs']

/-- Summability of $s' \mapsto p_t(s, s') |f(s')|$ whenever $|f(s')| \le C W_k(s')$. -/
theorem summable_eiyTransitionProb_mul_abs_of_le_weight {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * |f s'|) :=
  Summable.of_nonneg_of_le (fun s' ↦ mul_nonneg
    (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s') (abs_nonneg _))
    (fun s' ↦ by
      have := mul_le_mul_of_nonneg_left (hf s')
        (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s')
      linarith)
    ((summable_eiyTransitionProb_mul_weight hlam hmu halpha hnu k ht s).mul_left C)

/-- Summability of $s' \mapsto p_t(s, s') f(s')$ whenever $|f(s')| \le C W_k(s')$. -/
theorem summable_eiyTransitionProb_mul_of_le_weight {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * f s') :=
  (summable_eiyTransitionProb_mul_abs_of_le_weight hlam hmu halpha hnu hf ht s).of_norm_bounded
    fun s' ↦ by rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s')]

/-- Identification of `eiyExpectation` with the Bochner integral against the canonical Markov
kernel `eiyKernel`. -/
theorem eiyExpectation_eq_integral {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {f : ℕ × ℕ × ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ)
    (hsum : Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * |f s'|)) :
    eiyExpectation lam mu alpha nu f t s =
      ∫ s', f s' ∂(eiyKernel lam mu alpha nu t s) := by
  rw [eiyKernel_apply_of_nonneg lam mu alpha nu ht s]
  have hint_each : ∀ s' : ℕ × ℕ × ℕ, Integrable f
      (ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t s s') • Measure.dirac s') := fun s' ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hnorm_eq : (fun s' : ℕ × ℕ × ℕ ↦ ∫ x, ‖f x‖ ∂(ENNReal.ofReal
      (eiyTransitionProb lam mu alpha nu t s s') • Measure.dirac s')) =
      fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * |f s'| := by
    ext s'
    rw [MeasureTheory.integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s'),
      Real.norm_eq_abs]
  rw [integral_sum_measure (integrable_sum_measure hint_each (by rw [hnorm_eq]; exact hsum)),
    eiyExpectation_def]
  refine tsum_congr fun s' ↦ ?_
  rw [MeasureTheory.integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s')]

theorem eiyExpectation_const {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    eiyExpectation lam mu alpha nu (fun _ ↦ c) t s = c := by
  rw [eiyExpectation_def, tsum_mul_right,
    tsum_eiyTransitionProb_eq_one hlam hmu halpha hnu ht s, one_mul]

private theorem continuousOn_finset_sum_o {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t : ℝ ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) S)
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum_o {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun v ↦ ∑ i ∈ s, f i v) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_o {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ v in a..b, ∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum_o s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem hasDerivWithinAt_primitive_Ici_o {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v) (g t) (Set.Ici 0) t := by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hg 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · exact (intervalIntegral.integral_hasDerivAt_right hint
      ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t htpos)
      (hg.continuousAt (Ici_mem_nhds htpos))).hasDerivWithinAt

private theorem eiyWeight_le_of_notMem_box {B : ℕ} {s' : ℕ × ℕ × ℕ}
    (hs' : s' ∉ eiyStateBox B) (k : ℕ) :
    ((B + 1 : ℕ) : ℝ) * eiyWeight k s' ≤ eiyWeight (k + 1) s' := by
  have hgt : B + 1 ≤ 1 + eiyTotal s' := by
    by_contra hlt; exact hs' (mem_eiyStateBox_of_total_le (by omega))
  rw [eiyWeight_def, eiyWeight_def, pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) (pow_nonneg (Nat.cast_nonneg _) k)

private theorem eiyExitRate_le_weight {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (r : ℕ × ℕ × ℕ) :
    eiyExitRate lam mu alpha nu r ≤ (lam + mu + alpha + nu) * eiyWeight 1 r := by
  rcases r with ⟨e, i, y⟩
  rw [eiyExitRate_apply, eiyWeight_def, pow_one, eiyTotal_apply]
  have he : (e : ℝ) ≤ ((1 + (e + i + y) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : e ≤ 1 + (e + i + y))
  have hi : (i : ℝ) ≤ ((1 + (e + i + y) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : i ≤ 1 + (e + i + y))
  have h1 : (1 : ℝ) ≤ ((1 + (e + i + y) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 1 + (e + i + y))
  nlinarith

private theorem eiyWeight_le_of_eiyRateMatrix_ne_zero {lam mu alpha nu : ℝ}
    {r s' : ℕ × ℕ × ℕ} (h : eiyRateMatrix lam mu alpha nu r s' ≠ 0) (k : ℕ) :
    eiyWeight k s' ≤ (2 : ℝ) ^ k * eiyWeight k r := by
  rcases r with ⟨e, i, y⟩; rcases s' with ⟨e', i', y'⟩
  have htot := (total_le_of_eiyRateMatrix_ne_zero h).2
  have hle : ((1 + eiyTotal (e', i', y') : ℕ) : ℝ) ≤ 2 * ((1 + eiyTotal (e, i, y) : ℕ) : ℝ) := by
    exact_mod_cast (by simp only [eiyTotal_apply]; omega :
      1 + eiyTotal (e', i', y') ≤ 2 * (1 + eiyTotal (e, i, y)))
  rw [eiyWeight_def, eiyWeight_def, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle k

private theorem sum_abs_eiyRateMatrix_mul_le {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (hC : 0 ≤ C) {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    (r : ℕ × ℕ × ℕ) :
    ∑ s' ∈ eiyRateSupport r, |eiyRateMatrix lam mu alpha nu r s'| * |f s'| ≤
      (2 ^ (k + 1) * C * (lam + mu + alpha + nu)) * eiyWeight (k + 1) r := by
  have hsum_abs : ∑ s' ∈ eiyRateSupport r, |eiyRateMatrix lam mu alpha nu r s'| =
      2 * eiyExitRate lam mu alpha nu r := by
    have hr : r ∈ eiyRateSupport r := by simp [mem_eiyRateSupport]
    rw [← Finset.add_sum_erase _ _ hr, eiyRateMatrix_self, abs_neg,
      abs_of_nonneg (eiyExitRate_nonneg hlam hmu halpha hnu r)]
    have hoff : ∑ s' ∈ (eiyRateSupport r).erase r, |eiyRateMatrix lam mu alpha nu r s'| =
        eiyExitRate lam mu alpha nu r := by
      rw [← sum_eiyOffRate_eiyRateSupport lam mu alpha nu r, ← Finset.add_sum_erase _ _ hr,
        eiyOffRate_self, zero_add]
      refine Finset.sum_congr rfl fun s' hs' ↦ ?_
      have hne : s' ≠ r := Finset.ne_of_mem_erase hs'
      rw [eiyOffRate_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        abs_of_nonneg (eiyRateMatrix_offDiag_nonneg hlam hmu halpha hnu hne.symm)]
    linarith
  have hterm : ∑ s' ∈ eiyRateSupport r, |eiyRateMatrix lam mu alpha nu r s'| * |f s'| ≤
      (2 * eiyExitRate lam mu alpha nu r) * (C * (2 : ℝ) ^ k * eiyWeight k r) := by
    rw [← hsum_abs, Finset.sum_mul]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    by_cases hq : eiyRateMatrix lam mu alpha nu r s' = 0
    · simp [hq]
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left (eiyWeight_le_of_eiyRateMatrix_ne_zero hq k) hC
      linarith [hf s']
  have h1 := eiyExitRate_le_weight hlam hmu halpha hnu r
  have h2 : 0 ≤ C * (2 : ℝ) ^ k * eiyWeight k r := by have := eiyWeight_pos k r; positivity
  have h3 : (2 * ((lam + mu + alpha + nu) * eiyWeight 1 r)) *
      (C * (2 : ℝ) ^ k * eiyWeight k r) =
      (2 ^ (k + 1) * C * (lam + mu + alpha + nu)) * eiyWeight (k + 1) r := by
    rw [eiyWeight_def, eiyWeight_def, eiyWeight_def, pow_one, pow_succ', pow_succ']; ring
  nlinarith

private theorem abs_eiyGeneratorOp_le {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (hC : 0 ≤ C) {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    (r : ℕ × ℕ × ℕ) :
    |eiyGeneratorOp lam mu alpha nu f r| ≤
      (2 ^ (k + 1) * C * (lam + mu + alpha + nu)) * eiyWeight (k + 1) r := by
  rw [← sum_eiyRateMatrix_mul_eq_eiyGeneratorOp]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simp_rw [abs_mul]; exact sum_abs_eiyRateMatrix_mul_le hlam hmu halpha hnu hC hf r)

/-- Continuity of $t \mapsto \mathbb{E}_s[f(E_t, I_t, Y_{(0,t]})]$ on $[0, \infty)$ for every
polynomial-growth observable $f$. -/
theorem continuousOn_eiyExpectation {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (hC : 0 ≤ C) {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    (s : ℕ × ℕ × ℕ) :
    ContinuousOn (fun t : ℝ ↦ eiyExpectation lam mu alpha nu f t s) (Set.Ici 0) := by
  have hIcc : ∀ T : ℝ, 0 ≤ T →
      ContinuousOn (fun t : ℝ ↦ eiyExpectation lam mu alpha nu f t s) (Set.Icc 0 T) := by
    intro T hT
    set F : ℕ → ℝ → ℝ := fun B t ↦
      ∑ s' ∈ eiyStateBox B, eiyTransitionProb lam mu alpha nu t s s' * f s'
    have hunif : TendstoUniformlyOn F (fun t ↦ eiyExpectation lam mu alpha nu f t s)
        atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      set M := C * (Real.exp (eiyWeightGrowth (k + 1) lam nu * T) * eiyWeight (k + 1) s)
      obtain ⟨B₀, hB₀⟩ := exists_nat_gt (M / ε)
      refine Filter.eventually_atTop.mpr ⟨B₀, fun B hB t ht ↦ ?_⟩
      have hB_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
      have hsum := summable_eiyTransitionProb_mul_of_le_weight hlam hmu halpha hnu hf ht.1 s
      have hsum_abs := summable_eiyTransitionProb_mul_abs_of_le_weight hlam hmu halpha hnu hf ht.1 s
      have hsub : eiyExpectation lam mu alpha nu f t s - F B t = ∑' s',
          if s' ∈ eiyStateBox B then 0 else eiyTransitionProb lam mu alpha nu t s s' * f s' := by
        have hfin : F B t = ∑' s',
            if s' ∈ eiyStateBox B then eiyTransitionProb lam mu alpha nu t s s' * f s' else 0 := by
          rw [tsum_eq_sum (s := eiyStateBox B)]
          · exact Finset.sum_congr rfl fun s' hs' ↦ by simp [hs']
          · intro s' hs'; simp [hs']
        rw [eiyExpectation_def, hfin, ← hsum.tsum_sub (summable_of_ne_finset_zero
          (s := eiyStateBox B) fun s' hs' ↦ by simp [hs'])]
        refine tsum_congr fun s' ↦ by split_ifs <;> ring
      have hnn : ∀ s', 0 ≤ eiyTransitionProb lam mu alpha nu t s s' * |f s'| := fun s' ↦
        mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht.1 s s') (abs_nonneg _)
      have htail_abs : Summable (fun s' ↦ if s' ∈ eiyStateBox B then 0
          else eiyTransitionProb lam mu alpha nu t s s' * |f s'|) :=
        hsum_abs.of_nonneg_of_le (fun s' ↦ by split_ifs <;> [exact le_rfl; exact hnn s'])
          (fun s' ↦ by split_ifs <;> [exact hnn s'; exact le_rfl])
      have htail : Summable (fun s' ↦ if s' ∈ eiyStateBox B then 0
          else eiyTransitionProb lam mu alpha nu t s s' * f s') :=
        htail_abs.of_norm_bounded fun s' ↦ by
          split_ifs
          · simp
          · rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht.1 s s')]
      have h1 : |∑' s', if s' ∈ eiyStateBox B then 0
          else eiyTransitionProb lam mu alpha nu t s s' * f s'| ≤
          (C / ((B + 1 : ℕ) : ℝ)) *
            ∑' s', eiyTransitionProb lam mu alpha nu t s s' * eiyWeight (k + 1) s' := by
        refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
        rw [← tsum_mul_left]
        refine htail.norm.tsum_le_tsum (fun s' ↦ ?_)
          ((summable_eiyTransitionProb_mul_weight hlam hmu halpha hnu (k + 1) ht.1 s).mul_left _)
        have hp := eiyTransitionProb_nonneg hlam hmu halpha hnu ht.1 s s'
        have hW := (eiyWeight_pos (k + 1) s').le
        split_ifs with hs'
        · rw [norm_zero]; positivity
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
          have hstep : |f s'| ≤ C / ((B + 1 : ℕ) : ℝ) * eiyWeight (k + 1) s' := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hB_pos]
            have := mul_le_mul_of_nonneg_left (eiyWeight_le_of_notMem_box hs' k) hC
            have := mul_le_mul_of_nonneg_right (hf s') hB_pos.le
            linarith
          have := mul_le_mul_of_nonneg_left hstep hp; linarith
      have hexp : Real.exp (eiyWeightGrowth (k + 1) lam nu * t) ≤
          Real.exp (eiyWeightGrowth (k + 1) lam nu * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
          (eiyWeightGrowth_nonneg (k + 1) hlam hnu))
      have h2 := mul_le_mul_of_nonneg_left
        ((tsum_eiyTransitionProb_mul_weight_le hlam hmu halpha hnu (k + 1) ht.1 s).trans
          (mul_le_mul_of_nonneg_right hexp (eiyWeight_pos (k + 1) s).le))
        (div_nonneg hC hB_pos.le)
      have hlt : M / ((B + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ hB_pos]
        have hB1 : (B₀ : ℝ) < ((B + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hB)
        have hMe : M < (B₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hB₀
        nlinarith
      rw [Real.dist_eq, hsub]
      have hM_eq : C / ((B + 1 : ℕ) : ℝ) *
          (Real.exp (eiyWeightGrowth (k + 1) lam nu * T) * eiyWeight (k + 1) s) =
          M / ((B + 1 : ℕ) : ℝ) := by dsimp only [M]; ring
      linarith
    exact hunif.continuousOn (Eventually.of_forall fun B ↦
      (continuousOn_finset_sum_o (eiyStateBox B) fun s' _ ↦
        (continuousOn_eiyTransitionProb hlam hmu halpha hnu s s').mul continuousOn_const).mono
        Set.Icc_subset_Ici_self).frequently
  intro t (ht : 0 ≤ t)
  have hsub : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun x ⟨hx1, (hx2 : 0 ≤ x)⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hIcc (t + 1) (by linarith) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hsub

private theorem tendsto_sum_eiyStateBox {g : ℕ × ℕ × ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun B : ℕ ↦ ∑ s' ∈ eiyStateBox B, g s') atTop (𝓝 (∑' s', g s')) := by
  have h := hg.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at h
  refine h.comp (tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup eiyTotal, fun B hB s' hs' ↦ ?_⟩)
  exact mem_eiyStateBox_of_total_le ((Finset.le_sup (f := eiyTotal) hs').trans hB)

private theorem eiyExpectation_integral_eq {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (hC : 0 ≤ C) {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    eiyExpectation lam mu alpha nu f t s - f s =
      ∫ v in (0 : ℝ)..t, eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) v s := by
  set F : ℕ → ℝ → ℝ := fun B v ↦ ∑ s' ∈ eiyStateBox B, (∑ r ∈ eiyInSupport s',
    eiyTransitionProb lam mu alpha nu v s r * eiyRateMatrix lam mu alpha nu r s') * f s'
  have hbox_eq : ∀ B : ℕ, eiyTotal s ≤ B →
      (∑ s' ∈ eiyStateBox B, eiyTransitionProb lam mu alpha nu t s s' * f s') - f s =
        ∫ v in (0 : ℝ)..t, F B v := by
    intro B hB
    have hint_each : ∀ s' : ℕ × ℕ × ℕ, IntervalIntegrable (fun v ↦ (∑ r ∈ eiyInSupport s',
          eiyTransitionProb lam mu alpha nu v s r * eiyRateMatrix lam mu alpha nu r s') * f s')
        volume 0 t := fun s' ↦
      (((continuousOn_finset_sum_o (eiyInSupport s') fun r _ ↦
        (continuousOn_eiyTransitionProb hlam hmu halpha hnu s r).mul continuousOn_const).mul
        continuousOn_const).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hftc : ∀ s', eiyTransitionProb lam mu alpha nu t s s' * f s' -
          eiyTransitionProb lam mu alpha nu 0 s s' * f s' = ∫ v in (0 : ℝ)..t,
          (∑ r ∈ eiyInSupport s', eiyTransitionProb lam mu alpha nu v s r *
            eiyRateMatrix lam mu alpha nu r s') * f s' := fun s' ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (((continuousOn_eiyTransitionProb hlam hmu halpha hnu s s').mul continuousOn_const).mono
          Set.Icc_subset_Ici_self)
        (fun v hv ↦ (hasDerivAt_eiyTransitionProb_forward hlam hmu halpha hnu hv.1 s s').mul_const
          (f s')) (hint_each s')).symm
    have hfs : ∑ s' ∈ eiyStateBox B, eiyTransitionProb lam mu alpha nu 0 s s' * f s' = f s := by
      rw [Finset.sum_eq_single s]
      · simp [eiyTransitionProb_zero]
      · intro s' _ hs'; simp [eiyTransitionProb_zero, hs']
      · intro hs; exact (hs (mem_eiyStateBox_of_total_le hB)).elim
    rw [← hfs, ← Finset.sum_sub_distrib]; simp_rw [hftc]
    exact (intervalIntegral_finset_sum_o (eiyStateBox B) fun s' _ ↦ hint_each s').symm
  set C₁ := 2 ^ (k + 1) * C * (lam + mu + alpha + nu)
  have hC₁ : 0 ≤ C₁ := by positivity
  set K := C₁ * (Real.exp (eiyWeightGrowth (k + 1) lam nu * t) * eiyWeight (k + 1) s)
  have hF_swap_eq : ∀ (B : ℕ) (v : ℝ), F B v = ∑ r ∈ eiyStateBox (B + 1),
      eiyTransitionProb lam mu alpha nu v s r *
        ∑ s' ∈ eiyStateBox B, eiyRateMatrix lam mu alpha nu r s' * f s' := by
    intro B v
    have h1 : ∀ s' ∈ eiyStateBox B, (∑ r ∈ eiyInSupport s',
        eiyTransitionProb lam mu alpha nu v s r * eiyRateMatrix lam mu alpha nu r s') * f s' =
        ∑ r ∈ eiyStateBox (B + 1), eiyTransitionProb lam mu alpha nu v s r *
          (eiyRateMatrix lam mu alpha nu r s' * f s') := by
      intro s' hs'; rw [Finset.sum_mul]
      have hsub_in : eiyInSupport s' ⊆ eiyStateBox (B + 1) := by
        intro r hr; rcases s' with ⟨e', i', y'⟩
        simp only [eiyStateBox_def, Finset.mem_product, Finset.mem_range] at hs' ⊢
        rw [mem_eiyInSupport] at hr; rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      rw [Finset.sum_subset hsub_in (fun r _ hr ↦ by
        rw [eiyRateMatrix_eq_zero_of_notMem_eiyInSupport lam mu alpha nu hr, mul_zero, zero_mul])]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    dsimp only [F]; rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
  have hbox_row_le : ∀ (B : ℕ) (r : ℕ × ℕ × ℕ),
      |∑ s' ∈ eiyStateBox B, eiyRateMatrix lam mu alpha nu r s' * f s'| ≤
        C₁ * eiyWeight (k + 1) r := by
    intro B r
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]
    have h1 : ∑ s' ∈ eiyStateBox B, |eiyRateMatrix lam mu alpha nu r s'| * |f s'| =
        ∑ s' ∈ (eiyStateBox B) ∩ eiyRateSupport r,
          |eiyRateMatrix lam mu alpha nu r s'| * |f s'| := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun s' hs' hnot ↦ ?_
      rw [eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu
        (fun h ↦ hnot (Finset.mem_inter.mpr ⟨hs', h⟩)), abs_zero, zero_mul]
    rw [h1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      (sum_abs_eiyRateMatrix_mul_le hlam hmu halpha hnu hC hf r)
  have hF_bound : ∀ B : ℕ, ∀ v ∈ Set.Ioc (0 : ℝ) t, ‖F B v‖ ≤ K := by
    intro B v hv; rw [Real.norm_eq_abs, hF_swap_eq]
    have h1 : |∑ r ∈ eiyStateBox (B + 1), eiyTransitionProb lam mu alpha nu v s r *
          ∑ s' ∈ eiyStateBox B, eiyRateMatrix lam mu alpha nu r s' * f s'| ≤
        C₁ * ∑' r, eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r := by
      have ha : |∑ r ∈ eiyStateBox (B + 1), eiyTransitionProb lam mu alpha nu v s r *
            ∑ s' ∈ eiyStateBox B, eiyRateMatrix lam mu alpha nu r s' * f s'| ≤
          C₁ * ∑ r ∈ eiyStateBox (B + 1),
            eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r)]
        have := mul_le_mul_of_nonneg_left (hbox_row_le B r)
          (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r); linarith
      exact ha.trans (mul_le_mul_of_nonneg_left ((summable_eiyTransitionProb_mul_weight
        hlam hmu halpha hnu (k + 1) hv.1.le s).sum_le_tsum _ fun r _ ↦
        mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r)
          (eiyWeight_pos (k + 1) r).le) hC₁)
    have hexp : Real.exp (eiyWeightGrowth (k + 1) lam nu * v) ≤
        Real.exp (eiyWeightGrowth (k + 1) lam nu * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 (eiyWeightGrowth_nonneg (k + 1) hlam hnu))
    exact h1.trans (mul_le_mul_of_nonneg_left ((tsum_eiyTransitionProb_mul_weight_le
      hlam hmu halpha hnu (k + 1) hv.1.le s).trans
      (mul_le_mul_of_nonneg_right hexp (eiyWeight_pos (k + 1) s).le)) hC₁)
  have hF_lim : ∀ v ∈ Set.Ioc (0 : ℝ) t, Tendsto (fun B ↦ F B v) atTop
      (𝓝 (eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) v s)) := by
    intro v hv
    have hsum_Qf := summable_eiyTransitionProb_mul_of_le_weight hlam hmu halpha hnu
      (abs_eiyGeneratorOp_le hlam hmu halpha hnu hC hf) hv.1.le s
    have hsum_W := (summable_eiyTransitionProb_mul_weight hlam hmu halpha hnu (k + 1) hv.1.le
      s).mul_left C₁
    have hmain := (tendsto_sum_eiyStateBox hsum_Qf).comp (tendsto_sub_atTop_nat 1)
    have htail : Tendsto (fun B : ℕ ↦
        (∑' r, C₁ * (eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r)) -
          ∑ r ∈ eiyStateBox (B - 1),
            C₁ * (eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r)) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x :=
        ∑' r, C₁ * (eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r))).sub
        ((tendsto_sum_eiyStateBox hsum_W).comp (tendsto_sub_atTop_nat 1))
      simpa only [sub_self, Function.comp_def] using h0
    have hdiff_le : ∀ B : ℕ, 1 ≤ B →
        |F B v - ∑ r ∈ eiyStateBox (B - 1),
          eiyTransitionProb lam mu alpha nu v s r * eiyGeneratorOp lam mu alpha nu f r| ≤
        (∑' r, C₁ * (eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r)) -
          ∑ r ∈ eiyStateBox (B - 1),
            C₁ * (eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r) := by
      intro B hB
      have hsub_box : eiyStateBox (B - 1) ⊆ eiyStateBox (B + 1) := by
        intro ⟨e, i, y⟩ hr
        simp only [eiyStateBox_def, Finset.mem_product, Finset.mem_range] at hr ⊢; omega
      have hinner_sum : ∑ r ∈ eiyStateBox (B - 1), eiyTransitionProb lam mu alpha nu v s r *
            ∑ s' ∈ eiyStateBox B, eiyRateMatrix lam mu alpha nu r s' * f s' =
          ∑ r ∈ eiyStateBox (B - 1), eiyTransitionProb lam mu alpha nu v s r *
            eiyGeneratorOp lam mu alpha nu f r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_; congr 1
        rw [← sum_eiyRateMatrix_mul_eq_eiyGeneratorOp]
        have hsup : eiyRateSupport r ⊆ eiyStateBox B := by
          intro s' hs'; rcases r with ⟨e, i, y⟩
          simp only [eiyStateBox_def, Finset.mem_product, Finset.mem_range] at hr ⊢
          rw [mem_eiyRateSupport] at hs'
          rcases hs' with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        exact (Finset.sum_subset hsup fun s' _ hs' ↦ by
          rw [eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hs', zero_mul]).symm
      rw [hF_swap_eq, ← Finset.sum_sdiff hsub_box, hinner_sum, add_sub_cancel_right]
      have habs : |∑ r ∈ eiyStateBox (B + 1) \ eiyStateBox (B - 1),
            eiyTransitionProb lam mu alpha nu v s r *
              ∑ s' ∈ eiyStateBox B, eiyRateMatrix lam mu alpha nu r s' * f s'| ≤
          ∑ r ∈ eiyStateBox (B + 1) \ eiyStateBox (B - 1),
            C₁ * (eiyTransitionProb lam mu alpha nu v s r * eiyWeight (k + 1) r) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r)]
        have := mul_le_mul_of_nonneg_left (hbox_row_le B r)
          (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r); linarith
      have htot := hsum_W.sum_le_tsum (eiyStateBox (B + 1)) fun r _ ↦ mul_nonneg hC₁
        (mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r)
          (eiyWeight_pos (k + 1) r).le)
      rw [← Finset.sum_sdiff hsub_box] at htot; linarith
    have hdiff_tend : Tendsto (fun B : ℕ ↦ F B v - ∑ r ∈ eiyStateBox (B - 1),
        eiyTransitionProb lam mu alpha nu v s r * eiyGeneratorOp lam mu alpha nu f r)
        atTop (𝓝 0) :=
      squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun B hB ↦ hdiff_le B hB⟩) htail
    rw [eiyExpectation_def]
    simpa only [add_zero, add_sub_cancel, Function.comp_def] using hmain.add hdiff_tend
  have hint_tend : Tendsto (fun B ↦ ∫ v in (0 : ℝ)..t, F B v) atTop
      (𝓝 (∫ v in (0 : ℝ)..t,
        eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) v s)) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun B ↦ ((continuousOn_finset_sum_o (eiyStateBox B) fun s' _ ↦
        (continuousOn_finset_sum_o (eiyInSupport s') fun r _ ↦
          (continuousOn_eiyTransitionProb hlam hmu halpha hnu s r).mul continuousOn_const).mul
          continuousOn_const).mono fun _ (hv : _ ∈ Set.Ioc 0 t) ↦ hv.1.le).aestronglyMeasurable
        measurableSet_Ioc) (integrable_const K)
      (fun B ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hF_bound B)))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hF_lim))
  have hlhs_tend := (tendsto_sum_eiyStateBox (summable_eiyTransitionProb_mul_of_le_weight
    hlam hmu halpha hnu hf ht s)).sub_const (f s)
  exact tendsto_nhds_unique hlhs_tend
    (hint_tend.congr' (Filter.eventually_atTop.mpr ⟨eiyTotal s, fun B hB ↦ (hbox_eq B hB).symm⟩))

/-- Kolmogorov moment evolution identity on $[0, \infty)$: for every polynomial-growth observable
$f$, the CTMC expectation $t \mapsto \mathbb{E}_s[f(E_t, I_t, Y_{(0,t]})]$ is differentiable on
$[0, \infty)$ with derivative $\mathbb{E}_s[(\tilde{Q} f)(E_t, I_t, Y_{(0,t]})]$. -/
theorem hasDerivWithinAt_eiyExpectation {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (hC : 0 ≤ C) {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    HasDerivWithinAt (fun u : ℝ ↦ eiyExpectation lam mu alpha nu f u s)
      (eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) t s) (Set.Ici 0) t := by
  have hcont := continuousOn_eiyExpectation hlam hmu halpha hnu (by positivity)
    (abs_eiyGeneratorOp_le hlam hmu halpha hnu hC hf) s
  have hprim := (hasDerivWithinAt_primitive_Ici_o hcont ht).add_const (f s)
  have hcongr : Set.EqOn (fun u : ℝ ↦ eiyExpectation lam mu alpha nu f u s)
      (fun u : ℝ ↦ (∫ v in (0 : ℝ)..u,
        eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) v s) + f s)
      (Set.Ici 0) := fun u hu ↦ by
    linarith [eiyExpectation_integral_eq hlam hmu halpha hnu hC hf hu s]
  exact hprim.congr hcongr (hcongr ht)

theorem hasDerivAt_eiyExpectation {lam mu alpha nu C : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (hC : 0 ≤ C) {k : ℕ} {f : ℕ × ℕ × ℕ → ℝ} (hf : ∀ s', |f s'| ≤ C * eiyWeight k s')
    {t : ℝ} (ht : 0 < t) (s : ℕ × ℕ × ℕ) :
    HasDerivAt (fun u : ℝ ↦ eiyExpectation lam mu alpha nu f u s)
      (eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) t s) t :=
  (hasDerivWithinAt_eiyExpectation hlam hmu halpha hnu hC hf ht.le s).hasDerivAt (Ici_mem_nhds ht)

private theorem obs_le_eiyWeight2 (s' : ℕ × ℕ × ℕ) :
    |obsExposed s'| ≤ 1 * eiyWeight 2 s' ∧ |obsInfected s'| ≤ 1 * eiyWeight 2 s' ∧
      |obsIsolated s'| ≤ 1 * eiyWeight 2 s' ∧ |obsExposedSq s'| ≤ 1 * eiyWeight 2 s' ∧
      |obsExposedInfected s'| ≤ 1 * eiyWeight 2 s' ∧ |obsInfectedSq s'| ≤ 1 * eiyWeight 2 s' := by
  rcases s' with ⟨e, i, y⟩
  have hle : ∀ n : ℕ, n ≤ 1 + (e + i + y) → (n : ℝ) ≤ ((1 + (e + i + y) : ℕ) : ℝ) :=
    fun n hn ↦ by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ ((1 + (e + i + y) : ℕ) : ℝ) := by simpa using hle 1 (by omega)
  have he := hle e (by omega)
  have hi := hle i (by omega); have hy := hle y (by omega)
  rw [show 1 * eiyWeight 2 (e, i, y) = ((1 + (e + i + y) : ℕ) : ℝ) ^ 2 by
    simp [eiyWeight_def, eiyTotal_apply]]
  simp only [obsExposed_apply, obsInfected_apply, obsIsolated_apply, obsExposedSq_apply,
    obsExposedInfected_apply, obsInfectedSq_apply, Nat.abs_cast, abs_pow, abs_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem eiyExpectation_linComb6 {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) (aE aI aE2 aEI aI2 c : ℝ) :
    eiyExpectation lam mu alpha nu (fun r ↦ aE * obsExposed r + aI * obsInfected r +
        aE2 * obsExposedSq r + aEI * obsExposedInfected r + aI2 * obsInfectedSq r + c) t s =
      aE * eiyExpectation lam mu alpha nu obsExposed t s +
        aI * eiyExpectation lam mu alpha nu obsInfected t s +
        aE2 * eiyExpectation lam mu alpha nu obsExposedSq t s +
        aEI * eiyExpectation lam mu alpha nu obsExposedInfected t s +
        aI2 * eiyExpectation lam mu alpha nu obsInfectedSq t s + c := by
  have sm : ∀ {f : ℕ × ℕ × ℕ → ℝ}, (∀ r, |f r| ≤ 1 * eiyWeight 2 r) → ∀ a : ℝ,
      Summable (fun r ↦ a * (eiyTransitionProb lam mu alpha nu t s r * f r)) := fun hf a ↦
    (summable_eiyTransitionProb_mul_of_le_weight (C := 1) (k := 2) hlam hmu halpha hnu hf ht
      s).mul_left a
  have sE := sm (fun r ↦ (obs_le_eiyWeight2 r).1) aE
  have sI := sm (fun r ↦ (obs_le_eiyWeight2 r).2.1) aI
  have sE2 := sm (fun r ↦ (obs_le_eiyWeight2 r).2.2.2.1) aE2
  have sEI := sm (fun r ↦ (obs_le_eiyWeight2 r).2.2.2.2.1) aEI
  have sI2 := sm (fun r ↦ (obs_le_eiyWeight2 r).2.2.2.2.2) aI2
  have sC := (summable_eiyTransitionProb hlam hmu halpha hnu ht s).mul_right c
  rw [eiyExpectation_def, show (fun r ↦ eiyTransitionProb lam mu alpha nu t s r *
      (aE * obsExposed r + aI * obsInfected r + aE2 * obsExposedSq r +
        aEI * obsExposedInfected r + aI2 * obsInfectedSq r + c)) =
    fun r ↦ (((((aE * (eiyTransitionProb lam mu alpha nu t s r * obsExposed r) +
        aI * (eiyTransitionProb lam mu alpha nu t s r * obsInfected r)) +
        aE2 * (eiyTransitionProb lam mu alpha nu t s r * obsExposedSq r)) +
        aEI * (eiyTransitionProb lam mu alpha nu t s r * obsExposedInfected r)) +
        aI2 * (eiyTransitionProb lam mu alpha nu t s r * obsInfectedSq r)) +
        eiyTransitionProb lam mu alpha nu t s r * c) from by ext r; ring,
    ((((sE.add sI).add sE2).add sEI).add sI2).tsum_add sC,
    (((sE.add sI).add sE2).add sEI).tsum_add sI2, ((sE.add sI).add sE2).tsum_add sEI,
    (sE.add sI).tsum_add sE2, sE.tsum_add sI, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_mul_left, tsum_mul_right,
    tsum_eiyTransitionProb_eq_one hlam hmu halpha hnu ht s, one_mul]
  rfl

/-- **Appendix A.2 (`\label{eqC.1}`) on the genuine CTMC**: for all non-negative parameters
$(\lambda, \mu, \alpha, \nu)$ and any initial state $s \in \mathbb{N}^3$, the six actual
continuous-time Markov semigroup expectations `eiyExpectation` satisfy
`SatisfiesEIMomentODEOn`. -/
theorem satisfiesEIMomentODEOn_eiyExpectation {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (s : ℕ × ℕ × ℕ) :
    SatisfiesEIMomentODEOn lam mu alpha nu
      (fun t ↦ eiyExpectation lam mu alpha nu obsExposed t s)
      (fun t ↦ eiyExpectation lam mu alpha nu obsInfected t s)
      (fun t ↦ eiyExpectation lam mu alpha nu obsIsolated t s)
      (fun t ↦ eiyExpectation lam mu alpha nu obsExposedSq t s)
      (fun t ↦ eiyExpectation lam mu alpha nu obsExposedInfected t s)
      (fun t ↦ eiyExpectation lam mu alpha nu obsInfectedSq t s) := by
  intro t ht
  have hlc := eiyExpectation_linComb6 hlam hmu halpha hnu ht s
  have hd : ∀ {f : ℕ × ℕ × ℕ → ℝ}, (∀ r, |f r| ≤ 1 * eiyWeight 2 r) →
      HasDerivWithinAt (fun u ↦ eiyExpectation lam mu alpha nu f u s)
        (eiyExpectation lam mu alpha nu (eiyGeneratorOp lam mu alpha nu f) t s) (Set.Ici 0) t :=
    fun hf ↦ hasDerivWithinAt_eiyExpectation (C := 1) (k := 2) hlam hmu halpha hnu zero_le_one
      hf ht s
  rcases eiyGeneratorOp_obs_linComb lam mu alpha nu with ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
  exact ⟨(hd fun r ↦ (obs_le_eiyWeight2 r).1).congr_deriv (by rw [hg1, hlc]; ring),
    (hd fun r ↦ (obs_le_eiyWeight2 r).2.1).congr_deriv (by rw [hg2, hlc]; ring),
    (hd fun r ↦ (obs_le_eiyWeight2 r).2.2.1).congr_deriv (by rw [hg3, hlc]; ring),
    (hd fun r ↦ (obs_le_eiyWeight2 r).2.2.2.1).congr_deriv (by rw [hg4, hlc]; ring),
    (hd fun r ↦ (obs_le_eiyWeight2 r).2.2.2.2.1).congr_deriv (by rw [hg5, hlc]; ring),
    (hd fun r ↦ (obs_le_eiyWeight2 r).2.2.2.2.2).congr_deriv (by rw [hg6, hlc]; ring)⟩

end Papers.arxiv_2403_18875

end
