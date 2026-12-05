module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Continuous-Time MDPs, Persistent Policies, Ellipticity, and Return Distributions

This module formalizes the foundational setting of continuous-time distributional reinforcement
learning from Section 2 and Appendix A of Wiltzer, Bellemare, Meger, Shafto, and Jhaveri,
*Action Gaps and Advantages in Continuous-Time Distributional Reinforcement Learning*
(`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Continuous-time MDPs, policies, and policy-averaged coefficients**: `ContinuousTimeMDP`,
   `IsFiniteHorizonMDP`, `IsPolicy`, `actionDiffCov`, `avgDrift`, `avgDiffCov`, `avgDiffusion`.
2. **Persistent policies and `(h, a)`-persistent modifications**: `IsPersistentPolicy`,
   `persistentMod`, evaluations on/off `[t, t + h)`, idempotence, and policy preservation.
3. **Itô regularity, uniform ellipticity, and TV-Lipschitz policies**: `IsActionItoRegular`,
   `IsAveragedItoRegular`, `HasBoundedCoefficients`, `IsUniformlyElliptic`, `HasTVLipschitzPolicy`,
   Kantorovich duality against `MeasureTheory.tvDist`, and `isAveragedItoRegular_of_elliptic`.
4. **Action-dependent reward and naive state-action kernel counterexamples**:
   `map_signActionReward_uniformBoolPolicy_ne_dirac_zero` and
   `naiveStateActionTransition_chapmanKolmogorov_ne`.
5. **Discounted trajectory returns, value functions, return laws, action gaps, and advantages**:
   `trajectoryReturn`, `valueFn`, `actionValueFn`, `returnDist`, `actionReturnDist`, `actionGap`,
   `rescaledAdvantage`, and `actionGap_rescaledAdvantage`.

## Main declarations

* `Papers.«arxiv-2410.11022».ContinuousTimeMDP`, `Papers.«arxiv-2410.11022».IsFiniteHorizonMDP`,
  `Papers.«arxiv-2410.11022».IsPolicy`, `Papers.«arxiv-2410.11022».actionDiffCov`,
  `Papers.«arxiv-2410.11022».avgDrift`, `Papers.«arxiv-2410.11022».avgDiffCov`,
  `Papers.«arxiv-2410.11022».avgDiffusion`, `Papers.«arxiv-2410.11022».IsPersistentPolicy`,
  `Papers.«arxiv-2410.11022».persistentMod`, `Papers.«arxiv-2410.11022».IsActionItoRegular`,
  `Papers.«arxiv-2410.11022».IsAveragedItoRegular`,
  `Papers.«arxiv-2410.11022».HasBoundedCoefficients`,
  `Papers.«arxiv-2410.11022».IsUniformlyElliptic`, `Papers.«arxiv-2410.11022».HasTVLipschitzPolicy`,
  `Papers.«arxiv-2410.11022».isAveragedItoRegular_of_elliptic`,
  `Papers.«arxiv-2410.11022».map_signActionReward_uniformBoolPolicy_ne_dirac_zero`,
  `Papers.«arxiv-2410.11022».naiveStateActionTransition_chapmanKolmogorov_ne`,
  `Papers.«arxiv-2410.11022».trajectoryReturn`, `Papers.«arxiv-2410.11022».valueFn`,
  `Papers.«arxiv-2410.11022».actionValueFn`, `Papers.«arxiv-2410.11022».returnDist`,
  `Papers.«arxiv-2410.11022».actionReturnDist`, `Papers.«arxiv-2410.11022».actionGap`,
  `Papers.«arxiv-2410.11022».rescaledAdvantage`,
  `Papers.«arxiv-2410.11022».actionGap_rescaledAdvantage`.

## Source correspondence

* `sections/background.tex`: Section 2.1–2.2 (`\label{s:mdps}`,
  `\label{eq:ito:averaged}`, `\label{def:persistent-policy}`, `\label{a:ito:action}`,
  `\label{a:ito:averaged}`, `\label{s:valuefnsandreturns}`, `\label{eq:randretx}`,
  `\label{eq:randretxa:h}`, `\label{eq:advantage}`).
* `sections/appendix/controlled-processes.tex`: Appendix A.2–A.3
  (`\label{s:averagecoeffassumption}`, `\label{a:ito:bounded}`, `\label{a:ito:ellipticity}`,
  `\label{eq:ito:ellipticity}`, `\label{a:ito:tv}`, `\label{prop:lipschitz-coeffs:ellipticity}`,
  `\label{ss:cts-time,exp-ret}`, `\label{eq:action-conditioned-reward:rpi:fail}`,
  `\label{ss:diss-time,rand-ret}`).

## Formalization notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal Topology InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Continuous-Time MDPs, Policies, and Policy-Averaged Coefficients -/

section ContinuousTimeMDP

variable {n : ℕ} {A : Type*}

/-- A continuous-time Markov Decision Process (MDP) on state space `EuclideanSpace ℝ (Fin n)` and
action space `A`. -/
structure ContinuousTimeMDP (n : ℕ) (A : Type*) [MeasurableSpace A] where
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Exponential discount factor `γ ∈ (0, 1]`. -/
  discount : ℝ
  /-- Action-conditioned drift vector field `b(t, x, a)`. -/
  drift : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)
  /-- Action-conditioned diffusion matrix field `σ(t, x, a)`. -/
  diffusion : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ
  /-- Action-independent running reward rate `r(t, x)`. -/
  reward : ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Terminal reward function `f(x)` at time `T`. -/
  terminalReward : EuclideanSpace ℝ (Fin n) → ℝ

/-- Finite-horizon discounted MDP parameter conditions: `0 < T` and `γ ∈ (0, 1]`. -/
def IsFiniteHorizonMDP [MeasurableSpace A] (M : ContinuousTimeMDP n A) : Prop :=
  0 < M.horizon ∧ 0 < M.discount ∧ M.discount ≤ 1

/-- Definitional expansion of `IsFiniteHorizonMDP`. -/
theorem isFiniteHorizonMDP_def [MeasurableSpace A] (M : ContinuousTimeMDP n A) :
    IsFiniteHorizonMDP M = (0 < M.horizon ∧ 0 < M.discount ∧ M.discount ≤ 1) := by rfl

/-- Logical equivalence unfolding `IsFiniteHorizonMDP`. -/
@[simp, grind =] theorem isFiniteHorizonMDP_iff [MeasurableSpace A] {M : ContinuousTimeMDP n A} :
    IsFiniteHorizonMDP M ↔ 0 < M.horizon ∧ 0 < M.discount ∧ M.discount ≤ 1 := Iff.rfl

/-- A Markov policy `π` assigns a probability measure over `A` to every `(t, x)`. -/
def IsPolicy [MeasurableSpace A] (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) : Prop :=
  ∀ t x, IsProbabilityMeasure (π t x)

/-- Definitional expansion of `IsPolicy`. -/
theorem isPolicy_def [MeasurableSpace A] (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) :
    IsPolicy π = (∀ t x, IsProbabilityMeasure (π t x)) := by rfl

/-- Logical equivalence unfolding `IsPolicy`. -/
@[simp, grind =] theorem isPolicy_iff [MeasurableSpace A]
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} :
    IsPolicy π ↔ ∀ t x, IsProbabilityMeasure (π t x) := Iff.rfl

/-- Any constant Dirac policy `(t, x) ↦ Measure.dirac a` is a valid policy. -/
theorem isPolicy_dirac [MeasurableSpace A] (a : A) :
    IsPolicy (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n)) ↦ Measure.dirac a) :=
  fun _ _ ↦ inferInstance

/-- Instantaneous diffusion covariance matrix `(σ σᵀ)(t, x, a) = σ(t, x, a) σ(t, x, a)ᵀ`. -/
def actionDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : Matrix (Fin n) (Fin n) ℝ :=
  σ t x a * (σ t x a)ᵀ

/-- Definitional expansion of `actionDiffCov`. -/
theorem actionDiffCov_def (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    actionDiffCov σ t x a = σ t x a * (σ t x a)ᵀ := by rfl

/-- Pointwise entry expansion of `actionDiffCov`. -/
@[simp, grind =] theorem actionDiffCov_apply
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) (i j : Fin n) :
    actionDiffCov σ t x a i j = ∑ k : Fin n, σ t x a i k * σ t x a j k := by
  simp [actionDiffCov, Matrix.mul_apply]

/-- `actionDiffCov σ t x a` is invariant under matrix transposition. -/
@[simp, grind =] theorem transpose_actionDiffCov
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    (actionDiffCov σ t x a)ᵀ = actionDiffCov σ t x a := by
  simp [actionDiffCov, Matrix.transpose_mul]

/-- `actionDiffCov σ t x a` is symmetric. -/
theorem isSymm_actionDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : (actionDiffCov σ t x a).IsSymm :=
  transpose_actionDiffCov σ t x a

/-- `actionDiffCov σ t x a` is positive semidefinite for all `(t, x, a)`. -/
theorem posSemidef_actionDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : (actionDiffCov σ t x a).PosSemidef := by
  simpa only [actionDiffCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (σ t x a)

/-- The `L2Operator` norm of `actionDiffCov σ t x a` equals `‖σ t x a‖ ^ 2`. -/
theorem norm_actionDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    ‖actionDiffCov σ t x a‖ = ‖σ t x a‖ ^ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (σ t x a)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← sq] at h
  exact h

/-- The norm of `actionDiffCov σ t x a` is bounded by `‖σ t x a‖ ^ 2`. -/
theorem norm_actionDiffCov_le (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    ‖actionDiffCov σ t x a‖ ≤ ‖σ t x a‖ ^ 2 := (norm_actionDiffCov σ t x a).le

private lemma inner_toEuclideanLin_transpose_left (M : Matrix (Fin n) (Fin n) ℝ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M w⟫_ℝ = ⟪Matrix.toEuclideanLin Mᵀ u, w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of `actionDiffCov σ t x a`: `⟪v, (σ σᵀ)(t, x, a) v⟫ = ‖σ(t, x, a)ᵀ v‖ ^ 2`. -/
theorem inner_actionDiffCov_eq_norm_sq
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ =
      ‖Matrix.toEuclideanLin (σ t x a)ᵀ v‖ ^ 2 := by
  have h1 : Matrix.toEuclideanLin (actionDiffCov σ t x a) v =
      Matrix.toEuclideanLin (σ t x a) (Matrix.toEuclideanLin (σ t x a)ᵀ v) := by
    simp [actionDiffCov, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [h1, inner_toEuclideanLin_transpose_left, real_inner_self_eq_norm_sq]

/-- The quadratic form `⟪v, (σ σᵀ)(t, x, a) v⟫` is always nonnegative. -/
theorem inner_actionDiffCov_nonneg
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ := by
  rw [inner_actionDiffCov_eq_norm_sq]; exact sq_nonneg _

variable [MeasurableSpace A]

/-- Policy-averaged drift vector field `b^π(t, x) = ∫ a, b(t, x, a) ∂π(· | t, x)`. -/
noncomputable def avgDrift (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := ∫ a, b t x a ∂(π t x)

/-- Definitional expansion of `avgDrift`. -/
theorem avgDrift_def (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDrift b π t x = ∫ a, b t x a ∂(π t x) := by rfl

/-- Policy-averaged diffusion covariance `Σ^π(t, x) = ∫ a, (σ σᵀ)(t, x, a) ∂π(· | t, x)`. -/
noncomputable def avgDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ a, actionDiffCov σ t x a ∂(π t x)

/-- Definitional expansion of `avgDiffCov`. -/
theorem avgDiffCov_def (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDiffCov σ π t x = ∫ a, actionDiffCov σ t x a ∂(π t x) := by rfl

/-- Policy-averaged diffusion matrix `σ^π(t, x) = (∫ a, (σ σᵀ)(t, x, a) ∂π(· | t, x))^{1/2}`
via the continuous functional calculus square root `CFC.sqrt`. -/
noncomputable def avgDiffusion (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (avgDiffCov σ π t x)

/-- Definitional expansion of `avgDiffusion`. -/
theorem avgDiffusion_def (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDiffusion σ π t x = CFC.sqrt (avgDiffCov σ π t x) := by rfl

/-- Under a Dirac policy concentrated at `a`, `avgDrift` evaluates to `b t x a`. -/
theorem avgDrift_dirac [MeasurableSingletonClass A]
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (a : A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDrift b (fun _ _ ↦ Measure.dirac a) t x = b t x a := by rw [avgDrift_def, integral_dirac]

/-- Under a Dirac policy concentrated at `a`, `avgDiffCov` evaluates to `actionDiffCov σ t x a`. -/
theorem avgDiffCov_dirac [MeasurableSingletonClass A]
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (a : A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDiffCov σ (fun _ _ ↦ Measure.dirac a) t x = actionDiffCov σ t x a := by
  rw [avgDiffCov_def, integral_dirac]

/-- Under a Dirac policy concentrated at `a`, `avgDiffusion` evaluates to
`CFC.sqrt (actionDiffCov σ t x a)`. -/
theorem avgDiffusion_dirac [MeasurableSingletonClass A]
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (a : A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDiffusion σ (fun _ _ ↦ Measure.dirac a) t x = CFC.sqrt (actionDiffCov σ t x a) := by
  rw [avgDiffusion_def, avgDiffCov_dirac]

private noncomputable def transposeL2LI (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose M

/-- `avgDiffCov σ π t x` is invariant under matrix transposition. -/
@[simp, grind =] theorem transpose_avgDiffCov
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffCov σ π t x)ᵀ = avgDiffCov σ π t x := by
  change transposeL2LI n (avgDiffCov σ π t x) = avgDiffCov σ π t x
  rw [avgDiffCov_def, ← (transposeL2LI n).integral_comp_comm]
  exact integral_congr_ae (.of_forall fun a ↦ transpose_actionDiffCov σ t x a)

/-- `avgDiffCov σ π t x` is always symmetric. -/
theorem isSymm_avgDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffCov σ π t x).IsSymm := transpose_avgDiffCov σ π t x

private noncomputable def quadFormLM (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun M := ⟪v, Matrix.toEuclideanLin M v⟫_ℝ
  map_add' M₁ M₂ := by simp [map_add, inner_add_right]
  map_smul' c M := by simp [map_smul, inner_smul_right]

/-- When `actionDiffCov σ t x` is integrable under `π t x`, the quadratic form of
`avgDiffCov σ π t x` is the integral of the quadratic forms of `actionDiffCov σ t x a`. -/
theorem inner_avgDiffCov_eq_integral
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x v : EuclideanSpace ℝ (Fin n))
    (hint : Integrable (actionDiffCov σ t x) (π t x)) :
    ⟪v, Matrix.toEuclideanLin (avgDiffCov σ π t x) v⟫_ℝ =
      ∫ a, ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ ∂(π t x) := by
  have hcomm := (quadFormLM v).toContinuousLinearMap.integral_comp_comm hint
  simpa only [LinearMap.coe_toContinuousLinearMap', quadFormLM, LinearMap.coe_mk,
    AddHom.coe_mk, avgDiffCov_def] using hcomm.symm

/-- `avgDiffCov σ π t x` is unconditionally positive semidefinite for all `σ, π, t, x`. -/
theorem posSemidef_avgDiffCov (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffCov σ π t x).PosSemidef := by
  by_cases hint : Integrable (actionDiffCov σ t x) (π t x)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_avgDiffCov σ π t x, fun w ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
    have hquad : star w ⬝ᵥ (avgDiffCov σ π t x *ᵥ w) =
        ⟪v, Matrix.toEuclideanLin (avgDiffCov σ π t x) v⟫_ℝ := by
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct_comm]
    rw [hquad, inner_avgDiffCov_eq_integral σ π t x v hint]
    exact integral_nonneg fun a ↦ inner_actionDiffCov_nonneg σ t x a v
  · rw [avgDiffCov_def, integral_undef hint]; exact Matrix.PosSemidef.zero

/-- `avgDiffusion σ π t x` is always positive semidefinite. -/
theorem posSemidef_avgDiffusion (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffusion σ π t x).PosSemidef := (CFC.sqrt_nonneg (avgDiffCov σ π t x)).posSemidef

/-- `avgDiffusion σ π t x` is always symmetric. -/
theorem isSymm_avgDiffusion (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffusion σ π t x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_avgDiffusion σ π t x).isHermitian

/-- `avgDiffusion σ π t x` is invariant under matrix transposition. -/
@[simp, grind =] theorem transpose_avgDiffusion
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffusion σ π t x)ᵀ = avgDiffusion σ π t x := isSymm_avgDiffusion σ π t x

/-- The square of `avgDiffusion σ π t x` recovers `avgDiffCov σ π t x`. -/
@[simp, grind =] theorem avgDiffusion_mul_self
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDiffusion σ π t x * avgDiffusion σ π t x = avgDiffCov σ π t x :=
  CFC.sqrt_mul_sqrt_self (avgDiffCov σ π t x) (posSemidef_avgDiffCov σ π t x).nonneg

/-- `(avgDiffusion σ π t x)ᵀ * avgDiffusion σ π t x = avgDiffCov σ π t x`. -/
theorem transpose_avgDiffusion_mul_self
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (avgDiffusion σ π t x)ᵀ * avgDiffusion σ π t x = avgDiffCov σ π t x := by
  rw [transpose_avgDiffusion, avgDiffusion_mul_self]

/-- `avgDiffusion σ π t x * (avgDiffusion σ π t x)ᵀ = avgDiffCov σ π t x`. -/
theorem avgDiffusion_mul_transpose_self
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgDiffusion σ π t x * (avgDiffusion σ π t x)ᵀ = avgDiffCov σ π t x := by
  rw [transpose_avgDiffusion, avgDiffusion_mul_self]

/-- The squared `L2Operator` norm of `avgDiffusion σ π t x` equals `‖avgDiffCov σ π t x‖`. -/
theorem norm_avgDiffusion_sq_eq_norm_avgDiffCov
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖avgDiffusion σ π t x‖ ^ 2 = ‖avgDiffCov σ π t x‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (avgDiffusion σ π t x)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_avgDiffusion_mul_self, ← sq] at h
  exact h.symm

end ContinuousTimeMDP

/-! ### 2. Persistent Policies and `(h, a)`-Persistent Modifications -/

section PersistentPolicies

variable {n : ℕ} {A : Type*} [MeasurableSpace A]

/-- A policy `π` is `(h, a)`-persistent at time `t` if `π(· | s, y) = δ_a` on `[t, t + h)`. -/
def IsPersistentPolicy (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) : Prop := ∀ s ∈ Set.Ico t (t + h), ∀ y, π s y = Measure.dirac a

/-- Definitional expansion of `IsPersistentPolicy`. -/
theorem isPersistentPolicy_def (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) :
    IsPersistentPolicy π h a t = (∀ s ∈ Set.Ico t (t + h), ∀ y, π s y = Measure.dirac a) := by rfl

/-- Logical equivalence unfolding `IsPersistentPolicy`. -/
@[simp, grind =] theorem isPersistentPolicy_iff {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A}
    {h : ℝ} {a : A} {t : ℝ} :
    IsPersistentPolicy π h a t ↔ ∀ s ∈ Set.Ico t (t + h), ∀ y, π s y = Measure.dirac a := Iff.rfl

/-- The `(h, a)`-persistent modification `π|_{h, a, t}` of a policy `π` at time `t`. -/
noncomputable def persistentMod (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Measure A :=
  if s ∈ Set.Ico t (t + h) then Measure.dirac a else π s y

/-- Definitional expansion of `persistentMod`. -/
theorem persistentMod_def (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    persistentMod π h a t s y =
      if s ∈ Set.Ico t (t + h) then Measure.dirac a else π s y := by rfl

/-- Pointwise evaluation of `persistentMod`. -/
@[simp, grind =] theorem persistentMod_apply (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    persistentMod π h a t s y =
      if s ∈ Set.Ico t (t + h) then Measure.dirac a else π s y := by rfl

/-- On `[t, t + h)`, `persistentMod π h a t` equals `Measure.dirac a`. -/
theorem persistentMod_of_mem_Ico (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    persistentMod π h a t s y = Measure.dirac a := by rw [persistentMod_def]; split_ifs; rfl

/-- Outside `[t, t + h)`, `persistentMod π h a t` agrees with `π`. -/
theorem persistentMod_of_notMem_Ico (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    persistentMod π h a t s y = π s y := by rw [persistentMod_def]; split_ifs; rfl

/-- The `(h, a)`-persistent modification `persistentMod π h a t` is `(h, a)`-persistent at `t`. -/
theorem isPersistentPolicy_persistentMod (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) : IsPersistentPolicy (persistentMod π h a t) h a t :=
  fun _ hs y ↦ persistentMod_of_mem_Ico π a hs y

/-- If `π` is already `(h, a)`-persistent at `t`, then `persistentMod π h a t = π`. -/
theorem persistentMod_eq_self_of_isPersistentPolicy
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {h : ℝ} {a : A} {t : ℝ}
    (hπ : IsPersistentPolicy π h a t) : persistentMod π h a t = π := by
  ext s y; by_cases hs : s ∈ Set.Ico t (t + h)
  · rw [persistentMod_of_mem_Ico π a hs y, hπ s hs y]
  · rw [persistentMod_of_notMem_Ico π a hs y]

/-- `persistentMod` is idempotent for the same `(h, a, t)`. -/
@[simp, grind =] theorem persistentMod_idem (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    (h : ℝ) (a : A) (t : ℝ) :
    persistentMod (persistentMod π h a t) h a t = persistentMod π h a t :=
  persistentMod_eq_self_of_isPersistentPolicy (isPersistentPolicy_persistentMod π h a t)

/-- If `π` is a valid policy, so is `persistentMod π h a t`. -/
theorem IsPolicy.persistentMod {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A}
    (hπ : IsPolicy π) (h : ℝ) (a : A) (t : ℝ) : IsPolicy (persistentMod π h a t) := by
  intro s y; by_cases hs : s ∈ Set.Ico t (t + h)
  · rw [persistentMod_of_mem_Ico π a hs y]; infer_instance
  · rw [persistentMod_of_notMem_Ico π a hs y]; exact hπ s y

/-- On `[t, t + h)`, the policy-averaged drift under `persistentMod π h a t` equals `b s y a`. -/
theorem avgDrift_persistentMod_of_mem_Ico [MeasurableSingletonClass A]
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    avgDrift b (persistentMod π h a t) s y = b s y a := by
  rw [avgDrift_def, persistentMod_of_mem_Ico π a hs y, integral_dirac]

/-- Outside `[t, t + h)`, `avgDrift` under `persistentMod π h a t` equals `avgDrift b π s y`. -/
theorem avgDrift_persistentMod_of_notMem_Ico
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    avgDrift b (persistentMod π h a t) s y = avgDrift b π s y := by
  rw [avgDrift_def, avgDrift_def, persistentMod_of_notMem_Ico π a hs y]

/-- On `[t, t + h)`, `avgDiffCov` under `persistentMod π h a t` equals `actionDiffCov σ s y a`. -/
theorem avgDiffCov_persistentMod_of_mem_Ico [MeasurableSingletonClass A]
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    avgDiffCov σ (persistentMod π h a t) s y = actionDiffCov σ s y a := by
  rw [avgDiffCov_def, persistentMod_of_mem_Ico π a hs y, integral_dirac]

/-- Outside `[t, t + h)`, `avgDiffCov` under `persistentMod π h a t` equals `avgDiffCov σ π s y`. -/
theorem avgDiffCov_persistentMod_of_notMem_Ico
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    avgDiffCov σ (persistentMod π h a t) s y = avgDiffCov σ π s y := by
  rw [avgDiffCov_def, avgDiffCov_def, persistentMod_of_notMem_Ico π a hs y]

/-- On `[t, t + h)`, `avgDiffusion` under `persistentMod π h a t` equals
`CFC.sqrt (actionDiffCov σ s y a)`. -/
theorem avgDiffusion_persistentMod_of_mem_Ico [MeasurableSingletonClass A]
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    avgDiffusion σ (persistentMod π h a t) s y = CFC.sqrt (actionDiffCov σ s y a) := by
  rw [avgDiffusion_def, avgDiffCov_persistentMod_of_mem_Ico σ π a hs y]

/-- Outside `[t, t + h)`, `avgDiffusion` under `persistentMod π h a t` equals
`avgDiffusion σ π s y`. -/
theorem avgDiffusion_persistentMod_of_notMem_Ico
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A)
    {h : ℝ} (a : A) {t s : ℝ} (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin n)) :
    avgDiffusion σ (persistentMod π h a t) s y = avgDiffusion σ π s y := by
  rw [avgDiffusion_def, avgDiffusion_def, avgDiffCov_persistentMod_of_notMem_Ico σ π a hs y]

end PersistentPolicies

/-! ### 3. Itô Regularity, Uniform Ellipticity, and Total-Variation Lipschitz Policies -/

section ItoRegularityAndEllipticity

variable {n : ℕ} {A : Type*}

/-- Action-level Itô linear-growth and state-Lipschitz regularity of `b` and `σ` with constant
`C > 0`. -/
def IsActionItoRegular
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ) (C : ℝ) : Prop :=
  0 < C ∧ (∀ t x a, ‖b t x a‖ + ‖σ t x a‖ ≤ C * (1 + ‖x‖)) ∧
    (∀ t x y a, ‖b t x a - b t y a‖ + ‖σ t x a - σ t y a‖ ≤ C * ‖x - y‖)

/-- Definitional expansion of `IsActionItoRegular`. -/
theorem isActionItoRegular_def
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ) (C : ℝ) :
    IsActionItoRegular b σ C =
      (0 < C ∧ (∀ t x a, ‖b t x a‖ + ‖σ t x a‖ ≤ C * (1 + ‖x‖)) ∧
      (∀ t x y a, ‖b t x a - b t y a‖ + ‖σ t x a - σ t y a‖ ≤ C * ‖x - y‖)) := by rfl

/-- Logical equivalence unfolding `IsActionItoRegular`. -/
@[simp, grind =] theorem isActionItoRegular_iff
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {C : ℝ} :
    IsActionItoRegular b σ C ↔
      0 < C ∧ (∀ t x a, ‖b t x a‖ + ‖σ t x a‖ ≤ C * (1 + ‖x‖)) ∧
      (∀ t x y a, ‖b t x a - b t y a‖ + ‖σ t x a - σ t y a‖ ≤ C * ‖x - y‖) := Iff.rfl

/-- Uniform boundedness of drift and diffusion coefficients across time, state, and action. -/
def HasBoundedCoefficients
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ t x a, ‖b t x a‖ + ‖σ t x a‖ ≤ C

/-- Definitional expansion of `HasBoundedCoefficients`. -/
theorem hasBoundedCoefficients_def
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ) (C : ℝ) :
    HasBoundedCoefficients b σ C = (0 < C ∧ ∀ t x a, ‖b t x a‖ + ‖σ t x a‖ ≤ C) := by rfl

/-- Logical equivalence unfolding `HasBoundedCoefficients`. -/
@[simp, grind =] theorem hasBoundedCoefficients_iff
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {C : ℝ} :
    HasBoundedCoefficients b σ C ↔ 0 < C ∧ ∀ t x a, ‖b t x a‖ + ‖σ t x a‖ ≤ C := Iff.rfl

/-- Under `HasBoundedCoefficients b σ C`, `‖b t x a‖ ≤ C`. -/
theorem HasBoundedCoefficients.norm_drift_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hbdd : HasBoundedCoefficients b σ C) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    ‖b t x a‖ ≤ C := (le_add_of_nonneg_right (norm_nonneg (σ t x a))).trans (hbdd.2 t x a)

/-- Under `HasBoundedCoefficients b σ C`, `‖σ t x a‖ ≤ C`. -/
theorem HasBoundedCoefficients.norm_diffusion_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hbdd : HasBoundedCoefficients b σ C) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    ‖σ t x a‖ ≤ C := (le_add_of_nonneg_left (norm_nonneg (b t x a))).trans (hbdd.2 t x a)

/-- Under `HasBoundedCoefficients b σ C`, `‖actionDiffCov σ t x a‖ ≤ C ^ 2`. -/
theorem HasBoundedCoefficients.norm_actionDiffCov_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hbdd : HasBoundedCoefficients b σ C) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    ‖actionDiffCov σ t x a‖ ≤ C ^ 2 :=
  (Papers.arxiv_2410_11022.norm_actionDiffCov_le σ t x a).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hbdd.norm_diffusion_le t x a) 2)

/-- Uniform ellipticity of `σ σᵀ` with constant `lam > 0`. -/
def IsUniformlyElliptic
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ t x a (v : EuclideanSpace ℝ (Fin n)),
    lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ

/-- Definitional expansion of `IsUniformlyElliptic`. -/
theorem isUniformlyElliptic_def
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    IsUniformlyElliptic σ lam =
      (0 < lam ∧ ∀ t x a (v : EuclideanSpace ℝ (Fin n)),
        lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ) := by rfl

/-- Logical equivalence unfolding `IsUniformlyElliptic`. -/
@[simp, grind =] theorem isUniformlyElliptic_iff
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} :
    IsUniformlyElliptic σ lam ↔
      0 < lam ∧ ∀ t x a (v : EuclideanSpace ℝ (Fin n)),
        lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ := Iff.rfl

private lemma toEuclideanLin_eigenvectorBasis {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (i : Fin n) :
    Matrix.toEuclideanLin S (hS.eigenvectorBasis i) =
      hS.eigenvalues i • hS.eigenvectorBasis i := by
  ext j; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrFun (hS.mulVec_eigenvectorBasis i) j

private lemma inner_toEuclideanLin_symm {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (u w : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin S u, w⟫_ℝ = ⟪u, Matrix.toEuclideanLin S w⟫_ℝ := by
  rw [inner_toEuclideanLin_transpose_left, hS.eq]

private lemma inner_toEuclideanLin_mul_self_eq_norm_sq {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Matrix.toEuclideanLin (S * S) v⟫_ℝ = ‖Matrix.toEuclideanLin S v‖ ^ 2 := by
  have hmul : Matrix.toEuclideanLin (S * S) v =
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, ← inner_toEuclideanLin_symm hS, real_inner_self_eq_norm_sq]

/-- For positive semidefinite `S` with `lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (S * S) v⟫` and `0 ≤ lam`,
`lam * ‖v‖ ^ 2 ≤ ⟪v, S v⟫`. -/
theorem inner_ge_of_posSemidef_of_inner_mul_self_ge
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hsq : ∀ v : EuclideanSpace ℝ (Fin n),
      lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (S * S) v⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin S v⟫_ℝ := by
  have hHer : S.IsHermitian := hS.isHermitian
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHer
  let e := hHer.eigenvectorBasis
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ e.orthonormal.1 i
  have heig_ge : ∀ i : Fin n, lam ≤ hHer.eigenvalues i := fun i ↦ by
    have hnonneg : 0 ≤ hHer.eigenvalues i := hS.eigenvalues_nonneg i
    have hsq_i := hsq (e i)
    rw [inner_toEuclideanLin_mul_self_eq_norm_sq hSymm (e i),
      toEuclideanLin_eigenvectorBasis hHer i, norm_smul, he_norm i, mul_one, one_pow, mul_one,
      Real.norm_of_nonneg hnonneg] at hsq_i
    exact (sq_le_sq₀ hlam hnonneg).mp hsq_i
  have hv_decomp : v = ∑ i : Fin n, ⟪e i, v⟫_ℝ • e i := (e.sum_repr' v).symm
  have hSv : Matrix.toEuclideanLin S v =
      ∑ i : Fin n, (hHer.eigenvalues i * ⟪e i, v⟫_ℝ) • e i := by
    conv_lhs => rw [hv_decomp]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, toEuclideanLin_eigenvectorBasis hHer i, smul_smul, mul_comm]
  have hinner_Sv : ⟪v, Matrix.toEuclideanLin S v⟫_ℝ =
      ∑ i : Fin n, hHer.eigenvalues i * ⟪e i, v⟫_ℝ ^ 2 := by
    rw [hSv, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm v (e i), mul_assoc, ← sq]
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin n, ⟪e i, v⟫_ℝ ^ 2 := by
    have hparseval := e.sum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at hparseval; rw [← hparseval]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v (e i), sq]
  rw [hinner_Sv, hnorm_v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)

private lemma norm_toEuclideanLin_le (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm v

private lemma l2_opNorm_le_of_isSymm_of_eigenvalues_le {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_symm : D.IsSymm) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ i : Fin n, |(Matrix.isHermitian_iff_isSymm.mpr hD_symm).eigenvalues i| ≤ B) :
    ‖D‖ ≤ B := by
  have hD : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hD_symm
  let e := hD.eigenvectorBasis
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) D).opNorm_le_bound hB fun v ↦ ?_
  have hRHS : 0 ≤ B * ‖v‖ := mul_nonneg hB (norm_nonneg v)
  refine (sq_le_sq₀ (norm_nonneg _) hRHS).mp ?_
  change ‖Matrix.toEuclideanLin D v‖ ^ 2 ≤ (B * ‖v‖) ^ 2
  have hparseval_Dv : ‖Matrix.toEuclideanLin D v‖ ^ 2 =
      ∑ i : Fin n, (hD.eigenvalues i) ^ 2 * ⟪e i, v⟫_ℝ ^ 2 := by
    have hp := e.sum_inner_mul_inner (Matrix.toEuclideanLin D v) (Matrix.toEuclideanLin D v)
    rw [real_inner_self_eq_norm_sq] at hp; rw [← hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪e i, Matrix.toEuclideanLin D v⟫_ℝ = hD.eigenvalues i * ⟪e i, v⟫_ℝ := by
      rw [← inner_toEuclideanLin_symm hD_symm (e i) v,
        toEuclideanLin_eigenvectorBasis hD i, real_inner_smul_left]
    rw [real_inner_comm (e i) (Matrix.toEuclideanLin D v), hinner]; ring
  have hparseval_v : ‖v‖ ^ 2 = ∑ i : Fin n, ⟪e i, v⟫_ℝ ^ 2 := by
    have hp := e.sum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at hp; rw [← hp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v (e i), sq]
  rw [hparseval_Dv, mul_pow, hparseval_v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : (hD.eigenvalues i) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

/-- **Spectral Lipschitz inequality for uniformly elliptic symmetric matrices**:
`‖S₁ - S₂‖ ≤ (2 * lam)⁻¹ * ‖S₁ * S₁ - S₂ * S₂‖`. -/
theorem l2_opNorm_sub_le_of_elliptic
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm)
    {lam : ℝ} (hlam : 0 < lam)
    (hell₁ : ∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin S₁ v⟫_ℝ)
    (hell₂ : ∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin S₂ v⟫_ℝ) :
    ‖S₁ - S₂‖ ≤ (2 * lam)⁻¹ * ‖S₁ * S₁ - S₂ * S₂‖ := by
  let D : Matrix (Fin n) (Fin n) ℝ := S₁ - S₂
  have hD_symm : D.IsSymm := hS₁.sub hS₂
  have hD : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hD_symm
  let e := hD.eigenvectorBasis
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ e.orthonormal.1 i
  refine l2_opNorm_le_of_isSymm_of_eigenvalues_le hD_symm (by positivity) fun i ↦ ?_
  let T₁ := Matrix.toEuclideanLin S₁; let T₂ := Matrix.toEuclideanLin S₂
  have hDe : T₁ (e i) - T₂ (e i) = hD.eigenvalues i • e i := by
    simpa [D, T₁, T₂] using toEuclideanLin_eigenvectorBasis hD i
  have hid : ⟪e i, Matrix.toEuclideanLin (S₁ * S₁ - S₂ * S₂) (e i)⟫_ℝ =
      hD.eigenvalues i * (⟪e i, T₁ (e i)⟫_ℝ + ⟪e i, T₂ (e i)⟫_ℝ) := by
    have hsub_app : Matrix.toEuclideanLin (S₁ * S₁ - S₂ * S₂) (e i) =
        Matrix.toEuclideanLin (S₁ * S₁) (e i) - Matrix.toEuclideanLin (S₂ * S₂) (e i) := by
      simp [map_sub]
    have h1 : ⟪e i, Matrix.toEuclideanLin (S₁ * S₁ - S₂ * S₂) (e i)⟫_ℝ =
        ⟪T₁ (e i), T₁ (e i)⟫_ℝ - ⟪T₂ (e i), T₂ (e i)⟫_ℝ := by
      rw [hsub_app, inner_sub_right, inner_toEuclideanLin_mul_self_eq_norm_sq hS₁ (e i),
        inner_toEuclideanLin_mul_self_eq_norm_sq hS₂ (e i),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h2 : ⟪T₁ (e i), T₁ (e i)⟫_ℝ - ⟪T₂ (e i), T₂ (e i)⟫_ℝ =
        ⟪T₁ (e i) - T₂ (e i), T₁ (e i)⟫_ℝ + ⟪T₂ (e i), T₁ (e i) - T₂ (e i)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [h1, h2, hDe, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (T₂ (e i)) (e i), ← mul_add]
  have hsum_ge : 2 * lam ≤ ⟪e i, T₁ (e i)⟫_ℝ + ⟪e i, T₂ (e i)⟫_ℝ := by
    have h1 := hell₁ (e i); have h2 := hell₂ (e i)
    rw [he_norm i, one_pow, mul_one] at h1 h2; linarith
  have habs : 2 * lam * |hD.eigenvalues i| ≤ ‖S₁ * S₁ - S₂ * S₂‖ := by
    calc
      2 * lam * |hD.eigenvalues i| = |hD.eigenvalues i| * (2 * lam) := mul_comm _ _
      _ ≤ |hD.eigenvalues i| * |⟪e i, T₁ (e i)⟫_ℝ + ⟪e i, T₂ (e i)⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (hsum_ge.trans (le_abs_self _)) (abs_nonneg _)
      _ = |⟪e i, Matrix.toEuclideanLin (S₁ * S₁ - S₂ * S₂) (e i)⟫_ℝ| := by rw [hid, abs_mul]
      _ ≤ ‖e i‖ * ‖Matrix.toEuclideanLin (S₁ * S₁ - S₂ * S₂) (e i)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖e i‖ * (‖S₁ * S₁ - S₂ * S₂‖ * ‖e i‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _)
      _ = ‖S₁ * S₁ - S₂ * S₂‖ := by rw [he_norm i, mul_one, one_mul]
  exact (le_inv_mul_iff₀ (by positivity)).mpr habs

private lemma norm_actionDiffCov_sub_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {C₁ C₂ : ℝ} (hreg : IsActionItoRegular b σ C₁) (hbdd : HasBoundedCoefficients b σ C₂)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (a : A) :
    ‖actionDiffCov σ t x a - actionDiffCov σ t y a‖ ≤ 2 * C₁ * C₂ * ‖x - y‖ := by
  have hsplit : actionDiffCov σ t x a - actionDiffCov σ t y a =
      (σ t x a - σ t y a) * (σ t x a)ᵀ + σ t y a * (σ t x a - σ t y a)ᵀ := by
    simp only [actionDiffCov, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
  have hdiff : ‖σ t x a - σ t y a‖ ≤ C₁ * ‖x - y‖ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hreg.2.2 t x y a)
  have hx : ‖σ t x a‖ ≤ C₂ := hbdd.norm_diffusion_le t x a
  have hy : ‖σ t y a‖ ≤ C₂ := hbdd.norm_diffusion_le t y a
  have htr_norm : ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖Mᵀ‖ = ‖M‖ := fun M ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  calc
    ‖actionDiffCov σ t x a - actionDiffCov σ t y a‖
      ≤ ‖(σ t x a - σ t y a) * (σ t x a)ᵀ‖ + ‖σ t y a * (σ t x a - σ t y a)ᵀ‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖σ t x a - σ t y a‖ * ‖(σ t x a)ᵀ‖ + ‖σ t y a‖ * ‖(σ t x a - σ t y a)ᵀ‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = (‖σ t x a‖ + ‖σ t y a‖) * ‖σ t x a - σ t y a‖ := by rw [htr_norm, htr_norm]; ring
    _ ≤ (C₂ + C₂) * (C₁ * ‖x - y‖) :=
      mul_le_mul (add_le_add hx hy) hdiff (norm_nonneg _) (by linarith [hbdd.1])
    _ = 2 * C₁ * C₂ * ‖x - y‖ := by ring

variable [MeasurableSpace A]

/-- Policy-averaged Itô state-Lipschitz regularity of `b^π` and `σ^π` with constant `C > 0`. -/
def IsAveragedItoRegular
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (C : ℝ) : Prop :=
  0 < C ∧ ∀ t x y, ‖avgDrift b π t x - avgDrift b π t y‖ +
    ‖avgDiffusion σ π t x - avgDiffusion σ π t y‖ ≤ C * ‖x - y‖

/-- Definitional expansion of `IsAveragedItoRegular`. -/
theorem isAveragedItoRegular_def
    (b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (C : ℝ) :
    IsAveragedItoRegular b σ π C =
      (0 < C ∧ ∀ t x y, ‖avgDrift b π t x - avgDrift b π t y‖ +
        ‖avgDiffusion σ π t x - avgDiffusion σ π t y‖ ≤ C * ‖x - y‖) := by rfl

/-- Logical equivalence unfolding `IsAveragedItoRegular`. -/
@[simp, grind =] theorem isAveragedItoRegular_iff
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C : ℝ} :
    IsAveragedItoRegular b σ π C ↔
      0 < C ∧ ∀ t x y, ‖avgDrift b π t x - avgDrift b π t y‖ +
        ‖avgDiffusion σ π t x - avgDiffusion σ π t y‖ ≤ C * ‖x - y‖ := Iff.rfl

/-- Under `IsActionItoRegular b σ C` and `IsPolicy π`,
`‖avgDrift b π t x‖ ≤ C * (1 + ‖x‖)`. -/
theorem IsActionItoRegular.norm_avgDrift_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C : ℝ}
    (hreg : IsActionItoRegular b σ C) (hπ : IsPolicy π)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ‖avgDrift b π t x‖ ≤ C * (1 + ‖x‖) := by
  have : IsProbabilityMeasure (π t x) := hπ t x
  have hbound : ∀ a, ‖b t x a‖ ≤ C * (1 + ‖x‖) := fun a ↦
    (le_add_of_nonneg_right (norm_nonneg (σ t x a))).trans (hreg.2.1 t x a)
  calc
    ‖avgDrift b π t x‖ ≤ ∫ a, ‖b t x a‖ ∂(π t x) := norm_integral_le_integral_norm _
    _ ≤ ∫ _a, C * (1 + ‖x‖) ∂(π t x) := by
      by_cases hint : Integrable (fun a ↦ ‖b t x a‖) (π t x)
      · exact integral_mono hint (integrable_const _) hbound
      · rw [integral_undef hint, integral_const, probReal_univ, one_smul]
        exact mul_nonneg hreg.1.le (by positivity)
    _ = C * (1 + ‖x‖) := by simp

/-- The squared norm of `avgDiffusion σ π t x` is bounded by `∫ a, ‖σ t x a‖ ^ 2 ∂(π t x)`. -/
theorem norm_avgDiffusion_sq_le_integral
    (σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ)
    (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖avgDiffusion σ π t x‖ ^ 2 ≤ ∫ a, ‖σ t x a‖ ^ 2 ∂(π t x) := by
  rw [norm_avgDiffusion_sq_eq_norm_avgDiffCov, avgDiffCov_def]
  simpa only [norm_actionDiffCov] using norm_integral_le_integral_norm (actionDiffCov σ t x)

/-- Under `IsActionItoRegular b σ C` and `IsPolicy π`,
`‖avgDiffusion σ π t x‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ 2`. -/
theorem IsActionItoRegular.norm_avgDiffusion_sq_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C : ℝ}
    (hreg : IsActionItoRegular b σ C) (hπ : IsPolicy π)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖avgDiffusion σ π t x‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ 2 := by
  have : IsProbabilityMeasure (π t x) := hπ t x
  have hbound : ∀ a, ‖σ t x a‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ 2 := fun a ↦ by
    have h1 : ‖σ t x a‖ ≤ C * (1 + ‖x‖) :=
      (le_add_of_nonneg_left (norm_nonneg (b t x a))).trans (hreg.2.1 t x a)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
  calc
    ‖avgDiffusion σ π t x‖ ^ 2 ≤ ∫ a, ‖σ t x a‖ ^ 2 ∂(π t x) :=
      norm_avgDiffusion_sq_le_integral σ π t x
    _ ≤ ∫ _a, C ^ 2 * (1 + ‖x‖) ^ 2 ∂(π t x) := by
      by_cases hint : Integrable (fun a ↦ ‖σ t x a‖ ^ 2) (π t x)
      · exact integral_mono hint (integrable_const _) hbound
      · rw [integral_undef hint, integral_const, probReal_univ, one_smul]; positivity
    _ = C ^ 2 * (1 + ‖x‖) ^ 2 := by simp

/-- Under `IsActionItoRegular b σ C` and `IsPolicy π`,
`‖avgDiffusion σ π t x‖ ≤ C * (1 + ‖x‖)`. -/
theorem IsActionItoRegular.norm_avgDiffusion_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C : ℝ}
    (hreg : IsActionItoRegular b σ C) (hπ : IsPolicy π)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ‖avgDiffusion σ π t x‖ ≤ C * (1 + ‖x‖) := by
  have hRHS : 0 ≤ C * (1 + ‖x‖) := mul_nonneg hreg.1.le (by positivity)
  refine (sq_le_sq₀ (norm_nonneg _) hRHS).mp ?_
  simpa only [mul_pow] using hreg.norm_avgDiffusion_sq_le hπ t x

/-- Under `IsUniformlyElliptic σ lam` and `IsPolicy π` (with integrable `actionDiffCov σ t x`),
`lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, avgDiffCov σ π t x v⟫`. -/
theorem IsUniformlyElliptic.inner_avgDiffCov_ge
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {lam : ℝ}
    (hell : IsUniformlyElliptic σ lam) (hπ : IsPolicy π) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hint : Integrable (actionDiffCov σ t x) (π t x)) (v : EuclideanSpace ℝ (Fin n)) :
    lam ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (avgDiffCov σ π t x) v⟫_ℝ := by
  have : IsProbabilityMeasure (π t x) := hπ t x
  rw [inner_avgDiffCov_eq_integral σ π t x v hint]
  have hint_q : Integrable (fun a ↦ ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ)
      (π t x) := (quadFormLM v).toContinuousLinearMap.integrable_comp hint
  calc
    lam ^ 2 * ‖v‖ ^ 2 = ∫ _a, lam ^ 2 * ‖v‖ ^ 2 ∂(π t x) := by simp
    _ ≤ ∫ a, ⟪v, Matrix.toEuclideanLin (actionDiffCov σ t x a) v⟫_ℝ ∂(π t x) :=
      integral_mono (integrable_const _) hint_q fun a ↦ hell.2 t x a v

/-- Under `IsUniformlyElliptic σ lam` and `IsPolicy π` (with integrable `actionDiffCov σ t x`),
`lam * ‖v‖ ^ 2 ≤ ⟪v, avgDiffusion σ π t x v⟫`. -/
theorem IsUniformlyElliptic.inner_avgDiffusion_ge
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {lam : ℝ}
    (hell : IsUniformlyElliptic σ lam) (hπ : IsPolicy π) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hint : Integrable (actionDiffCov σ t x) (π t x)) (v : EuclideanSpace ℝ (Fin n)) :
    lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (avgDiffusion σ π t x) v⟫_ℝ := by
  refine inner_ge_of_posSemidef_of_inner_mul_self_ge
    (posSemidef_avgDiffusion σ π t x) hell.1.le (fun u ↦ ?_) v
  rw [avgDiffusion_mul_self]; exact hell.inner_avgDiffCov_ge hπ t x hint u

/-- Total-variation Lipschitz continuity of a policy `π` in state, expressed via `tvDist = 2 * TV`.
-/
def HasTVLipschitzPolicy (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (C_tv : ℝ) : Prop :=
  0 < C_tv ∧ ∀ t x y, tvDist (π t x) (π t y) ≤ 2 * C_tv * ‖x - y‖

/-- Definitional expansion of `HasTVLipschitzPolicy`. -/
theorem hasTVLipschitzPolicy_def (π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A) (C_tv : ℝ) :
    HasTVLipschitzPolicy π C_tv =
      (0 < C_tv ∧ ∀ t x y, tvDist (π t x) (π t y) ≤ 2 * C_tv * ‖x - y‖) := by rfl

/-- Logical equivalence unfolding `HasTVLipschitzPolicy`. -/
@[simp, grind =] theorem hasTVLipschitzPolicy_iff
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C_tv : ℝ} :
    HasTVLipschitzPolicy π C_tv ↔
      0 < C_tv ∧ ∀ t x y, tvDist (π t x) (π t y) ≤ 2 * C_tv * ‖x - y‖ := Iff.rfl

/-- `HasTVLipschitzPolicy` is preserved by `persistentMod`. -/
theorem HasTVLipschitzPolicy.persistentMod
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C_tv : ℝ}
    (htv : HasTVLipschitzPolicy π C_tv) (h : ℝ) (a : A) (t : ℝ) :
    HasTVLipschitzPolicy (persistentMod π h a t) C_tv := by
  refine ⟨htv.1, fun s x y ↦ ?_⟩; by_cases hs : s ∈ Set.Ico t (t + h)
  · rw [persistentMod_of_mem_Ico π a hs x, persistentMod_of_mem_Ico π a hs y, tvDist_self]
    exact mul_nonneg (mul_nonneg zero_le_two htv.1.le) (norm_nonneg _)
  · rw [persistentMod_of_notMem_Ico π a hs x, persistentMod_of_notMem_Ico π a hs y]
    exact htv.2 s x y

/-- **Kantorovich / total-variation integral bound for bounded vector-valued functions**:
`‖∫ a, g a ∂μ - ∫ a, g a ∂ν‖ ≤ M * tvDist μ ν`. -/
theorem norm_integral_sub_le_mul_tvDist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : A → E} (hg_meas : StronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ a, ‖g a‖ ≤ M) :
    ‖∫ a, g a ∂μ - ∫ a, g a ∂ν‖ ≤ M * tvDist μ ν := by
  let μ_ac : Measure A := ν.withDensity (μ.rnDeriv ν); let μ_s : Measure A := μ.singularPart ν
  have h_decomp : μ_ac + μ_s = μ := Measure.rnDeriv_add_singularPart μ ν
  have : IsFiniteMeasure μ_ac :=
    isFiniteMeasure_withDensity (Measure.lintegral_rnDeriv_lt_top μ ν).ne
  have hint_ν : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (.of_forall hg_bdd)
  have hint_ac : Integrable g μ_ac :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (.of_forall hg_bdd)
  have hint_s : Integrable g μ_s :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (.of_forall hg_bdd)
  have hint_smul : Integrable (fun a ↦ (μ.rnDeriv ν a).toReal • g a) ν := by
    rwa [← integrable_withDensity_iff_integrable_smul'
      (Measure.measurable_rnDeriv μ ν) (Measure.rnDeriv_lt_top μ ν)]
  have hint_μ_eq : ∫ a, g a ∂μ = ∫ a, (μ.rnDeriv ν a).toReal • g a ∂ν + ∫ a, g a ∂μ_s := by
    conv_lhs => rw [← h_decomp]
    rw [integral_add_measure hint_ac hint_s,
      integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μ ν) (Measure.rnDeriv_lt_top μ ν)]
  have hsub_eq : ∫ a, g a ∂μ - ∫ a, g a ∂ν =
      (∫ a, ((μ.rnDeriv ν a).toReal - 1) • g a ∂ν) + ∫ a, g a ∂μ_s := by
    rw [hint_μ_eq, add_sub_right_comm, ← integral_sub hint_smul hint_ν]; congr 1
    exact integral_congr_ae (.of_forall fun a ↦ by simp only [sub_smul, one_smul])
  rw [hsub_eq]
  have h1 : ‖(∫ a, ((μ.rnDeriv ν a).toReal - 1) • g a ∂ν) + ∫ a, g a ∂μ_s‖ ≤
      (∫ a, ‖((μ.rnDeriv ν a).toReal - 1) • g a‖ ∂ν) + ∫ a, ‖g a‖ ∂μ_s :=
    (norm_add_le _ _).trans
      (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
  have hint_diff : Integrable (fun a ↦ ((μ.rnDeriv ν a).toReal - 1) • g a) ν :=
    (hint_smul.sub hint_ν).congr
      (.of_forall fun a ↦ by simp only [Pi.sub_apply, sub_smul, one_smul])
  have hint_abs : Integrable (fun a ↦ |1 - (μ.rnDeriv ν a).toReal|) ν :=
    ((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).abs
  have h2 : ∫ a, ‖((μ.rnDeriv ν a).toReal - 1) • g a‖ ∂ν ≤
      M * ∫ a, |1 - (μ.rnDeriv ν a).toReal| ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hint_diff.norm (hint_abs.const_mul M) fun a ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bdd a) (abs_nonneg _)
  have h3 : ∫ a, ‖g a‖ ∂μ_s ≤ M * μ_s.real Set.univ := by
    calc
      ∫ a, ‖g a‖ ∂μ_s ≤ ∫ _a, M ∂μ_s := integral_mono hint_s.norm (integrable_const M) hg_bdd
      _ = M * μ_s.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc
    ‖(∫ a, ((μ.rnDeriv ν a).toReal - 1) • g a ∂ν) + ∫ a, g a ∂μ_s‖
      ≤ (∫ a, ‖((μ.rnDeriv ν a).toReal - 1) • g a‖ ∂ν) + ∫ a, ‖g a‖ ∂μ_s := h1
    _ ≤ M * (∫ a, |1 - (μ.rnDeriv ν a).toReal| ∂ν) + M * μ_s.real Set.univ := add_le_add h2 h3
    _ = M * ((∫ a, |1 - (μ.rnDeriv ν a).toReal| ∂ν) + μ_s.real Set.univ) := by ring
    _ = M * tvDist μ ν := by rw [tvDist_eq_integral_abs_rnDeriv_add_singularPart]

/-- Under `HasTVLipschitzPolicy π C_tv` and `IsPolicy π`, any bounded strongly measurable
`g : A → E` satisfies `‖∫ a, g a ∂(π t x) - ∫ a, g a ∂(π t y)‖ ≤ 2 * M * C_tv * ‖x - y‖`. -/
theorem HasTVLipschitzPolicy.norm_integral_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C_tv : ℝ}
    (htv : HasTVLipschitzPolicy π C_tv) (hπ : IsPolicy π)
    {g : A → E} (hg_meas : StronglyMeasurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ a, ‖g a‖ ≤ M)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖∫ a, g a ∂(π t x) - ∫ a, g a ∂(π t y)‖ ≤ 2 * M * C_tv * ‖x - y‖ := by
  have : IsProbabilityMeasure (π t x) := hπ t x; have : IsProbabilityMeasure (π t y) := hπ t y
  calc
    ‖∫ a, g a ∂(π t x) - ∫ a, g a ∂(π t y)‖
      ≤ M * tvDist (π t x) (π t y) :=
        norm_integral_sub_le_mul_tvDist (π t x) (π t y) hg_meas hg_bdd
    _ ≤ M * (2 * C_tv * ‖x - y‖) := mul_le_mul_of_nonneg_left (htv.2 t x y) hM
    _ = 2 * M * C_tv * ‖x - y‖ := by ring

/-- Under `IsActionItoRegular b σ C₁`, `HasBoundedCoefficients b σ C₂`,
`HasTVLipschitzPolicy π C₃`, and `IsPolicy π` (with strongly measurable `b t x`),
`‖avgDrift b π t x - avgDrift b π t y‖ ≤ (C₁ + 2 * C₂ * C₃) * ‖x - y‖`. -/
theorem norm_avgDrift_sub_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C₃ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hbdd : HasBoundedCoefficients b σ C₂)
    (htv : HasTVLipschitzPolicy π C₃) (hπ : IsPolicy π)
    (hb_meas : ∀ t x, StronglyMeasurable (b t x)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖avgDrift b π t x - avgDrift b π t y‖ ≤ (C₁ + 2 * C₂ * C₃) * ‖x - y‖ := by
  have : IsProbabilityMeasure (π t x) := hπ t x; have : IsProbabilityMeasure (π t y) := hπ t y
  have hint_x : Integrable (b t x) (π t x) :=
    Integrable.of_bound (hb_meas t x).aestronglyMeasurable C₂
      (.of_forall fun a ↦ hbdd.norm_drift_le t x a)
  have hint_yx : Integrable (b t y) (π t x) :=
    Integrable.of_bound (hb_meas t y).aestronglyMeasurable C₂
      (.of_forall fun a ↦ hbdd.norm_drift_le t y a)
  have hsplit : avgDrift b π t x - avgDrift b π t y =
      (∫ a, (b t x a - b t y a) ∂(π t x)) +
        ((∫ a, b t y a ∂(π t x)) - ∫ a, b t y a ∂(π t y)) := by
    rw [avgDrift_def, avgDrift_def, integral_sub hint_x hint_yx, sub_add_sub_cancel]
  have h1 : ‖∫ a, (b t x a - b t y a) ∂(π t x)‖ ≤ C₁ * ‖x - y‖ := by
    calc
      ‖∫ a, (b t x a - b t y a) ∂(π t x)‖
        ≤ ∫ a, ‖b t x a - b t y a‖ ∂(π t x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _a, C₁ * ‖x - y‖ ∂(π t x) :=
        integral_mono (hint_x.sub hint_yx).norm (integrable_const _) fun a ↦
          (le_add_of_nonneg_right (norm_nonneg _)).trans (hreg.2.2 t x y a)
      _ = C₁ * ‖x - y‖ := by simp
  have h2 : ‖(∫ a, b t y a ∂(π t x)) - ∫ a, b t y a ∂(π t y)‖ ≤ 2 * C₂ * C₃ * ‖x - y‖ :=
    htv.norm_integral_sub_le hπ (hb_meas t y) hbdd.1.le (fun a ↦ hbdd.norm_drift_le t y a) t x y
  calc
    ‖avgDrift b π t x - avgDrift b π t y‖
      ≤ ‖∫ a, (b t x a - b t y a) ∂(π t x)‖ +
          ‖(∫ a, b t y a ∂(π t x)) - ∫ a, b t y a ∂(π t y)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ C₁ * ‖x - y‖ + 2 * C₂ * C₃ * ‖x - y‖ := add_le_add h1 h2
    _ = (C₁ + 2 * C₂ * C₃) * ‖x - y‖ := by ring

private lemma stronglyMeasurable_actionDiffCov
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hσ : StronglyMeasurable (σ t x)) :
    StronglyMeasurable (actionDiffCov σ t x) :=
  (continuous_id.mul continuous_id.matrix_transpose).comp_stronglyMeasurable hσ

/-- Under `IsActionItoRegular b σ C₁`, `HasBoundedCoefficients b σ C₂`,
`HasTVLipschitzPolicy π C₃`, and `IsPolicy π` (with strongly measurable `σ t x`),
`‖avgDiffCov σ π t x - avgDiffCov σ π t y‖ ≤ 2 * C₂ * (C₁ + C₂ * C₃) * ‖x - y‖`. -/
theorem norm_avgDiffCov_sub_le
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C₃ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hbdd : HasBoundedCoefficients b σ C₂)
    (htv : HasTVLipschitzPolicy π C₃) (hπ : IsPolicy π)
    (hσ_meas : ∀ t x, StronglyMeasurable (σ t x)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖avgDiffCov σ π t x - avgDiffCov σ π t y‖ ≤ 2 * C₂ * (C₁ + C₂ * C₃) * ‖x - y‖ := by
  have : IsProbabilityMeasure (π t x) := hπ t x; have : IsProbabilityMeasure (π t y) := hπ t y
  have hcov_meas_x := stronglyMeasurable_actionDiffCov (hσ_meas t x)
  have hcov_meas_y := stronglyMeasurable_actionDiffCov (hσ_meas t y)
  have hint_x : Integrable (actionDiffCov σ t x) (π t x) :=
    Integrable.of_bound hcov_meas_x.aestronglyMeasurable (C₂ ^ 2)
      (.of_forall fun a ↦ hbdd.norm_actionDiffCov_le t x a)
  have hint_yx : Integrable (actionDiffCov σ t y) (π t x) :=
    Integrable.of_bound hcov_meas_y.aestronglyMeasurable (C₂ ^ 2)
      (.of_forall fun a ↦ hbdd.norm_actionDiffCov_le t y a)
  have hsplit : avgDiffCov σ π t x - avgDiffCov σ π t y =
      (∫ a, (actionDiffCov σ t x a - actionDiffCov σ t y a) ∂(π t x)) +
        ((∫ a, actionDiffCov σ t y a ∂(π t x)) - ∫ a, actionDiffCov σ t y a ∂(π t y)) := by
    rw [avgDiffCov_def, avgDiffCov_def, integral_sub hint_x hint_yx, sub_add_sub_cancel]
  have h1 : ‖∫ a, (actionDiffCov σ t x a - actionDiffCov σ t y a) ∂(π t x)‖ ≤
      2 * C₁ * C₂ * ‖x - y‖ := by
    calc
      ‖∫ a, (actionDiffCov σ t x a - actionDiffCov σ t y a) ∂(π t x)‖
        ≤ ∫ a, ‖actionDiffCov σ t x a - actionDiffCov σ t y a‖ ∂(π t x) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _a, 2 * C₁ * C₂ * ‖x - y‖ ∂(π t x) :=
        integral_mono (hint_x.sub hint_yx).norm (integrable_const _) fun a ↦
          norm_actionDiffCov_sub_le hreg hbdd t x y a
      _ = 2 * C₁ * C₂ * ‖x - y‖ := by simp
  have h2 : ‖(∫ a, actionDiffCov σ t y a ∂(π t x)) - ∫ a, actionDiffCov σ t y a ∂(π t y)‖ ≤
      2 * (C₂ ^ 2) * C₃ * ‖x - y‖ :=
    htv.norm_integral_sub_le hπ hcov_meas_y (sq_nonneg C₂)
      (fun a ↦ hbdd.norm_actionDiffCov_le t y a) t x y
  calc
    ‖avgDiffCov σ π t x - avgDiffCov σ π t y‖
      ≤ ‖∫ a, (actionDiffCov σ t x a - actionDiffCov σ t y a) ∂(π t x)‖ +
          ‖(∫ a, actionDiffCov σ t y a ∂(π t x)) - ∫ a, actionDiffCov σ t y a ∂(π t y)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ 2 * C₁ * C₂ * ‖x - y‖ + 2 * (C₂ ^ 2) * C₃ * ‖x - y‖ := add_le_add h1 h2
    _ = 2 * C₂ * (C₁ + C₂ * C₃) * ‖x - y‖ := by ring

/-- **Sufficient conditions for Lipschitz policy-averaged coefficients**: action-level regularity,
boundedness, uniform ellipticity, and total-variation policy Lipschitzness imply
`IsAveragedItoRegular`. -/
theorem isAveragedItoRegular_of_elliptic
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ C₂ C₃ lam : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hbdd : HasBoundedCoefficients b σ C₂)
    (hell : IsUniformlyElliptic σ lam) (htv : HasTVLipschitzPolicy π C₃) (hπ : IsPolicy π)
    (hb_meas : ∀ t x, StronglyMeasurable (b t x)) (hσ_meas : ∀ t x, StronglyMeasurable (σ t x)) :
    ∃ C : ℝ, IsAveragedItoRegular b σ π C := by
  have hC₁ : 0 < C₁ := hreg.1; have hC₂ : 0 < C₂ := hbdd.1
  have hC₃ : 0 < C₃ := htv.1; have hlam : 0 < lam := hell.1
  refine ⟨C₁ + 2 * C₂ * C₃ + C₂ * (C₁ + C₂ * C₃) / lam, ⟨by positivity, fun t x y ↦ ?_⟩⟩
  have : IsProbabilityMeasure (π t x) := hπ t x; have : IsProbabilityMeasure (π t y) := hπ t y
  have hint_x : Integrable (actionDiffCov σ t x) (π t x) :=
    Integrable.of_bound (stronglyMeasurable_actionDiffCov (hσ_meas t x)).aestronglyMeasurable
      (C₂ ^ 2) (.of_forall fun a ↦ hbdd.norm_actionDiffCov_le t x a)
  have hint_y : Integrable (actionDiffCov σ t y) (π t y) :=
    Integrable.of_bound (stronglyMeasurable_actionDiffCov (hσ_meas t y)).aestronglyMeasurable
      (C₂ ^ 2) (.of_forall fun a ↦ hbdd.norm_actionDiffCov_le t y a)
  have hdrift := norm_avgDrift_sub_le hreg hbdd htv hπ hb_meas t x y
  have hdiff : ‖avgDiffusion σ π t x - avgDiffusion σ π t y‖ ≤
      (C₂ * (C₁ + C₂ * C₃) / lam) * ‖x - y‖ := by
    have hspec := l2_opNorm_sub_le_of_elliptic
      (isSymm_avgDiffusion σ π t x) (isSymm_avgDiffusion σ π t y) hlam
      (hell.inner_avgDiffusion_ge hπ t x hint_x) (hell.inner_avgDiffusion_ge hπ t y hint_y)
    rw [avgDiffusion_mul_self, avgDiffusion_mul_self] at hspec
    have hcov := norm_avgDiffCov_sub_le hreg hbdd htv hπ hσ_meas t x y
    calc
      ‖avgDiffusion σ π t x - avgDiffusion σ π t y‖
        ≤ (2 * lam)⁻¹ * ‖avgDiffCov σ π t x - avgDiffCov σ π t y‖ := hspec
      _ ≤ (2 * lam)⁻¹ * (2 * C₂ * (C₁ + C₂ * C₃) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hcov (by positivity)
      _ = (C₂ * (C₁ + C₂ * C₃) / lam) * ‖x - y‖ := by field_simp [hlam.ne']
  calc
    ‖avgDrift b π t x - avgDrift b π t y‖ + ‖avgDiffusion σ π t x - avgDiffusion σ π t y‖
      ≤ (C₁ + 2 * C₂ * C₃) * ‖x - y‖ + (C₂ * (C₁ + C₂ * C₃) / lam) * ‖x - y‖ :=
        add_le_add hdrift hdiff
    _ = (C₁ + 2 * C₂ * C₃ + C₂ * (C₁ + C₂ * C₃) / lam) * ‖x - y‖ := by ring

end ItoRegularityAndEllipticity

/-! ### 4. Action-Dependent Reward and Naive State-Action Kernel Counterexamples -/

section Counterexamples

/-- The uniform probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
noncomputable def uniformBoolPolicy : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `uniformBoolPolicy`. -/
theorem uniformBoolPolicy_def : uniformBoolPolicy =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `uniformBoolPolicy` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_uniformBoolPolicy : IsProbabilityMeasure uniformBoolPolicy where
  measure_univ := by
    simp only [uniformBoolPolicy, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Integrability of any real-valued function on `Bool` with respect to `uniformBoolPolicy`. -/
theorem integrable_uniformBoolPolicy (f : Bool → ℝ) : Integrable f uniformBoolPolicy :=
  Integrable.of_finite

/-- Closed-form integral of any `f : Bool → ℝ` against `uniformBoolPolicy`. -/
@[simp, grind =] theorem integral_uniformBoolPolicy (f : Bool → ℝ) :
    ∫ a, f a ∂uniformBoolPolicy = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [uniformBoolPolicy_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]

/-- Two-action sign reward `r(true) = 1`, `r(false) = -1`. -/
def signActionReward (a : Bool) : ℝ := if a then 1 else -1

/-- Definitional expansion of `signActionReward`. -/
theorem signActionReward_def (a : Bool) : signActionReward a = if a then 1 else -1 := by rfl

/-- The policy-averaged reward `r^π = ∫ a, signActionReward a ∂uniformBoolPolicy` vanishes. -/
theorem integral_signActionReward_uniformBoolPolicy :
    ∫ a, signActionReward a ∂uniformBoolPolicy = 0 := by
  rw [integral_uniformBoolPolicy]; simp [signActionReward]

/-- The second moment `∫ a, (signActionReward a) ^ 2 ∂uniformBoolPolicy` equals `1`. -/
theorem integral_sq_signActionReward_uniformBoolPolicy :
    ∫ a, (signActionReward a) ^ 2 ∂uniformBoolPolicy = 1 := by
  rw [integral_uniformBoolPolicy]; simp [signActionReward]; ring

/-- **Single-state action-dependent reward counterexample**: the pushforward law of
`signActionReward` under `uniformBoolPolicy` differs from the Dirac mass at the policy-averaged
reward. -/
theorem map_signActionReward_uniformBoolPolicy_ne_dirac_zero :
    uniformBoolPolicy.map signActionReward ≠
      Measure.dirac (∫ a, signActionReward a ∂uniformBoolPolicy) := by
  rw [integral_signActionReward_uniformBoolPolicy]; intro h
  have h1 : ∫ z : ℝ, z ^ 2 ∂(uniformBoolPolicy.map signActionReward) = 1 := by
    rw [integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop)]
    exact integral_sq_signActionReward_uniformBoolPolicy
  have h2 : ∫ z : ℝ, z ^ 2 ∂(Measure.dirac (0 : ℝ)) = 0 := by simp
  rw [h, h2] at h1; norm_num at h1

/-- Action-conditioned state transition family on `ℝ`: Gaussian heat kernel at `true` and
deterministic translation at `false`. -/
noncomputable def counterexampleStateTransition (t : ℝ) (x : ℝ) (a : Bool) : Measure ℝ :=
  if a then gaussianReal x t.toNNReal else Measure.dirac (x + t)

/-- Definitional expansion of `counterexampleStateTransition`. -/
theorem counterexampleStateTransition_def (t : ℝ) (x : ℝ) (a : Bool) :
    counterexampleStateTransition t x a =
      if a then gaussianReal x t.toNNReal else Measure.dirac (x + t) := by rfl

/-- Evaluation of `counterexampleStateTransition` at `false`. -/
@[simp, grind =] theorem counterexampleStateTransition_false (t : ℝ) (x : ℝ) :
    counterexampleStateTransition t x false = Measure.dirac (x + t) := by rfl

/-- Evaluation of `counterexampleStateTransition` at `true`. -/
@[simp, grind =] theorem counterexampleStateTransition_true (t : ℝ) (x : ℝ) :
    counterexampleStateTransition t x true = gaussianReal x t.toNNReal := by rfl

/-- Every `counterexampleStateTransition t x a` is a probability measure. -/
instance isProbabilityMeasure_counterexampleStateTransition (t : ℝ) (x : ℝ) (a : Bool) :
    IsProbabilityMeasure (counterexampleStateTransition t x a) := by
  cases a <;> simp only [counterexampleStateTransition] <;> infer_instance

/-- Naive continuous-time state-action product transition kernel on `ℝ × Bool`. -/
noncomputable def naiveStateActionTransition (t : ℝ) (x : ℝ) (a : Bool) : Measure (ℝ × Bool) :=
  (counterexampleStateTransition t x a).prod uniformBoolPolicy

/-- Definitional expansion of `naiveStateActionTransition`. -/
theorem naiveStateActionTransition_def (t : ℝ) (x : ℝ) (a : Bool) :
    naiveStateActionTransition t x a =
      (counterexampleStateTransition t x a).prod uniformBoolPolicy := by rfl

/-- Product-set evaluation of `naiveStateActionTransition`. -/
theorem naiveStateActionTransition_real_prod (t : ℝ) (x : ℝ) (a : Bool)
    (E : Set ℝ) (F : Set Bool) : (naiveStateActionTransition t x a).real (E ×ˢ F) =
      (counterexampleStateTransition t x a).real E * uniformBoolPolicy.real F := by
  simp [naiveStateActionTransition, Measure.real, Measure.prod_prod]

/-- At `false`, `naiveStateActionTransition t x false` decomposes as a two-point Dirac mixture. -/
theorem naiveStateActionTransition_false_eq (t : ℝ) (x : ℝ) :
    naiveStateActionTransition t x false =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x + t, true) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (x + t, false) := by
  have hm : Measurable (Prod.mk (x + t) : Bool → ℝ × Bool) := Measurable.of_discrete
  rw [naiveStateActionTransition_def, counterexampleStateTransition_false, Measure.dirac_prod,
    uniformBoolPolicy_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm]

/-- Left-hand side of Chapman–Kolmogorov for `naiveStateActionTransition` when `x + (t + s) ∉ E`. -/
theorem naiveStateActionTransition_add_eq_zero (t s x : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) (hnot : x + (t + s) ∉ E) (F : Set Bool) :
    (naiveStateActionTransition (t + s) x false).real (E ×ˢ F) = 0 := by
  rw [naiveStateActionTransition_real_prod, counterexampleStateTransition_false, measureReal_def,
    Measure.dirac_apply' _ hE, Set.indicator_of_notMem hnot, ENNReal.toReal_zero, zero_mul]

/-- Right-hand side of Chapman–Kolmogorov for `naiveStateActionTransition`. -/
theorem integral_naiveStateActionTransition_eq (t s x : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) (hnot : x + (t + s) ∉ E) (F : Set Bool) :
    (∫ p : ℝ × Bool, (naiveStateActionTransition s p.1 p.2).real (E ×ˢ F)
        ∂(naiveStateActionTransition t x false)) =
      (1 / 2 : ℝ) * uniformBoolPolicy.real F * (gaussianReal (x + t) s.toNNReal).real E := by
  let g : ℝ × Bool → ℝ := fun p ↦ (naiveStateActionTransition s p.1 p.2).real (E ×ˢ F)
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (x + t, true)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (x + t, false)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  change ∫ p, g p ∂(naiveStateActionTransition t x false) = _
  rw [naiveStateActionTransition_false_eq, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hg_true : g (x + t, true) =
      (gaussianReal (x + t) s.toNNReal).real E * uniformBoolPolicy.real F := by
    simp [g, naiveStateActionTransition_real_prod]
  have hg_false : g (x + t, false) = 0 := by
    have hnot' : x + t + s ∉ E := by rwa [add_assoc]
    change (naiveStateActionTransition s (x + t) false).real (E ×ˢ F) = 0
    rw [naiveStateActionTransition_real_prod, counterexampleStateTransition_false, measureReal_def,
      Measure.dirac_apply' _ hE, Set.indicator_of_notMem hnot', ENNReal.toReal_zero, zero_mul]
  rw [hg_true, hg_false]; simp [smul_eq_mul]; ring

private lemma gaussianReal_real_Ioo_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal μ s.toNNReal).real (Set.Ioo a b) := by
  have hv : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hpos : 0 < gaussianReal μ s.toNNReal (Set.Ioo a b) := by
    rw [gaussianReal_apply _ hv, setLIntegral_pos_iff (measurable_gaussianPDF _ _),
      support_gaussianPDF hv, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Strict positivity of the Chapman–Kolmogorov right-hand side on `(x + t + s + 1, x + t + s + 2)`.
-/
theorem integral_naiveStateActionTransition_pos (t : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < ∫ p : ℝ × Bool, (naiveStateActionTransition s p.1 p.2).real
        (Set.Ioo (x + t + s + 1) (x + t + s + 2) ×ˢ (Set.univ : Set Bool))
      ∂(naiveStateActionTransition t x false) := by
  have hnot : x + (t + s) ∉ Set.Ioo (x + t + s + 1) (x + t + s + 2) := fun h ↦ by linarith [h.1]
  rw [integral_naiveStateActionTransition_eq t s x measurableSet_Ioo hnot Set.univ,
    probReal_univ, mul_one]
  exact mul_pos (by norm_num) (gaussianReal_real_Ioo_pos (x + t) hs (by linarith))

/-- **Failure of the Chapman–Kolmogorov identity for the naive continuous-time state-action
transition kernel**. -/
theorem naiveStateActionTransition_chapmanKolmogorov_ne (t : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (naiveStateActionTransition (t + s) x false).real
      (Set.Ioo (x + t + s + 1) (x + t + s + 2) ×ˢ (Set.univ : Set Bool)) ≠
    ∫ p : ℝ × Bool, (naiveStateActionTransition s p.1 p.2).real
        (Set.Ioo (x + t + s + 1) (x + t + s + 2) ×ˢ (Set.univ : Set Bool))
      ∂(naiveStateActionTransition t x false) := by
  have hnot : x + (t + s) ∉ Set.Ioo (x + t + s + 1) (x + t + s + 2) := fun h ↦ by linarith [h.1]
  rw [naiveStateActionTransition_add_eq_zero t s x measurableSet_Ioo hnot Set.univ]
  exact (integral_naiveStateActionTransition_pos t hs x).ne

end Counterexamples

/-! ### 5. Random Returns, Value Functions, Return Laws, Action Gaps, and Rescaled Advantages -/

section ReturnsAndAdvantages

variable {n : ℕ} {A : Type*} {Ω : Type*}

/-- Discounted finite-horizon trajectory return functional over `[t, M.horizon]`. -/
noncomputable def trajectoryReturn [MeasurableSpace A] (M : ContinuousTimeMDP n A)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) : ℝ :=
  (∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)) +
    M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω)

/-- Definitional expansion of `trajectoryReturn`. -/
theorem trajectoryReturn_def [MeasurableSpace A] (M : ContinuousTimeMDP n A)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) :
    trajectoryReturn M X t ω =
      (∫ s in t..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω)) +
        M.discount ^ (M.horizon - t) * M.terminalReward (X M.horizon ω) := by rfl

/-- At `t = M.horizon`, `trajectoryReturn` evaluates to `M.terminalReward (X M.horizon ω)`. -/
@[simp, grind =] theorem trajectoryReturn_horizon [MeasurableSpace A] (M : ContinuousTimeMDP n A)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    trajectoryReturn M X M.horizon ω = M.terminalReward (X M.horizon ω) := by
  simp [trajectoryReturn]

/-- Expected value function `V^π(t, x) = ∫ ω, G t x ω ∂P`. -/
noncomputable def valueFn [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ → EuclideanSpace ℝ (Fin n) → Ω → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, G t x ω ∂P

/-- Definitional expansion of `valueFn`. -/
theorem valueFn_def [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ → EuclideanSpace ℝ (Fin n) → Ω → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    valueFn P G t x = ∫ ω, G t x ω ∂P := by rfl

/-- Expected `h`-dependent action-value function `Q^π_h(t, x, a) = ∫ ω, Z t x a ω ∂P`. -/
noncomputable def actionValueFn [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : ℝ := ∫ ω, Z t x a ω ∂P

/-- Definitional expansion of `actionValueFn`. -/
theorem actionValueFn_def [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    actionValueFn P Z t x a = ∫ ω, Z t x a ω ∂P := by rfl

/-- State return distribution `η^π(t, x) = P.map (G t x)`. -/
noncomputable def returnDist [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ → EuclideanSpace ℝ (Fin n) → Ω → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Measure ℝ := P.map (G t x)

/-- Definitional expansion of `returnDist`. -/
theorem returnDist_def [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ → EuclideanSpace ℝ (Fin n) → Ω → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    returnDist P G t x = P.map (G t x) := by rfl

/-- Action-conditioned return distribution `ζ^π_h(t, x, a) = P.map (Z t x a)`. -/
noncomputable def actionReturnDist [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : Measure ℝ := P.map (Z t x a)

/-- Definitional expansion of `actionReturnDist`. -/
theorem actionReturnDist_def [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    actionReturnDist P Z t x a = P.map (Z t x a) := by rfl

/-- `returnDist P G t x` is a probability measure when `P` is and `G t x` is a.e. measurable. -/
theorem isProbabilityMeasure_returnDist [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G : ℝ → EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hG : AEMeasurable (G t x) P) :
    IsProbabilityMeasure (returnDist P G t x) :=
  (Measure.isProbabilityMeasure_map_iff hG).mpr inferInstance

/-- `actionReturnDist P Z t x a` is a probability measure when `P` is and `Z t x a` is a.e.
measurable. -/
theorem isProbabilityMeasure_actionReturnDist [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {a : A} (hZ : AEMeasurable (Z t x a) P) :
    IsProbabilityMeasure (actionReturnDist P Z t x a) :=
  (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance

/-- The mean of `returnDist P G t x` equals `valueFn P G t x`. -/
theorem integral_id_returnDist [MeasurableSpace Ω] (P : Measure Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin n) → Ω → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : AEMeasurable (G t x) P) :
    ∫ z : ℝ, z ∂(returnDist P G t x) = valueFn P G t x :=
  integral_map hG aestronglyMeasurable_id

/-- The mean of `actionReturnDist P Z t x a` equals `actionValueFn P Z t x a`. -/
theorem integral_id_actionReturnDist [MeasurableSpace Ω] (P : Measure Ω)
    {Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {a : A} (hZ : AEMeasurable (Z t x a) P) :
    ∫ z : ℝ, z ∂(actionReturnDist P Z t x a) = actionValueFn P Z t x a :=
  integral_map hZ aestronglyMeasurable_id

/-- Action gap `gap(Q, t, x) = min_{a₁ ≠ a₂} |Q(t, x, a₁) - Q(t, x, a₂)|` on finite `A`. -/
noncomputable def actionGap [Fintype A]
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty then
    Finset.univ.offDiag.inf' hA (fun p ↦ |Q t x p.1 - Q t x p.2|)
  else 0

/-- Definitional expansion of `actionGap`. -/
theorem actionGap_def [Fintype A]
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    actionGap Q t x =
      if hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty then
        Finset.univ.offDiag.inf' hA (fun p ↦ |Q t x p.1 - Q t x p.2|)
      else 0 := by rfl

/-- `actionGap Q t x` is always nonnegative. -/
theorem actionGap_nonneg [Fintype A]
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ actionGap Q t x := by
  rw [actionGap_def]; split_ifs with hA
  · exact Finset.le_inf' hA _ fun p _ ↦ abs_nonneg _
  · exact le_rfl

/-- For any distinct actions `a₁ ≠ a₂`, `actionGap Q t x ≤ |Q t x a₁ - Q t x a₂|`. -/
theorem actionGap_le_abs_sub [Fintype A]
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    actionGap Q t x ≤ |Q t x a₁ - Q t x a₂| := by
  have hmem : (a₁, a₂) ∈ (Finset.univ.offDiag : Finset (A × A)) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ a₁, Finset.mem_univ a₂, hne⟩
  have hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty := ⟨(a₁, a₂), hmem⟩
  rw [actionGap_def, dite_eq_left hA]
  exact Finset.inf'_le (fun p ↦ |Q t x p.1 - Q t x p.2|) hmem

/-- On a nontrivial finite action space `A`, `actionGap Q t x` is attained by `a₁ ≠ a₂`. -/
theorem exists_ne_actionGap_eq [Fintype A] [Nontrivial A]
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ a₁ a₂ : A, a₁ ≠ a₂ ∧ actionGap Q t x = |Q t x a₁ - Q t x a₂| := by
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
  have hmem : (a₁, a₂) ∈ (Finset.univ.offDiag : Finset (A × A)) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ a₁, Finset.mem_univ a₂, hne⟩
  have hA : (Finset.univ.offDiag : Finset (A × A)).Nonempty := ⟨(a₁, a₂), hmem⟩
  obtain ⟨⟨b₁, b₂⟩, hb_mem, hb_eq⟩ :=
    Finset.exists_mem_eq_inf' hA (fun p : A × A ↦ |Q t x p.1 - Q t x p.2|)
  refine ⟨b₁, b₂, (Finset.mem_offDiag.mp hb_mem).2.2, ?_⟩
  rw [actionGap_def, dite_eq_left hA, hb_eq]

/-- On a two-action space `Fin 2`, `actionGap Q t x = |Q t x 0 - Q t x 1|`. -/
@[simp, grind =] theorem actionGap_fin_two
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    actionGap Q t x = |Q t x 0 - Q t x 1| := by
  obtain ⟨a₁, a₂, hne, heq⟩ := exists_ne_actionGap_eq Q t x
  refine le_antisymm (actionGap_le_abs_sub Q t x (by decide : (0 : Fin 2) ≠ 1)) ?_
  rw [heq]; fin_cases a₁ <;> fin_cases a₂ <;> simp_all [abs_sub_comm]

/-- Rescaled advantage function `A^π_h(t, x, a) = (Q^π_h(t, x, a) - V^π(t, x)) / h`. -/
noncomputable def rescaledAdvantage
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : ℝ := (Q t x a - V t x) / h

/-- Definitional expansion of `rescaledAdvantage`. -/
theorem rescaledAdvantage_def
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    rescaledAdvantage Q V h t x a = (Q t x a - V t x) / h := by rfl

/-- Pointwise evaluation of `rescaledAdvantage`. -/
@[simp, grind =] theorem rescaledAdvantage_apply
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    rescaledAdvantage Q V h t x a = (Q t x a - V t x) / h := by rfl

/-- The difference of rescaled advantages cancels the state value baseline `V(t, x)`. -/
theorem rescaledAdvantage_sub_rescaledAdvantage
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a₁ a₂ : A) :
    rescaledAdvantage Q V h t x a₁ - rescaledAdvantage Q V h t x a₂ =
      (Q t x a₁ - Q t x a₂) / h := by simp only [rescaledAdvantage]; ring

/-- For `0 < h`, `gap(A^π_h, t, x) = h⁻¹ * gap(Q^π_h, t, x)`. -/
theorem actionGap_rescaledAdvantage [Fintype A]
    (Q : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    actionGap (fun t x a ↦ rescaledAdvantage Q V h t x a) t x = h⁻¹ * actionGap Q t x := by
  rw [actionGap_def, actionGap_def]; split_ifs with hA
  · refine le_antisymm ?_ (Finset.le_inf' hA _ fun p hp_mem ↦ ?_)
    · obtain ⟨p, hp_mem, hp_eq⟩ :=
        Finset.exists_mem_eq_inf' hA (fun p : A × A ↦ |Q t x p.1 - Q t x p.2|)
      calc
        Finset.univ.offDiag.inf' hA
            (fun p ↦ |rescaledAdvantage Q V h t x p.1 - rescaledAdvantage Q V h t x p.2|)
          ≤ |rescaledAdvantage Q V h t x p.1 - rescaledAdvantage Q V h t x p.2| :=
            Finset.inf'_le _ hp_mem
        _ = h⁻¹ * |Q t x p.1 - Q t x p.2| := by
            rw [rescaledAdvantage_sub_rescaledAdvantage, abs_div, abs_of_pos hh, div_eq_inv_mul]
        _ = h⁻¹ * Finset.univ.offDiag.inf' hA (fun p ↦ |Q t x p.1 - Q t x p.2|) := by rw [hp_eq]
    · rw [rescaledAdvantage_sub_rescaledAdvantage, abs_div, abs_of_pos hh, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun p : A × A ↦ |Q t x p.1 - Q t x p.2|) hp_mem) (inv_nonneg.mpr hh.le)
  · simp

end ReturnsAndAdvantages

end Papers.arxiv_2410_11022
