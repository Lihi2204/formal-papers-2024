module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Vlahov, Jason Gibson, David D. Fan,
   Patrick Spieler, Ali-akbar Agha-mohammadi, Evangelos A. Theodorou, "Low Frequency Sampling in
   Model Predictive Path Integral Control", arXiv:2404.03094 (v1),
   https://arxiv.org/abs/2404.03094v1, DOI: https://doi.org/10.1109/LRA.2024.3382530. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HermitianDFT
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Variance

/-!
# Experimental Models, Trajectory Costs, and Benchmark Verification

Adaptation of the experimental and cost-function framework from Vlahov et al. (2024),
*Low Frequency Sampling in Model Predictive Path Integral Control* (`arXiv:2404.03094v1`), under
standard Lean axioms. Formalizes Sections III-B (Eqs. (6)-(7), Algorithm 1) and IV
(off-road vehicle platform, simulated quadrotor model, and double-integrator benchmark):

1. **Discrete-time Euler nonlinear dynamics and trajectory cost**: `eulerDisturbedStep`,
   `eulerStateTrajectory`, `eulerNominalTrajectory`, `directRollout`, Lipschitz trajectory deviation
   bounds `norm_eulerStateTrajectory_sub_nominal_le` and
   `norm_eulerStateTrajectory_sub_nominal_le_exp`, `trajectoryCost`, and the exact index-shift
   comparison `algRolloutCost_eq_trajectoryCost_add_sub`.
2. **Off-road vehicle platform (Section IV-A)**: compact convex 2D box `offroadControlBox`,
   stage cost `OffroadCostTerms` / `offroadStageCost` with concrete Euclidean instantiation
   `polarisOffroadCost`, and actuator-lag accumulator variance gap
   (`variance_scalarAccumulator_uncorr`, `variance_scalarAccumulator_dc`,
   `variance_accumulator_hermitianSynth_dc`).
3. **Simulated quadrotor platform (Section IV-B)**: 13D `QuadrotorState`, 4D `QuadrotorControl`,
   first-order angular-rate actuator `firstOrderRateDeriv` / `firstOrderRateEulerStep` (contraction
   on `0 < dt < 2 * τ` and at `dt = 0.01`, `τ = 0.25`), and 7-term `QuadrotorCostComponents` /
   `quadrotorStageCost` instantiated via `flightmareQuadrotorCost`.
4. **Double integrator benchmark (Section IV-C)**: 2D `doubleIntegratorF`, quadratic stage cost
   `doubleIntegratorStageCost` (unique global minimizer `(-4, 0)`, strict/strong convexity,
   `doubleIntegratorStageCost doubleIntegratorInit = 125`), Smooth-MPPI variance collapse vs
   Smooth-MPPI* rescaling `smoothMPPIStarSigma`, and measurability/nonnegativity of
   `doubleIntegratorHorizonCost`.

## Main declarations

- `Papers.arxiv_2404_03094.eulerDisturbedStep`, `eulerStateTrajectory`, `eulerNominalTrajectory`,
  `directRollout`, `norm_eulerStateTrajectory_sub_nominal_le`, `trajectoryCost`, `algRolloutCost`,
  `algRolloutCost_eq_trajectoryCost_add_sub`.
- `Papers.arxiv_2404_03094.offroadControlBox`, `OffroadCostTerms`, `offroadStageCost`,
  `polarisOffroadCost`, `scalarAccumulator`, `variance_scalarAccumulator_uncorr`,
  `variance_scalarAccumulator_dc`, `variance_scalarAccumulator_uncorr_lt_dc`,
  `variance_accumulator_hermitianSynth_dc`.
- `Papers.arxiv_2404_03094.QuadrotorState`, `QuadrotorControl`, `firstOrderRateDeriv`,
  `firstOrderRateEulerStep`, `contractingWith_firstOrderRateEulerStep`,
  `QuadrotorCostComponents`, `quadrotorStageCost`, `flightmareQuadrotorCost`.
- `Papers.arxiv_2404_03094.DoubleIntegratorState`, `doubleIntegratorF`,
  `doubleIntegratorStageCost`, `doubleIntegratorStageCost_eq_zero_iff`,
  `strictConvexOn_doubleIntegratorStageCost`, `smoothMPPIControlStep`, `smoothMPPIStarSigma`,
  `variance_smoothMPPIControlStep_gaussian`, `variance_smoothMPPIStar_gaussian`,
  `doubleIntegratorHorizonCost`, `measurable_doubleIntegratorHorizonCost`,
  `doubleIntegratorHorizonCost_nonneg`.

## Source correspondence

In `ms.tex`:
- Section III-B (`subsec:mppi_derivation`), Eqs. (6)-(7), Algorithm 1 (`alg:frequencyMPPI`):
  `eulerDisturbedStep` through `algRolloutCost_eq_trajectoryCost_absorbed`.
- Section IV-A (`subsec:hw_platform`), Eq. (19) and Figure 2: `offroadControlBox` through
  `variance_accumulator_hermitianSynth_dc`.
- Section IV-B (`subsec:sim_quad_results`), Eq. (20): `QuadrotorState` through
  `witness_flightmareQuadrotorCost_target`.
- Section IV-C (`subsec:double_integrator`), Eq. (21) and Smooth-MPPI*: `DoubleIntegratorState`
  through `witness_doubleIntegratorHorizonCost_zero`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03094

open Filter Finset Matrix MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal

/-! ### Section 1: General Discrete-Time Euler Nonlinear Control System & Trajectory Cost -/

section EulerDynamics

variable {n_x n_u : ℕ}
variable
  (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))

/-- One-step Euler transition `x + dt • F x u + w t` with additive disturbance `w`. -/
def eulerDisturbedStep (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x)) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  x + dt • F x u + w t

theorem eulerDisturbedStep_def (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x)) :
    eulerDisturbedStep F dt w = fun t x u ↦ x + dt • F x u + w t := rfl

@[simp, grind =]
lemma eulerDisturbedStep_apply (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x)) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    eulerDisturbedStep F dt w t x u = x + dt • F x u + w t := rfl

/-- Discrete-time disturbed Euler trajectory rolled out from `x₀` under control `u`. -/
def eulerStateTrajectory (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    ℕ → EuclideanSpace ℝ (Fin n_x) :=
  Dynamics.stateRollout (eulerDisturbedStep F dt w) x₀ u

theorem eulerStateTrajectory_def (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    eulerStateTrajectory F dt w x₀ u = Dynamics.stateRollout (eulerDisturbedStep F dt w) x₀ u :=
  rfl

@[simp, grind =]
lemma eulerStateTrajectory_zero (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    eulerStateTrajectory F dt w x₀ u 0 = x₀ :=
  Dynamics.stateRollout_zero _ _ _

@[simp, grind =]
lemma eulerStateTrajectory_succ (dt : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    eulerStateTrajectory F dt w x₀ u (t + 1) =
      eulerStateTrajectory F dt w x₀ u t +
        dt • F (eulerStateTrajectory F dt w x₀ u t) (u t) + w t := by
  rw [eulerStateTrajectory, Dynamics.stateRollout_succ, eulerDisturbedStep_apply]

/-- Undisturbed nominal Euler trajectory starting at `x₀` under control `u`. -/
def eulerNominalTrajectory (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : ℕ → EuclideanSpace ℝ (Fin n_x) :=
  eulerStateTrajectory F dt (fun _ ↦ 0) x₀ u

theorem eulerNominalTrajectory_def (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    eulerNominalTrajectory F dt x₀ u = eulerStateTrajectory F dt (fun _ ↦ 0) x₀ u := rfl

@[simp, grind =]
lemma eulerNominalTrajectory_zero (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    eulerNominalTrajectory F dt x₀ u 0 = x₀ :=
  eulerStateTrajectory_zero F dt (fun _ ↦ 0) x₀ u

@[simp, grind =]
lemma eulerNominalTrajectory_succ (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (t : ℕ) :
    eulerNominalTrajectory F dt x₀ u (t + 1) =
      eulerNominalTrajectory F dt x₀ u t +
        dt • F (eulerNominalTrajectory F dt x₀ u t) (u t) := by
  rw [eulerNominalTrajectory, eulerStateTrajectory_succ, add_zero]

/-- Direct time-invariant discrete-time transition rollout `x_{t+1} = F_step x_t u_t`. -/
def directRollout {S U : Type*} (F_step : S → U → S) (x₀ : S) (u : ℕ → U) : ℕ → S :=
  Dynamics.stateRollout (fun _ x v ↦ F_step x v) x₀ u

theorem directRollout_def {S U : Type*} (F_step : S → U → S) (x₀ : S) (u : ℕ → U) :
    directRollout F_step x₀ u = Dynamics.stateRollout (fun _ x v ↦ F_step x v) x₀ u := rfl

@[simp, grind =]
lemma directRollout_zero {S U : Type*} (F_step : S → U → S) (x₀ : S) (u : ℕ → U) :
    directRollout F_step x₀ u 0 = x₀ :=
  Dynamics.stateRollout_zero _ _ _

@[simp, grind =]
lemma directRollout_succ {S U : Type*} (F_step : S → U → S) (x₀ : S) (u : ℕ → U) (t : ℕ) :
    directRollout F_step x₀ u (t + 1) = F_step (directRollout F_step x₀ u t) (u t) :=
  Dynamics.stateRollout_succ _ _ _ _

/-- Undisturbed Euler rollout coincides with `directRollout` of `x ↦ v ↦ x + dt • F x v`. -/
theorem eulerNominalTrajectory_eq_directRollout (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    eulerNominalTrajectory F dt x₀ u = directRollout (fun x v ↦ x + dt • F x v) x₀ u := by
  funext t
  induction t with | zero => simp | succ t ih => simp [ih]

/-- **Discrete Grönwall trajectory deviation bound**: if `F` is uniformly `L`-Lipschitz in state
(`0 ≤ L`, `0 ≤ dt`) and disturbances satisfy `‖w s‖ ≤ W` for `s < T`, then for every `t ≤ T`
the disturbed Euler trajectory deviates from nominal by at most
`W * ∑ k ∈ Finset.range t, (1 + dt * L) ^ k`. -/
theorem norm_eulerStateTrajectory_sub_nominal_le (dt : ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin n_x)) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) {T : ℕ} {L W : ℝ} (hL : 0 ≤ L) (hdt : 0 ≤ dt)
    (hLip : ∀ x₁ x₂ v, ‖F x₁ v - F x₂ v‖ ≤ L * ‖x₁ - x₂‖)
    (hw : ∀ t < T, ‖w t‖ ≤ W) {t : ℕ} (ht : t ≤ T) :
    ‖eulerStateTrajectory F dt w x₀ u t - eulerNominalTrajectory F dt x₀ u t‖ ≤
      W * ∑ k ∈ Finset.range t, (1 + dt * L) ^ k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < T := ht
    have hih := ih (Nat.le_of_succ_le ht)
    set x := eulerStateTrajectory F dt w x₀ u t
    set x_nom := eulerNominalTrajectory F dt x₀ u t
    have hdiff :
        eulerStateTrajectory F dt w x₀ u (t + 1) - eulerNominalTrajectory F dt x₀ u (t + 1) =
          (x - x_nom) + dt • (F x (u t) - F x_nom (u t)) + w t := by
      rw [eulerStateTrajectory_succ, eulerNominalTrajectory_succ]
      simp only [smul_sub]; abel
    have hstep :
        ‖eulerStateTrajectory F dt w x₀ u (t + 1) - eulerNominalTrajectory F dt x₀ u (t + 1)‖ ≤
          (1 + dt * L) * ‖x - x_nom‖ + W := by
      rw [hdiff]
      calc
        ‖(x - x_nom) + dt • (F x (u t) - F x_nom (u t)) + w t‖
          ≤ ‖(x - x_nom) + dt • (F x (u t) - F x_nom (u t))‖ + ‖w t‖ := norm_add_le _ _
        _ ≤ (‖x - x_nom‖ + ‖dt • (F x (u t) - F x_nom (u t))‖) + ‖w t‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖x - x_nom‖ + dt * ‖F x (u t) - F x_nom (u t)‖ + ‖w t‖ := by
            rw [norm_smul, Real.norm_of_nonneg hdt]
        _ ≤ ‖x - x_nom‖ + dt * (L * ‖x - x_nom‖) + W := by
            gcongr
            · exact hLip x x_nom (u t)
            · exact hw t ht_lt
        _ = (1 + dt * L) * ‖x - x_nom‖ + W := by ring
    have hr : 0 ≤ 1 + dt * L := by positivity
    have hmul := mul_le_mul_of_nonneg_left hih hr
    have hsum :
        (1 + dt * L) * (W * ∑ k ∈ Finset.range t, (1 + dt * L) ^ k) + W =
          W * ∑ k ∈ Finset.range (t + 1), (1 + dt * L) ^ k := by
      rw [Finset.sum_range_succ', pow_zero]
      have hshift :
          ∑ k ∈ Finset.range t, (1 + dt * L) ^ (k + 1) =
            ∑ k ∈ Finset.range t, (1 + dt * L) * (1 + dt * L) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ pow_succ' _ _
      rw [hshift, ← Finset.mul_sum]
      ring
    linarith

/-- Exponential-envelope form of `norm_eulerStateTrajectory_sub_nominal_le`. -/
theorem norm_eulerStateTrajectory_sub_nominal_le_exp (dt : ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin n_x)) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) {T : ℕ} {L W : ℝ} (hL : 0 ≤ L) (hdt : 0 ≤ dt)
    (hLip : ∀ x₁ x₂ v, ‖F x₁ v - F x₂ v‖ ≤ L * ‖x₁ - x₂‖)
    (hw : ∀ t < T, ‖w t‖ ≤ W) {t : ℕ} (ht : t ≤ T) :
    ‖eulerStateTrajectory F dt w x₀ u t - eulerNominalTrajectory F dt x₀ u t‖ ≤
      W * (t : ℝ) * Real.exp ((t : ℝ) * dt * L) := by
  have hbase := norm_eulerStateTrajectory_sub_nominal_le F dt w x₀ u hL hdt hLip hw ht
  cases t with
  | zero => simp
  | succ m =>
    have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0 (Nat.zero_lt_of_lt ht))
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (1 + dt * L) ^ k ≤ Real.exp (((m + 1 : ℕ) : ℝ) * dt * L) := by
      intro k hk
      have hk_le : k ≤ m + 1 := (Finset.mem_range.mp hk).le
      have h1 : 1 + dt * L ≤ Real.exp (dt * L) := by linarith [Real.add_one_le_exp (dt * L)]
      have hexp_ge : 1 ≤ Real.exp (dt * L) := Real.one_le_exp (mul_nonneg hdt hL)
      calc
        (1 + dt * L) ^ k ≤ (Real.exp (dt * L)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ ≤ (Real.exp (dt * L)) ^ (m + 1) := pow_le_pow_right₀ hexp_ge hk_le
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * dt * L) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum :
        ∑ k ∈ Finset.range (m + 1), (1 + dt * L) ^ k ≤
          ((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L) := by
      calc
        ∑ k ∈ Finset.range (m + 1), (1 + dt * L) ^ k
          ≤ ∑ _k ∈ Finset.range (m + 1), Real.exp (((m + 1 : ℕ) : ℝ) * dt * L) :=
            Finset.sum_le_sum hterm
        _ = ((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      ‖eulerStateTrajectory F dt w x₀ u (m + 1) - eulerNominalTrajectory F dt x₀ u (m + 1)‖
        ≤ W * ∑ k ∈ Finset.range (m + 1), (1 + dt * L) ^ k := hbase
      _ ≤ W * (((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L)) :=
          mul_le_mul_of_nonneg_left hsum hW
      _ = W * ((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * dt * L) := by ring

/-- When `F` is constant in state (`L = 0`), disturbance deviation grows at most linearly `t * W`.
-/
theorem norm_eulerStateTrajectory_sub_nominal_le_zero_lip (dt : ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin n_x)) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) {T : ℕ} {W : ℝ} (hdt : 0 ≤ dt)
    (hLip : ∀ x₁ x₂ v, ‖F x₁ v - F x₂ v‖ ≤ 0 * ‖x₁ - x₂‖)
    (hw : ∀ t < T, ‖w t‖ ≤ W) {t : ℕ} (ht : t ≤ T) :
    ‖eulerStateTrajectory F dt w x₀ u t - eulerNominalTrajectory F dt x₀ u t‖ ≤
      (t : ℝ) * W := by
  simpa [mul_comm] using
    norm_eulerStateTrajectory_sub_nominal_le F dt w x₀ u le_rfl hdt hLip hw ht

/-- Continuity of parameter-dependent nominal Euler trajectories when `F` is jointly continuous. -/
theorem continuous_eulerNominalTrajectory_of_continuous {α : Type*} [TopologicalSpace α]
    (hF : Continuous (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) ↦ F p.1 p.2))
    (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : α → ℕ → EuclideanSpace ℝ (Fin n_u))
    (t : ℕ) (hu : ∀ s < t, Continuous (fun a ↦ u a s)) :
    Continuous (fun a ↦ eulerNominalTrajectory F dt x₀ (u a) t) := by
  induction t with
  | zero => simpa only [eulerNominalTrajectory_zero] using continuous_const
  | succ t ih =>
    have ih' := ih fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)
    have hut : Continuous (fun a ↦ u a t) := hu t (Nat.lt_succ_self t)
    simp only [eulerNominalTrajectory_succ]
    exact ih'.add ((hF.comp (ih'.prodMk hut)).const_smul dt)

end EulerDynamics

section TrajectoryCost

/-- Finite-horizon trajectory cost `φ (X T) + ∑ t ∈ Finset.range T, q (X t)`. -/
def trajectoryCost {S : Type*} (q φ : S → ℝ) (T : ℕ) (X : ℕ → S) : ℝ :=
  φ (X T) + ∑ t ∈ Finset.range T, q (X t)

theorem trajectoryCost_def {S : Type*} (q φ : S → ℝ) (T : ℕ) :
    trajectoryCost q φ T = fun X ↦ φ (X T) + ∑ t ∈ Finset.range T, q (X t) := rfl

@[simp, grind =]
lemma trajectoryCost_apply {S : Type*} (q φ : S → ℝ) (T : ℕ) (X : ℕ → S) :
    trajectoryCost q φ T X = φ (X T) + ∑ t ∈ Finset.range T, q (X t) := rfl

/-- Nonnegativity of `trajectoryCost` for globally nonnegative running and terminal costs. -/
theorem trajectoryCost_nonneg {S : Type*} {q φ : S → ℝ} (hq : ∀ x, 0 ≤ q x) (hφ : ∀ x, 0 ≤ φ x)
    (T : ℕ) (X : ℕ → S) : 0 ≤ trajectoryCost q φ T X :=
  add_nonneg (hφ (X T)) (Finset.sum_nonneg fun t _ ↦ hq (X t))

/-- Nonnegativity of `trajectoryCost` from trajectory-wise nonnegativity on `[0, T]`. -/
theorem trajectoryCost_nonneg_on {S : Type*} {q φ : S → ℝ} {T : ℕ} {X : ℕ → S}
    (hq : ∀ t < T, 0 ≤ q (X t)) (hφ : 0 ≤ φ (X T)) : 0 ≤ trajectoryCost q φ T X :=
  add_nonneg hφ (Finset.sum_nonneg fun t ht ↦ hq t (Finset.mem_range.mp ht))

/-- Shifted-index rollout cost accumulated after each transition `x ← F_step x v_t` over
`t = 0, ..., T - 1` plus terminal cost `φ (x_T)`. -/
def algRolloutCost {S U : Type*} (F_step : S → U → S) (q φ : S → ℝ) (T : ℕ) (x₀ : S)
    (v : ℕ → U) : ℝ :=
  (∑ t ∈ Finset.range T, q (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v (t + 1))) +
    φ (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v T)

theorem algRolloutCost_def {S U : Type*} (F_step : S → U → S) (q φ : S → ℝ) (T : ℕ) (x₀ : S) :
    algRolloutCost F_step q φ T x₀ = fun v ↦
      (∑ t ∈ Finset.range T, q (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v (t + 1))) +
        φ (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v T) := rfl

@[simp, grind =]
lemma algRolloutCost_apply {S U : Type*} (F_step : S → U → S) (q φ : S → ℝ) (T : ℕ) (x₀ : S)
    (v : ℕ → U) :
    algRolloutCost F_step q φ T x₀ v =
      (∑ t ∈ Finset.range T, q (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v (t + 1))) +
        φ (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v T) := rfl

/-- Exact index-shift comparison between `algRolloutCost` and `trajectoryCost`:
`algRolloutCost F_step q φ T x₀ v = trajectoryCost q φ T X + q (X T) - q x₀`. -/
theorem algRolloutCost_eq_trajectoryCost_add_sub {S U : Type*} (F_step : S → U → S)
    (q φ : S → ℝ) (T : ℕ) (x₀ : S) (v : ℕ → U) :
    algRolloutCost F_step q φ T x₀ v =
      trajectoryCost q φ T (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v) +
        q (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v T) - q x₀ := by
  let X := Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v
  have hsum : ∑ t ∈ Finset.range T, q (X (t + 1)) =
      (∑ t ∈ Finset.range T, q (X t)) + q (X T) - q x₀ := by
    induction T with
    | zero => simp [X, Dynamics.stateRollout_zero]
    | succ T ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [algRolloutCost_apply, trajectoryCost_apply]
  change (∑ t ∈ Finset.range T, q (X (t + 1))) + φ (X T) =
    (φ (X T) + ∑ t ∈ Finset.range T, q (X t)) + q (X T) - q x₀
  rw [hsum]; ring

/-- When running cost `q` vanishes, `algRolloutCost` equals `trajectoryCost`. -/
theorem algRolloutCost_eq_trajectoryCost_of_zero {S U : Type*} (F_step : S → U → S) (φ : S → ℝ)
    (T : ℕ) (x₀ : S) (v : ℕ → U) :
    algRolloutCost F_step (fun _ ↦ 0) φ T x₀ v =
      trajectoryCost (fun _ ↦ 0) φ T (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v) := by
  simp

/-- Absorbing `q (X T)` into `φ' x := φ x + q x`, `algRolloutCost` differs from
`trajectoryCost q φ'` solely by the constant `-q x₀`. -/
theorem algRolloutCost_eq_trajectoryCost_absorbed {S U : Type*} (F_step : S → U → S)
    (q φ : S → ℝ) (T : ℕ) (x₀ : S) (v : ℕ → U) :
    algRolloutCost F_step q φ T x₀ v =
      trajectoryCost q (fun x ↦ φ x + q x) T
        (Dynamics.stateRollout (fun _ x u ↦ F_step x u) x₀ v) - q x₀ := by
  rw [algRolloutCost_eq_trajectoryCost_add_sub, trajectoryCost_apply, trajectoryCost_apply]; ring

end TrajectoryCost

/-! ### Section 2: Off-Road Vehicle Platform (Control Box, Stage Cost, Actuator-Lag Variance) -/

section OffroadPlatform

/-- Normalized 2D control box `[-1, 1] × [-1, 1]`. -/
def offroadControlBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Set.Icc (-1) 1 ∧ u 1 ∈ Set.Icc (-1) 1}

theorem offroadControlBox_def :
    offroadControlBox = {u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Set.Icc (-1) 1 ∧
      u 1 ∈ Set.Icc (-1) 1} := rfl

@[simp, grind =]
lemma mem_offroadControlBox_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ offroadControlBox ↔ u 0 ∈ Set.Icc (-1) 1 ∧ u 1 ∈ Set.Icc (-1) 1 := Iff.rfl

/-- Zero control lies in `offroadControlBox`. -/
theorem zero_mem_offroadControlBox : (0 : EuclideanSpace ℝ (Fin 2)) ∈ offroadControlBox := by
  simp [mem_offroadControlBox_iff]

/-- Convexity of `offroadControlBox`. -/
theorem convex_offroadControlBox : Convex ℝ offroadControlBox := by
  have h0 : Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) ⁻¹' Set.Icc (-1) 1) :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage _
  have h1 : Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) ⁻¹' Set.Icc (-1) 1) :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage _
  have heq : offroadControlBox =
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) ⁻¹' Set.Icc (-1) 1) ∩
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) ⁻¹' Set.Icc (-1) 1) := by ext u; rfl
  rw [heq]; exact h0.inter h1

/-- Compactness of `offroadControlBox`. -/
theorem isCompact_offroadControlBox : IsCompact offroadControlBox := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) := PiLp.homeomorph 2 (fun _ ↦ ℝ)
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpre : offroadControlBox = e ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext u
    simp only [mem_offroadControlBox_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact (Fin.forall_fin_two (p := fun i ↦ e u i ∈ Set.Icc (-1 : ℝ) 1)).symm
  rw [hpre]; exact e.isCompact_preimage.mpr hpi

/-- Closedness of `offroadControlBox`. -/
theorem isClosed_offroadControlBox : IsClosed offroadControlBox :=
  isCompact_offroadControlBox.isClosed

/-- Cost terms and speed readout for the off-road autonomous vehicle stage cost. -/
@[ext]
structure OffroadCostTerms (S : Type*) where
  /-- Cost-to-go heuristic toward the target waypoint. -/
  costToGo : S → ℝ
  /-- Terrain risk penalty evaluated along the wheel tracks. -/
  wheelRisk : S → ℝ
  /-- Terrain clearance risk penalty under the vehicle chassis. -/
  bodyRisk : S → ℝ
  /-- Penalty indicator for lethal untraversable obstacles. -/
  lethal : S → ℝ
  /-- Rollover hazard penalty. -/
  rollover : S → ℝ
  /-- Roll-angle magnitude penalty. -/
  roll : S → ℝ
  /-- Pitch-angle magnitude penalty. -/
  pitch : S → ℝ
  /-- Speed-tracking deviation penalty. -/
  speedCost : S → ℝ
  /-- Instantaneous longitudinal speed readout used to scale distance-proportional risk terms. -/
  speed : S → ℝ

/-- Estimated distance traveled over one discrete step `d̂ = v * dt`. -/
def offroadEstimatedDist (speedVal dt : ℝ) : ℝ := speedVal * dt

theorem offroadEstimatedDist_def (speedVal dt : ℝ) :
    offroadEstimatedDist speedVal dt = speedVal * dt := rfl

@[simp, grind =]
lemma offroadEstimatedDist_apply (speedVal dt : ℝ) :
    offroadEstimatedDist speedVal dt = speedVal * dt := rfl

/-- Off-road autonomous vehicle running stage cost. -/
def offroadStageCost {S : Type*} (C : OffroadCostTerms S) (dt : ℝ) (x : S) : ℝ :=
  C.costToGo x + offroadEstimatedDist (C.speed x) dt *
    (C.wheelRisk x + C.bodyRisk x + C.lethal x + C.rollover x + C.roll x + C.pitch x +
      C.speedCost x)

theorem offroadStageCost_def {S : Type*} (C : OffroadCostTerms S) (dt : ℝ) :
    offroadStageCost C dt = fun x ↦ C.costToGo x + offroadEstimatedDist (C.speed x) dt *
      (C.wheelRisk x + C.bodyRisk x + C.lethal x + C.rollover x + C.roll x + C.pitch x +
        C.speedCost x) := rfl

@[simp, grind =]
lemma offroadStageCost_apply {S : Type*} (C : OffroadCostTerms S) (dt : ℝ) (x : S) :
    offroadStageCost C dt x = C.costToGo x + offroadEstimatedDist (C.speed x) dt *
      (C.wheelRisk x + C.bodyRisk x + C.lethal x + C.rollover x + C.roll x + C.pitch x +
        C.speedCost x) := rfl

/-- Nonnegativity of `offroadStageCost` when `dt ≥ 0`, speed `≥ 0`, and all risk terms `≥ 0`. -/
theorem offroadStageCost_nonneg {S : Type*} (C : OffroadCostTerms S) {dt : ℝ} {x : S}
    (hdt : 0 ≤ dt) (hspeed : 0 ≤ C.speed x)
    (h1 : 0 ≤ C.costToGo x) (h2 : 0 ≤ C.wheelRisk x) (h3 : 0 ≤ C.bodyRisk x)
    (h4 : 0 ≤ C.lethal x) (h5 : 0 ≤ C.rollover x) (h6 : 0 ≤ C.roll x)
    (h7 : 0 ≤ C.pitch x) (h8 : 0 ≤ C.speedCost x) :
    0 ≤ offroadStageCost C dt x := by
  rw [offroadStageCost_apply, offroadEstimatedDist_apply]
  have hd : 0 ≤ C.speed x * dt := mul_nonneg hspeed hdt
  have hsum : 0 ≤ C.wheelRisk x + C.bodyRisk x + C.lethal x + C.rollover x + C.roll x +
      C.pitch x + C.speedCost x := by linarith
  exact add_nonneg h1 (mul_nonneg hd hsum)

/-- 6-dimensional off-road vehicle state `(x, y, v, roll, pitch, yaw)`. -/
abbrev OffroadVehicleState := EuclideanSpace ℝ (Fin 6)

/-- Concrete non-degenerate `OffroadCostTerms` instantiation on `OffroadVehicleState`. -/
def polarisOffroadCost (goalX goalY targetSpeed corridorHalfWidth rollLimit lethalPenalty : ℝ) :
    OffroadCostTerms OffroadVehicleState where
  costToGo x := (x 0 - goalX) ^ 2 + (x 1 - goalY) ^ 2
  wheelRisk x := (max 0 (|x 1| - corridorHalfWidth / 2)) ^ 2
  bodyRisk x := (x 3) ^ 2 + (x 4) ^ 2
  lethal x := if corridorHalfWidth < |x 1| then lethalPenalty else 0
  rollover x := max 0 (|x 3| - rollLimit)
  roll x := (x 3) ^ 2
  pitch x := (x 4) ^ 2
  speedCost x := (|x 2| - targetSpeed) ^ 2
  speed x := |x 2|

/-- Nonnegativity of `polarisOffroadCost` stage cost for `0 ≤ lethalPenalty` and `0 ≤ dt`. -/
theorem polarisOffroadStageCost_nonneg
    (goalX goalY targetSpeed corridorHalfWidth rollLimit lethalPenalty dt : ℝ)
    (hpen : 0 ≤ lethalPenalty) (hdt : 0 ≤ dt) (x : OffroadVehicleState) :
    0 ≤ offroadStageCost
      (polarisOffroadCost goalX goalY targetSpeed corridorHalfWidth rollLimit lethalPenalty)
      dt x := by
  refine offroadStageCost_nonneg _ hdt (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by dsimp [polarisOffroadCost]; split_ifs <;> linarith) (le_max_left _ _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _)

/-- Concrete off-corridor evaluation showing strictly positive `polarisOffroadCost`. -/
theorem witness_polarisOffroadStageCost_pos :
    let C := polarisOffroadCost 10 0 8 3 0.5 1000
    let x : OffroadVehicleState := WithLp.toLp 2 ![0, 4, 8, 0, 0, 0]
    100 ≤ offroadStageCost C (0.02 : ℝ) x := by
  intro C x
  have hx0 : x 0 = 0 := rfl; have hx1 : x 1 = 4 := rfl; have hx2 : x 2 = 8 := rfl
  have hx3 : x 3 = 0 := rfl; have hx4 : x 4 = 0 := rfl
  simp only [offroadStageCost_apply, offroadEstimatedDist_apply, C, polarisOffroadCost,
    hx0, hx1, hx2, hx3, hx4]
  norm_num

/-! #### Actuator-Lag Accumulator Variance: Uncorrelated vs Low-Frequency DC Sampling -/

/-- One-step scalar accumulator transition `s + u * dt`. -/
def scalarAccumulatorStep (dt : ℝ) (_ : ℕ) (s u : ℝ) : ℝ := s + u * dt

theorem scalarAccumulatorStep_def (dt : ℝ) :
    scalarAccumulatorStep dt = fun _ s u ↦ s + u * dt := rfl

@[simp, grind =]
lemma scalarAccumulatorStep_apply (dt : ℝ) (t : ℕ) (s u : ℝ) :
    scalarAccumulatorStep dt t s u = s + u * dt := rfl

/-- Discrete-time accumulator trajectory `s_{t+1} = s_t + u_t * dt` from `s₀`. -/
def scalarAccumulator (dt s₀ : ℝ) (u : ℕ → ℝ) (T : ℕ) : ℝ :=
  Dynamics.stateRollout (scalarAccumulatorStep dt) s₀ u T

theorem scalarAccumulator_def (dt s₀ : ℝ) (u : ℕ → ℝ) :
    scalarAccumulator dt s₀ u = Dynamics.stateRollout (scalarAccumulatorStep dt) s₀ u := rfl

@[simp, grind =]
lemma scalarAccumulator_zero (dt s₀ : ℝ) (u : ℕ → ℝ) :
    scalarAccumulator dt s₀ u 0 = s₀ := Dynamics.stateRollout_zero _ _ _

@[simp, grind =]
lemma scalarAccumulator_succ (dt s₀ : ℝ) (u : ℕ → ℝ) (T : ℕ) :
    scalarAccumulator dt s₀ u (T + 1) = scalarAccumulator dt s₀ u T + u T * dt := by
  change Dynamics.stateRollout (scalarAccumulatorStep dt) s₀ u (T + 1) =
    Dynamics.stateRollout (scalarAccumulatorStep dt) s₀ u T + u T * dt
  rw [Dynamics.stateRollout_succ, scalarAccumulatorStep_apply]

/-- Closed-form sum `s₀ + ∑ t ∈ range T, u t * dt` for `scalarAccumulator`. -/
theorem scalarAccumulator_eq_sum (dt s₀ : ℝ) (u : ℕ → ℝ) (T : ℕ) :
    scalarAccumulator dt s₀ u T = s₀ + ∑ t ∈ Finset.range T, u t * dt := by
  induction T with
  | zero => simp
  | succ T ih => rw [scalarAccumulator_succ, ih, Finset.sum_range_succ]; ring

/-- Closed-form evaluation of `scalarAccumulator` on a constant input `z`. -/
theorem scalarAccumulator_const (dt s₀ z : ℝ) (T : ℕ) :
    scalarAccumulator dt s₀ (fun _ ↦ z) T = s₀ + (T : ℝ) * dt * z := by
  rw [scalarAccumulator_eq_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Uncorrelated accumulator variance**: pairwise independent square-integrable inputs `u t` of
variance `σ ^ 2` produce accumulator variance `(T : ℝ) * dt ^ 2 * σ ^ 2`. -/
theorem variance_scalarAccumulator_uncorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (dt s₀ σ : ℝ) (T : ℕ) (u : ℕ → Ω → ℝ)
    (hu_mem : ∀ t < T, MemLp (u t) 2 P)
    (hu_indep : Pairwise fun i j : Fin T ↦ IndepFun (u i) (u j) P)
    (hu_var : ∀ t < T, Var[u t; P] = σ ^ 2) :
    Var[fun ω ↦ scalarAccumulator dt s₀ (fun t ↦ u t ω) T; P] = (T : ℝ) * dt ^ 2 * σ ^ 2 := by
  have hfun : (fun ω ↦ scalarAccumulator dt s₀ (fun t ↦ u t ω) T) =
      fun ω ↦ s₀ + ∑ t : Fin T, dt * u t ω := by
    ext ω; rw [scalarAccumulator_eq_sum, ← Fin.sum_univ_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsum_asm : AEStronglyMeasurable (fun ω ↦ ∑ t : Fin T, dt * u t ω) P := by
    have hmem : MemLp (fun ω ↦ ∑ t : Fin T, dt * u t ω) 2 P := by
      have hm := memLp_finsetSum' (Finset.univ : Finset (Fin T))
        fun i _ ↦ (hu_mem i.val i.isLt).const_mul dt
      convert hm using 1; ext ω; simp only [Finset.sum_apply]
    exact hmem.aestronglyMeasurable
  rw [hfun, variance_const_add hsum_asm]
  rw [TauCeti.Probability.variance_weighted_coordinate_sum (fun _ : Fin T ↦ dt)
    (fun i ↦ hu_mem i.val i.isLt) hu_indep]
  have hsum : ∑ i : Fin T, dt ^ 2 * Var[u i; P] = ∑ _i : Fin T, dt ^ 2 * σ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hu_var i.val i.isLt]
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **Low-frequency DC-concentrated accumulator variance**: holding a single draw `z` of variance
`σ ^ 2` yields accumulator variance `(T : ℝ) ^ 2 * dt ^ 2 * σ ^ 2`. -/
theorem variance_scalarAccumulator_dc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (dt s₀ σ : ℝ) (T : ℕ) (z : Ω → ℝ)
    (hz_meas : AEStronglyMeasurable z P) (hz_var : Var[z; P] = σ ^ 2) :
    Var[fun ω ↦ scalarAccumulator dt s₀ (fun _ ↦ z ω) T; P] = (T : ℝ) ^ 2 * dt ^ 2 * σ ^ 2 := by
  have hfun : (fun ω ↦ scalarAccumulator dt s₀ (fun _ ↦ z ω) T) =
      fun ω ↦ s₀ + ((T : ℝ) * dt) * z ω := by
    ext ω; rw [scalarAccumulator_const]
  rw [hfun, variance_const_add (hz_meas.const_mul _), variance_const_mul, hz_var]; ring

/-- Exact factor-of-`T` ratio between DC-concentrated and uncorrelated accumulator variances. -/
theorem variance_scalarAccumulator_dc_eq_mul_uncorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (dt s₀ σ : ℝ) (T : ℕ) (u : ℕ → Ω → ℝ) (z : Ω → ℝ)
    (hu_mem : ∀ t < T, MemLp (u t) 2 P)
    (hu_indep : Pairwise fun i j : Fin T ↦ IndepFun (u i) (u j) P)
    (hu_var : ∀ t < T, Var[u t; P] = σ ^ 2)
    (hz_meas : AEStronglyMeasurable z P) (hz_var : Var[z; P] = σ ^ 2) :
    Var[fun ω ↦ scalarAccumulator dt s₀ (fun _ ↦ z ω) T; P] =
      (T : ℝ) * Var[fun ω ↦ scalarAccumulator dt s₀ (fun t ↦ u t ω) T; P] := by
  rw [variance_scalarAccumulator_dc dt s₀ σ T z hz_meas hz_var,
    variance_scalarAccumulator_uncorr dt s₀ σ T u hu_mem hu_indep hu_var]; ring

/-- For `T ≥ 2`, `dt ≠ 0`, and `σ ≠ 0`, constant-sign DC trajectories have strictly larger
accumulator variance than uncorrelated noise of equal marginal variance `σ ^ 2`. -/
theorem variance_scalarAccumulator_uncorr_lt_dc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (dt s₀ σ : ℝ) {T : ℕ} (hT : 2 ≤ T) (hdt : dt ≠ 0) (hσ : σ ≠ 0)
    (u : ℕ → Ω → ℝ) (z : Ω → ℝ)
    (hu_mem : ∀ t < T, MemLp (u t) 2 P)
    (hu_indep : Pairwise fun i j : Fin T ↦ IndepFun (u i) (u j) P)
    (hu_var : ∀ t < T, Var[u t; P] = σ ^ 2)
    (hz_meas : AEStronglyMeasurable z P) (hz_var : Var[z; P] = σ ^ 2) :
    Var[fun ω ↦ scalarAccumulator dt s₀ (fun t ↦ u t ω) T; P] <
      Var[fun ω ↦ scalarAccumulator dt s₀ (fun _ ↦ z ω) T; P] := by
  rw [variance_scalarAccumulator_uncorr dt s₀ σ T u hu_mem hu_indep hu_var,
    variance_scalarAccumulator_dc dt s₀ σ T z hz_meas hz_var]
  have hT_gt : (1 : ℝ) < T := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hT
  have hbase : 0 < (T : ℝ) * dt ^ 2 * σ ^ 2 := by positivity
  calc
    (T : ℝ) * dt ^ 2 * σ ^ 2 = 1 * ((T : ℝ) * dt ^ 2 * σ ^ 2) := (one_mul _).symm
    _ < (T : ℝ) * ((T : ℝ) * dt ^ 2 * σ ^ 2) := mul_lt_mul_of_pos_right hT_gt hbase
    _ = (T : ℝ) ^ 2 * dt ^ 2 * σ ^ 2 := by ring

/-- Frequency-domain variance profile concentrating energy `(T : ℝ) ^ 2 * σ ^ 2` into DC mode `0`.
-/
def dcSpectrumProfile (T : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then (T : ℝ) ^ 2 * σ ^ 2 else 0

/-- Every entry of the circulant spectral covariance under `dcSpectrumProfile` equals `σ ^ 2`. -/
theorem hermitianSpectralCov_dcSpectrumProfile_eq {T : ℕ} (hT : T ≠ 0) (σ : ℝ) (s t : Fin T) :
    ZMod.hermitianSpectralCov T (dcSpectrumProfile T σ) s t = σ ^ 2 := by
  rw [ZMod.hermitianSpectralCov_apply]
  have hsum : ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), dcSpectrumProfile T σ n *
      Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnz : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
    simp [dcSpectrumProfile, hnz]
  have hnyq : (if Even T then dcSpectrumProfile T σ (T / 2) *
      (-1 : ℝ) ^ (t.val + s.val) else 0) = 0 := by
    split_ifs with hTe
    · obtain ⟨k, rfl⟩ := hTe; have hdiv : (k + k) / 2 ≠ 0 := by omega
      simp [dcSpectrumProfile, hdiv]
    · rfl
  have h0 : dcSpectrumProfile T σ 0 = (T : ℝ) ^ 2 * σ ^ 2 := by simp [dcSpectrumProfile]
  have hT_cast : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  rw [hsum, hnyq, h0, mul_zero, add_zero, add_zero, _root_.zpow_neg, zpow_two, inv_mul_eq_div]
  field_simp

private lemma dcSpectrumProfile_nonneg (T : ℕ) (σ : ℝ) (n : ℕ) :
    0 ≤ dcSpectrumProfile T σ n := by
  dsimp [dcSpectrumProfile]; split_ifs <;> [positivity; exact le_rfl]

/-- Helper accumulating a finite-horizon `EuclideanSpace ℝ (Fin T)` vector with step `dt`. -/
def euclideanAccumulator {T : ℕ} (dt : ℝ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ t : Fin T, dt * x t

theorem euclideanAccumulator_def {T : ℕ} (dt : ℝ) :
    euclideanAccumulator (T := T) dt = fun x ↦ ∑ t : Fin T, dt * x t := rfl

@[simp, grind =]
lemma euclideanAccumulator_apply {T : ℕ} (dt : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    euclideanAccumulator dt x = ∑ t : Fin T, dt * x t := rfl

/-- **Gaussian spectral synthesis vs uncorrelated Gaussian accumulator variance**: for `T ≠ 0`,
both `μ_DC` and `μ_uncorr` have coordinate variance `σ ^ 2`, while `euclideanAccumulator dt` has
variance `(T : ℝ) ^ 2 * dt ^ 2 * σ ^ 2` under `μ_DC` vs `(T : ℝ) * dt ^ 2 * σ ^ 2` under
`μ_uncorr`. -/
theorem variance_accumulator_hermitianSynth_dc {T : ℕ} (hT : T ≠ 0) (dt σ : ℝ) :
    let μ_DC :=
      (multivariateGaussian 0
        (Matrix.diagonal (ZMod.packHermitianVar T (dcSpectrumProfile T σ)))).map
        (ZMod.hermitianSynthMatrix T).toEuclideanLin
    let μ_uncorr := multivariateGaussian (0 : EuclideanSpace ℝ (Fin T)) (σ ^ 2 • (1 : Matrix _ _ ℝ))
    (∀ t : Fin T, Var[fun x ↦ x t; μ_DC] = σ ^ 2) ∧
      (∀ t : Fin T, Var[fun x ↦ x t; μ_uncorr] = σ ^ 2) ∧
      Var[euclideanAccumulator dt; μ_DC] = (T : ℝ) ^ 2 * dt ^ 2 * σ ^ 2 ∧
      Var[euclideanAccumulator dt; μ_uncorr] = (T : ℝ) * dt ^ 2 * σ ^ 2 := by
  intro μ_DC μ_uncorr
  have hv : ∀ n, 0 ≤ dcSpectrumProfile T σ n := dcSpectrumProfile_nonneg T σ
  have hS_dc : (ZMod.hermitianSpectralCovMatrix T (dcSpectrumProfile T σ)).PosSemidef :=
    posSemidef_hermitianSpectralCovMatrix T hv
  have hS_un : (σ ^ 2 • (1 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hDC_eq : μ_DC =
      multivariateGaussian 0 (ZMod.hermitianSpectralCovMatrix T (dcSpectrumProfile T σ)) := by
    simpa [μ_DC] using map_hermitianSynth_multivariateGaussian T 0 hv
  let L : Matrix (Fin 1) (Fin T) ℝ := Matrix.of (fun _ _ ↦ dt)
  have hacc (x : EuclideanSpace ℝ (Fin T)) :
      euclideanAccumulator dt x = (L.toEuclideanLin x) 0 := by
    simp [euclideanAccumulator, L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hDC_push : μ_DC.map (fun x ↦ (L.toEuclideanLin x : EuclideanSpace ℝ (Fin 1))) =
      multivariateGaussian 0 (L * ZMod.hermitianSpectralCovMatrix T (dcSpectrumProfile T σ) *
        L.transpose) := by
    rw [hDC_eq]; simpa using TauCeti.Probability.map_affine_multivariateGaussian 0 hS_dc L 0
  have hUn_push : μ_uncorr.map (fun x ↦ (L.toEuclideanLin x : EuclideanSpace ℝ (Fin 1))) =
      multivariateGaussian 0 (L * (σ ^ 2 • (1 : Matrix (Fin T) (Fin T) ℝ)) * L.transpose) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian 0 hS_un L 0
  have hDC_var : Var[euclideanAccumulator dt; μ_DC] = (T : ℝ) ^ 2 * dt ^ 2 * σ ^ 2 := by
    have hcomp : euclideanAccumulator dt =
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘ (fun x ↦ L.toEuclideanLin x) := by
      ext x; exact hacc x
    rw [hcomp, ← variance_map (by fun_prop) (by fun_prop), hDC_push]
    have hLSL : (L * ZMod.hermitianSpectralCovMatrix T (dcSpectrumProfile T σ) *
        L.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_dc.mul_mul_conjTranspose_same L
    rw [variance_eval_multivariateGaussian hLSL 0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply,
      ZMod.hermitianSpectralCovMatrix_apply, hermitianSpectralCov_dcSpectrumProfile_eq hT σ]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hUn_var : Var[euclideanAccumulator dt; μ_uncorr] = (T : ℝ) * dt ^ 2 * σ ^ 2 := by
    have hcomp : euclideanAccumulator dt =
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘ (fun x ↦ L.toEuclideanLin x) := by
      ext x; exact hacc x
    rw [hcomp, ← variance_map (by fun_prop) (by fun_prop), hUn_push]
    have hLSL : (L * (σ ^ 2 • (1 : Matrix (Fin T) (Fin T) ℝ)) * L.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_un.mul_mul_conjTranspose_same L
    rw [variance_eval_multivariateGaussian hLSL 0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, L, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, hDC_var, hUn_var⟩
  · rw [variance_eval_hermitianSynth T 0 hv t, hermitianSpectralCov_dcSpectrumProfile_eq hT σ]
  · rw [variance_eval_multivariateGaussian hS_un t]; simp

end OffroadPlatform

/-! ### Section 3: Simulated Quadrotor Model (13D State, Angular-Rate Response, Eq. (20) Cost) -/

section QuadrotorModel

/-- 13-dimensional quadrotor state `{p_x, p_y, p_z, v_x, v_y, v_z, q_w, q_x, q_y, q_z, ω_x, ω_y,
ω_z}`. -/
abbrev QuadrotorState := EuclideanSpace ℝ (Fin 13)
/-- 4-dimensional quadrotor control `(ω_cmd_x, ω_cmd_y, ω_cmd_z, c)`. -/
abbrev QuadrotorControl := EuclideanSpace ℝ (Fin 4)
/-- Extract 3D position `(p_x, p_y, p_z)` from `QuadrotorState`. -/
def quadPos (x : QuadrotorState) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ x ⟨i.val, by omega⟩)
@[simp, grind =] lemma quadPos_apply (x : QuadrotorState) (i : Fin 3) :
    quadPos x i = x ⟨i.val, by omega⟩ := rfl
/-- Extract 3D linear velocity `(v_x, v_y, v_z)` from `QuadrotorState`. -/
def quadVel (x : QuadrotorState) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ x ⟨i.val + 3, by omega⟩)
@[simp, grind =] lemma quadVel_apply (x : QuadrotorState) (i : Fin 3) :
    quadVel x i = x ⟨i.val + 3, by omega⟩ := rfl
/-- Extract orientation quaternion `(q_w, q_x, q_y, q_z)` from `QuadrotorState`. -/
def quadQuat (x : QuadrotorState) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i : Fin 4 ↦ x ⟨i.val + 6, by omega⟩)
@[simp, grind =] lemma quadQuat_apply (x : QuadrotorState) (i : Fin 4) :
    quadQuat x i = x ⟨i.val + 6, by omega⟩ := rfl
/-- Extract 3D angular rates `(ω_x, ω_y, ω_z)` from `QuadrotorState`. -/
def quadOmega (x : QuadrotorState) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ x ⟨i.val + 10, by omega⟩)
@[simp, grind =] lemma quadOmega_apply (x : QuadrotorState) (i : Fin 3) :
    quadOmega x i = x ⟨i.val + 10, by omega⟩ := rfl
/-- Extract 3D commanded angular rates from `QuadrotorControl`. -/
def quadCmdOmega (u : QuadrotorControl) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ u ⟨i.val, by omega⟩)
@[simp, grind =] lemma quadCmdOmega_apply (u : QuadrotorControl) (i : Fin 3) :
    quadCmdOmega u i = u ⟨i.val, by omega⟩ := rfl
/-- Extract commanded thrust scalar `c` from `QuadrotorControl`. -/
def quadCmdThrust (u : QuadrotorControl) : ℝ := u 3
@[simp, grind =] lemma quadCmdThrust_apply (u : QuadrotorControl) : quadCmdThrust u = u 3 := rfl

/-- Continuity of `quadPos`. -/
lemma continuous_quadPos : Continuous quadPos :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun (i : Fin 3) ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin 13)).continuous)

/-- Continuity of `quadVel`. -/
lemma continuous_quadVel : Continuous quadVel :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun (i : Fin 3) ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 3, by omega⟩ : Fin 13)).continuous)

/-- Continuity of `quadQuat`. -/
lemma continuous_quadQuat : Continuous quadQuat :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun (i : Fin 4) ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 6, by omega⟩ : Fin 13)).continuous)

/-- Continuity of `quadOmega`. -/
lemma continuous_quadOmega : Continuous quadOmega :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun (i : Fin 3) ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 10, by omega⟩ : Fin 13)).continuous)

/-- First-order angular-rate actuator derivative `(1 / τ) • (ω_cmd - ω)` with time constant `τ`.
-/
def firstOrderRateDeriv (τ : ℝ) (ω ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / τ) • (ω_cmd - ω)

theorem firstOrderRateDeriv_def (τ : ℝ) :
    firstOrderRateDeriv τ = fun ω ω_cmd ↦ (1 / τ) • (ω_cmd - ω) := rfl

@[simp, grind =]
lemma firstOrderRateDeriv_apply (τ : ℝ) (ω ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    firstOrderRateDeriv τ ω ω_cmd = (1 / τ) • (ω_cmd - ω) := rfl

/-- Explicit Euler discretization of the first-order angular-rate response with step `dt`. -/
def firstOrderRateEulerStep (τ dt : ℝ) (ω ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ω + dt • firstOrderRateDeriv τ ω ω_cmd

theorem firstOrderRateEulerStep_def (τ dt : ℝ) :
    firstOrderRateEulerStep τ dt = fun ω ω_cmd ↦ ω + dt • firstOrderRateDeriv τ ω ω_cmd := rfl

@[simp, grind =]
lemma firstOrderRateEulerStep_apply (τ dt : ℝ) (ω ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    firstOrderRateEulerStep τ dt ω ω_cmd = ω + dt • firstOrderRateDeriv τ ω ω_cmd := rfl

/-- Exact difference identity for `firstOrderRateEulerStep`. -/
theorem firstOrderRateEulerStep_sub_eq (τ dt : ℝ) (ω₁ ω₂ ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    firstOrderRateEulerStep τ dt ω₁ ω_cmd - firstOrderRateEulerStep τ dt ω₂ ω_cmd =
      (1 - dt / τ) • (ω₁ - ω₂) := by
  simp only [firstOrderRateEulerStep_apply, firstOrderRateDeriv_apply, smul_smul, sub_smul,
    one_smul, smul_sub]
  rw [show dt * (1 / τ) = dt / τ by ring]; abel

/-- Norm identity for differences under `firstOrderRateEulerStep`. -/
theorem norm_firstOrderRateEulerStep_sub (τ dt : ℝ) (ω₁ ω₂ ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    ‖firstOrderRateEulerStep τ dt ω₁ ω_cmd - firstOrderRateEulerStep τ dt ω₂ ω_cmd‖ =
      |1 - dt / τ| * ‖ω₁ - ω₂‖ := by
  rw [firstOrderRateEulerStep_sub_eq, norm_smul, Real.norm_eq_abs]

private lemma abs_one_sub_div_lt_one {τ dt : ℝ} (hdt : 0 < dt) (hτ : dt < 2 * τ) :
    |1 - dt / τ| < 1 := by
  have hτ_pos : 0 < τ := by linarith
  have hdiv_pos : 0 < dt / τ := div_pos hdt hτ_pos
  have hdiv_lt : dt / τ < 2 := (div_lt_iff₀ hτ_pos).mpr hτ
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Discrete Euler contraction for the first-order angular-rate actuator on `0 < dt < 2 * τ`. -/
theorem contractingWith_firstOrderRateEulerStep {τ dt : ℝ} (hdt : 0 < dt) (hτ : dt < 2 * τ)
    (ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    ContractingWith ⟨|1 - dt / τ|, abs_nonneg _⟩
      (fun ω ↦ firstOrderRateEulerStep τ dt ω ω_cmd) := by
  refine ⟨abs_one_sub_div_lt_one hdt hτ, LipschitzWith.of_dist_le_mul fun ω₁ ω₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, norm_firstOrderRateEulerStep_sub]; rfl

/-- Closed-form tracking error along a constant-command Euler rollout:
`ω_k - ω_cmd = (1 - dt / τ) ^ k • (ω₀ - ω_cmd)`. -/
theorem firstOrderRateEulerStep_rollout_sub_cmd (τ dt : ℝ)
    (ω₀ ω_cmd : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    Dynamics.stateRollout (fun _ ω c ↦ firstOrderRateEulerStep τ dt ω c) ω₀ (fun _ ↦ ω_cmd) k -
        ω_cmd =
      (1 - dt / τ) ^ k • (ω₀ - ω_cmd) := by
  induction k with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ k ih =>
    rw [Dynamics.stateRollout_succ]
    set ωk := Dynamics.stateRollout (fun _ ω c ↦ firstOrderRateEulerStep τ dt ω c) ω₀
      (fun _ ↦ ω_cmd) k
    have hstep : firstOrderRateEulerStep τ dt ωk ω_cmd - ω_cmd =
        (1 - dt / τ) • (ωk - ω_cmd) := by
      simp only [firstOrderRateEulerStep_apply, firstOrderRateDeriv_apply, smul_smul, sub_smul,
        one_smul, smul_sub]
      rw [show dt * (1 / τ) = dt / τ by ring]; abel
    rw [hstep, ih, smul_smul, pow_succ']

/-- At the Flightmare quadrotor parameters `τ = 0.25`, `dt = 0.01`, `firstOrderRateEulerStep`
contracts with exact factor `24 / 25`. -/
theorem quadrotor_rate_contraction_paper_params (ω_cmd : EuclideanSpace ℝ (Fin 3)) :
    ContractingWith (24 / 25 : ℝ≥0) (fun ω ↦ firstOrderRateEulerStep 0.25 0.01 ω ω_cmd) := by
  have hc := contractingWith_firstOrderRateEulerStep (τ := 0.25) (dt := 0.01)
    (by norm_num) (by norm_num) ω_cmd
  have hval : (⟨|1 - (0.01 : ℝ) / 0.25|, abs_nonneg _⟩ : ℝ≥0) = (24 / 25 : ℝ≥0) := by
    ext; norm_num
  simpa only [hval] using hc

/-- Seven-term weighted stage cost specification for the simulated quadrotor. -/
@[ext]
structure QuadrotorCostComponents where
  /-- Weights `a 0, ..., a 6` for the seven cost components. -/
  a : Fin 7 → ℝ
  /-- Heading alignment cost. -/
  heading : QuadrotorState → ℝ
  /-- Altitude tracking cost. -/
  height : QuadrotorState → ℝ
  /-- Ground-speed tracking cost. -/
  speed : QuadrotorState → ℝ
  /-- Thrust-axis vertical stabilization cost. -/
  stabilize : QuadrotorState → ℝ
  /-- Gate collision penalty. -/
  gateCrash : QuadrotorState → ℝ
  /-- Distance to next waypoint / gate. -/
  waypoint : QuadrotorState → ℝ
  /-- Cross-track path error. -/
  path : QuadrotorState → ℝ

/-- Weighted seven-term quadrotor running stage cost. -/
def quadrotorStageCost (C : QuadrotorCostComponents) (x : QuadrotorState) : ℝ :=
  C.a 0 * C.heading x + C.a 1 * C.height x + C.a 2 * C.speed x +
    C.a 3 * C.stabilize x + C.a 4 * C.gateCrash x +
    C.a 5 * C.waypoint x + C.a 6 * C.path x

theorem quadrotorStageCost_def (C : QuadrotorCostComponents) :
    quadrotorStageCost C = fun x ↦
      C.a 0 * C.heading x + C.a 1 * C.height x + C.a 2 * C.speed x +
        C.a 3 * C.stabilize x + C.a 4 * C.gateCrash x +
        C.a 5 * C.waypoint x + C.a 6 * C.path x := rfl

@[simp, grind =]
lemma quadrotorStageCost_apply (C : QuadrotorCostComponents) (x : QuadrotorState) :
    quadrotorStageCost C x =
      C.a 0 * C.heading x + C.a 1 * C.height x + C.a 2 * C.speed x +
        C.a 3 * C.stabilize x + C.a 4 * C.gateCrash x +
        C.a 5 * C.waypoint x + C.a 6 * C.path x := rfl

/-- Nonnegativity of `quadrotorStageCost` when all weights `a i` and component costs are
nonnegative. -/
theorem quadrotorStageCost_nonneg (C : QuadrotorCostComponents) {x : QuadrotorState}
    (ha : ∀ i, 0 ≤ C.a i)
    (h0 : 0 ≤ C.heading x) (h1 : 0 ≤ C.height x) (h2 : 0 ≤ C.speed x)
    (h3 : 0 ≤ C.stabilize x) (h4 : 0 ≤ C.gateCrash x) (h5 : 0 ≤ C.waypoint x)
    (h6 : 0 ≤ C.path x) :
    0 ≤ quadrotorStageCost C x := by
  rw [quadrotorStageCost_apply]
  linarith [mul_nonneg (ha 0) h0, mul_nonneg (ha 1) h1, mul_nonneg (ha 2) h2,
    mul_nonneg (ha 3) h3, mul_nonneg (ha 4) h4, mul_nonneg (ha 5) h5, mul_nonneg (ha 6) h6]

/-- Concrete non-degenerate geometric instantiation of `QuadrotorCostComponents` matching the
Flightmare gate-racing task (`2 m` height, `9 m/s` speed, vertical quaternion tilt). -/
def flightmareQuadrotorCost (a : Fin 7 → ℝ) (gatePos : EuclideanSpace ℝ (Fin 3))
    (gateDepth gateRadius crashPenalty : ℝ) : QuadrotorCostComponents where
  a := a
  heading x := ‖quadVel x‖ * ‖gatePos - quadPos x‖ - ⟪quadVel x, gatePos - quadPos x⟫_ℝ
  height x := (quadPos x 2 - 2) ^ 2
  speed x := (‖quadVel x‖ - 9) ^ 2
  stabilize x := 2 * (quadQuat x 1 ^ 2 + quadQuat x 2 ^ 2)
  gateCrash x :=
    if |quadPos x 0 - gatePos 0| ≤ gateDepth ∧
        gateRadius ^ 2 ≤ (quadPos x 1 - gatePos 1) ^ 2 + (quadPos x 2 - gatePos 2) ^ 2
    then crashPenalty else 0
  waypoint x := ‖quadPos x - gatePos‖ ^ 2
  path x := (quadPos x 1 - gatePos 1) ^ 2 + (quadPos x 2 - gatePos 2) ^ 2

/-- Nonnegativity of `quadrotorStageCost` for `flightmareQuadrotorCost`. -/
theorem quadrotorStageCost_flightmare_nonneg (a : Fin 7 → ℝ)
    (gatePos : EuclideanSpace ℝ (Fin 3)) (gateDepth gateRadius crashPenalty : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hcrash : 0 ≤ crashPenalty) (x : QuadrotorState) :
    0 ≤ quadrotorStageCost
      (flightmareQuadrotorCost a gatePos gateDepth gateRadius crashPenalty) x := by
  refine quadrotorStageCost_nonneg _ ha (sub_nonneg.mpr (real_inner_le_norm _ _)) (sq_nonneg _)
    (sq_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (by change 0 ≤ if _ then crashPenalty else 0; split_ifs <;> [exact hcrash; exact le_rfl])
    (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Measurability of `quadrotorStageCost` for the Flightmare geometric cost model. -/
theorem measurable_flightmareQuadrotorStageCost (a : Fin 7 → ℝ)
    (gatePos : EuclideanSpace ℝ (Fin 3)) (gateDepth gateRadius crashPenalty : ℝ) :
    Measurable
      (quadrotorStageCost
        (flightmareQuadrotorCost a gatePos gateDepth gateRadius crashPenalty)) := by
  let C := flightmareQuadrotorCost a gatePos gateDepth gateRadius crashPenalty
  have hpos : Measurable quadPos := continuous_quadPos.measurable
  have hvel : Measurable quadVel := continuous_quadVel.measurable
  have hquat : Measurable quadQuat := continuous_quadQuat.measurable
  have hcoordPos : ∀ i : Fin 3, Measurable (fun x : QuadrotorState ↦ quadPos x i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp hpos
  have hcoordQuat : ∀ i : Fin 4, Measurable (fun x : QuadrotorState ↦ quadQuat x i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp hquat
  have h0 : Measurable C.heading :=
    (hvel.norm.mul (measurable_const.sub hpos).norm).sub
      (continuous_inner.measurable.comp (hvel.prodMk (measurable_const.sub hpos)))
  have h1 : Measurable C.height := ((hcoordPos 2).sub measurable_const).pow_const 2
  have h2 : Measurable C.speed := (hvel.norm.sub measurable_const).pow_const 2
  have h3 : Measurable C.stabilize :=
    (((hcoordQuat 1).pow_const 2).add ((hcoordQuat 2).pow_const 2)).const_mul 2
  have h4 : Measurable C.gateCrash := by
    have hs1 : MeasurableSet {x : QuadrotorState | |quadPos x 0 - gatePos 0| ≤ gateDepth} :=
      measurableSet_le (continuous_abs.measurable.comp ((hcoordPos 0).sub measurable_const))
        measurable_const
    have hs2 : MeasurableSet {x : QuadrotorState |
        gateRadius ^ 2 ≤ (quadPos x 1 - gatePos 1) ^ 2 + (quadPos x 2 - gatePos 2) ^ 2} :=
      measurableSet_le measurable_const
        ((((hcoordPos 1).sub measurable_const).pow_const 2).add
          (((hcoordPos 2).sub measurable_const).pow_const 2))
    exact Measurable.ite (hs1.inter hs2) measurable_const measurable_const
  have h5 : Measurable C.waypoint := (hpos.sub measurable_const).norm.pow_const 2
  have h6 : Measurable C.path :=
    (((hcoordPos 1).sub measurable_const).pow_const 2).add
      (((hcoordPos 2).sub measurable_const).pow_const 2)
  change Measurable (fun x ↦ a 0 * _ + a 1 * _ + a 2 * _ + a 3 * _ + a 4 * _ + a 5 * _ + a 6 * _)
  exact (((((((h0.const_mul (a 0)).add (h1.const_mul (a 1))).add
    (h2.const_mul (a 2))).add (h3.const_mul (a 3))).add
    (h4.const_mul (a 4))).add (h5.const_mul (a 5))).add (h6.const_mul (a 6)))

/-- Concrete zero-cost target witness for `flightmareQuadrotorCost`. -/
theorem witness_flightmareQuadrotorCost_target (a : Fin 7 → ℝ) :
    let gatePos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 0, 2]
    let x : QuadrotorState := WithLp.toLp 2 ![10, 0, 2, 9, 0, 0, 1, 0, 0, 0, 0, 0, 0]
    quadrotorStageCost (flightmareQuadrotorCost a gatePos 0.2 1 100) x = 0 := by
  intro gatePos x
  have hp : quadPos x = gatePos := by ext i; fin_cases i <;> rfl
  have hvnorm : ‖quadVel x‖ = 9 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 3, ‖quadVel x i‖ ^ 2 = 9 ^ 2 := by
      rw [Fin.sum_univ_three]; norm_num [quadVel, x]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hq1 : quadQuat x 1 = 0 := rfl; have hq2 : quadQuat x 2 = 0 := rfl
  have hg0 : gatePos 0 = 10 := rfl; have hg1 : gatePos 1 = 0 := rfl; have hg2 : gatePos 2 = 2 := rfl
  simp only [quadrotorStageCost_apply, flightmareQuadrotorCost, hp, sub_self, norm_zero,
    inner_zero_right, mul_zero, hvnorm, hg0, hg1, hg2, hq1, hq2]
  norm_num

end QuadrotorModel

/-! ### Section 4: Double Integrator Benchmark & Smooth-MPPI Rescaling -/

section DoubleIntegrator

/-- 2-dimensional double-integrator state `(position, velocity)`. -/
abbrev DoubleIntegratorState := EuclideanSpace ℝ (Fin 2)

/-- Continuous-time double-integrator vector field `(x₀, x₁), u ↦ (x₁, u₀)`. -/
def doubleIntegratorF (x : DoubleIntegratorState) (u : EuclideanSpace ℝ (Fin 1)) :
    DoubleIntegratorState :=
  WithLp.toLp 2 ![x 1, u 0]

theorem doubleIntegratorF_def :
    doubleIntegratorF = fun (x : DoubleIntegratorState) (u : EuclideanSpace ℝ (Fin 1)) ↦
      WithLp.toLp 2 ![x 1, u 0] := rfl

@[simp, grind =]
lemma doubleIntegratorF_zero (x : DoubleIntegratorState) (u : EuclideanSpace ℝ (Fin 1)) :
    doubleIntegratorF x u 0 = x 1 := rfl

@[simp, grind =]
lemma doubleIntegratorF_one (x : DoubleIntegratorState) (u : EuclideanSpace ℝ (Fin 1)) :
    doubleIntegratorF x u 1 = u 0 := rfl

/-- Difference formula for `doubleIntegratorF` in state `x`. -/
theorem doubleIntegratorF_sub_eq (x₁ x₂ : DoubleIntegratorState) (u : EuclideanSpace ℝ (Fin 1)) :
    doubleIntegratorF x₁ u - doubleIntegratorF x₂ u = WithLp.toLp 2 ![x₁ 1 - x₂ 1, 0] := by
  ext i; fin_cases i <;> simp

/-- `doubleIntegratorF` is uniformly `1`-Lipschitz in the state variable `x`. -/
theorem norm_doubleIntegratorF_sub_le (x₁ x₂ : DoubleIntegratorState)
    (u : EuclideanSpace ℝ (Fin 1)) :
    ‖doubleIntegratorF x₁ u - doubleIntegratorF x₂ u‖ ≤ 1 * ‖x₁ - x₂‖ := by
  rw [one_mul, doubleIntegratorF_sub_eq]
  have h1 : ‖WithLp.toLp 2 ![x₁ 1 - x₂ 1, 0]‖ = |x₁ 1 - x₂ 1| := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  rw [h1]
  simpa using PiLp.norm_apply_le (x₁ - x₂) (1 : Fin 2)

/-- Joint continuity of `doubleIntegratorF`. -/
theorem continuous_doubleIntegratorF :
    Continuous (fun p : DoubleIntegratorState × EuclideanSpace ℝ (Fin 1) ↦
      doubleIntegratorF p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).comp continuous_fst
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).comp continuous_snd

/-- Initial state `(-9, 0)` of the double-integrator benchmark. -/
def doubleIntegratorInit : DoubleIntegratorState := WithLp.toLp 2 ![-9, 0]

/-- Goal state `(-4, 0)` of the double-integrator benchmark. -/
def doubleIntegratorGoal : DoubleIntegratorState := WithLp.toLp 2 ![-4, 0]

@[simp, grind =] lemma doubleIntegratorInit_zero : doubleIntegratorInit 0 = -9 := rfl
@[simp, grind =] lemma doubleIntegratorInit_one : doubleIntegratorInit 1 = 0 := rfl
@[simp, grind =] lemma doubleIntegratorGoal_zero : doubleIntegratorGoal 0 = -4 := rfl
@[simp, grind =] lemma doubleIntegratorGoal_one : doubleIntegratorGoal 1 = 0 := rfl

/-- Distinctness of `doubleIntegratorInit` and `doubleIntegratorGoal`. -/
theorem doubleIntegratorInit_ne_goal : doubleIntegratorInit ≠ doubleIntegratorGoal := by
  intro h; have h0 := congrArg (fun x : DoubleIntegratorState ↦ x 0) h; norm_num at h0

/-- Quadratic stage cost `5 * (x 0 + 4) ^ 2 + (1 / 2) * (x 1) ^ 2`. -/
def doubleIntegratorStageCost (x : DoubleIntegratorState) : ℝ :=
  5 * (x 0 + 4) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2

theorem doubleIntegratorStageCost_def :
    doubleIntegratorStageCost = fun x : DoubleIntegratorState ↦
      5 * (x 0 + 4) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 := rfl

@[simp, grind =]
lemma doubleIntegratorStageCost_apply (x : DoubleIntegratorState) :
    doubleIntegratorStageCost x = 5 * (x 0 + 4) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 := rfl

/-- Nonnegativity of `doubleIntegratorStageCost`. -/
theorem doubleIntegratorStageCost_nonneg (x : DoubleIntegratorState) :
    0 ≤ doubleIntegratorStageCost x := by
  rw [doubleIntegratorStageCost_apply]; positivity

/-- Evaluation at the goal state `(-4, 0)`: stage cost vanishes identically. -/
theorem doubleIntegratorStageCost_goal :
    doubleIntegratorStageCost doubleIntegratorGoal = 0 := by
  rw [doubleIntegratorStageCost_apply]; norm_num

/-- Evaluation at `(-9, 0)`: `5 * (-9 + 4)^2 = 125`. -/
theorem doubleIntegratorStageCost_init :
    doubleIntegratorStageCost doubleIntegratorInit = 125 := by
  rw [doubleIntegratorStageCost_apply]; norm_num

/-- Unique zero characterization: `doubleIntegratorStageCost x = 0 ↔ x = doubleIntegratorGoal`. -/
theorem doubleIntegratorStageCost_eq_zero_iff (x : DoubleIntegratorState) :
    doubleIntegratorStageCost x = 0 ↔ x = doubleIntegratorGoal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ doubleIntegratorStageCost_goal⟩
  rw [doubleIntegratorStageCost_apply] at h
  have h0 : 5 * (x 0 + 4) ^ 2 ≤ 0 := by linarith [sq_nonneg (x 1)]
  have h1 : (1 / 2 : ℝ) * (x 1) ^ 2 ≤ 0 := by linarith [sq_nonneg (x 0 + 4)]
  have hx0 : x 0 = -4 := by
    have hsq : (x 0 + 4) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq]
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  ext i; fin_cases i <;> [simpa using hx0; simpa using hx1]

/-- Strict positivity of `doubleIntegratorStageCost` away from `doubleIntegratorGoal`. -/
theorem doubleIntegratorStageCost_pos_of_ne {x : DoubleIntegratorState}
    (hx : x ≠ doubleIntegratorGoal) :
    0 < doubleIntegratorStageCost x :=
  lt_of_le_of_ne (doubleIntegratorStageCost_nonneg x)
    (fun h ↦ hx ((doubleIntegratorStageCost_eq_zero_iff x).mp h.symm))

/-- Global optimality of `doubleIntegratorGoal` for `doubleIntegratorStageCost`. -/
theorem isMinOn_doubleIntegratorStageCost :
    IsMinOn doubleIntegratorStageCost Set.univ doubleIntegratorGoal := by
  intro x _; rw [doubleIntegratorStageCost_goal]; exact doubleIntegratorStageCost_nonneg x

/-- Uniqueness of the global minimizer `doubleIntegratorGoal`. -/
theorem eq_doubleIntegratorGoal_of_isMinOn {x : DoubleIntegratorState}
    (hx : IsMinOn doubleIntegratorStageCost Set.univ x) :
    x = doubleIntegratorGoal := by
  have hle : doubleIntegratorStageCost x ≤ doubleIntegratorStageCost doubleIntegratorGoal :=
    hx (Set.mem_univ doubleIntegratorGoal)
  rw [doubleIntegratorStageCost_goal] at hle
  exact (doubleIntegratorStageCost_eq_zero_iff x).mp
    (le_antisymm hle (doubleIntegratorStageCost_nonneg x))

/-- Positive-definite Hessian `Q = diag(10, 1)` of `doubleIntegratorStageCost`. -/
def doubleIntegratorQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]

/-- Positive definiteness of `doubleIntegratorQ`. -/
theorem posDef_doubleIntegratorQ : doubleIntegratorQ.PosDef :=
  Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)

/-- Quadratic-form representation of `doubleIntegratorStageCost` via `doubleIntegratorQ`. -/
theorem doubleIntegratorStageCost_eq_quadratic (x : DoubleIntegratorState) :
    doubleIntegratorStageCost x =
      (1 / 2 : ℝ) * ⟪x - doubleIntegratorGoal,
        doubleIntegratorQ.toEuclideanLin (x - doubleIntegratorGoal)⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [doubleIntegratorStageCost_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, doubleIntegratorQ, Matrix.mulVec_diagonal, PiLp.sub_apply,
    doubleIntegratorGoal_zero, doubleIntegratorGoal_one]
  norm_num; ring

private lemma scalar_quad_convex_identity (u v a b : ℝ) (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  have h1 : a = 1 - b := by linarith
  subst h1; ring

/-- Explicit strong convexity of `doubleIntegratorStageCost` with modulus `m = 1`. -/
theorem doubleIntegratorStageCost_strongConvex (x y : DoubleIntegratorState) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    doubleIntegratorStageCost (a • x + b • y) + (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 ≤
      a * doubleIntegratorStageCost x + b * doubleIntegratorStageCost y := by
  have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hx0 : (a • x + b • y) 0 + 4 = a * (x 0 + 4) + b * (y 0 + 4) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination 4 * hab.symm
  have hx1 : (a • x + b • y) 1 = a * (x 1) + b * (y 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid0 := scalar_quad_convex_identity (x 0 + 4) (y 0 + 4) a b hab
  have hid1 := scalar_quad_convex_identity (x 1) (y 1) a b hab
  rw [show (x 0 + 4 - (y 0 + 4)) ^ 2 = (x 0 - y 0) ^ 2 by ring] at hid0
  have h_gap :
      a * doubleIntegratorStageCost x + b * doubleIntegratorStageCost y -
          doubleIntegratorStageCost (a • x + b • y) =
        5 * a * b * (x 0 - y 0) ^ 2 + (1 / 2 : ℝ) * a * b * (x 1 - y 1) ^ 2 := by
    simp only [doubleIntegratorStageCost_apply, hx0, hx1]; linarith [hid0, hid1]
  have hnn : 0 ≤ (9 / 2 : ℝ) * a * b * (x 0 - y 0) ^ 2 := by positivity
  have hterm : (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 =
      (1 / 2 : ℝ) * a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by rw [hnorm]
  linarith [h_gap, hnn, hterm]

/-- Strict convexity of `doubleIntegratorStageCost` on `Set.univ`. -/
theorem strictConvexOn_doubleIntegratorStageCost :
    StrictConvexOn ℝ Set.univ doubleIntegratorStageCost := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsc := doubleIntegratorStageCost_strongConvex x y ha.le hb.le hab
  have hpos : 0 < (1 / 2 : ℝ) * a * b * ‖x - y‖ ^ 2 := by
    have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy; positivity
  change doubleIntegratorStageCost (a • x + b • y) <
    a * doubleIntegratorStageCost x + b * doubleIntegratorStageCost y
  linarith

/-! #### Smooth-MPPI vs Smooth-MPPI* Step-Size Variance Collapse & Rescaling -/

/-- Derivative-action Euler control update `u_t = u_prev + dt * δ` used in Smooth-MPPI. -/
def smoothMPPIControlStep (u_prev dt δ : ℝ) : ℝ := u_prev + dt * δ

theorem smoothMPPIControlStep_def (u_prev dt : ℝ) :
    smoothMPPIControlStep u_prev dt = fun δ ↦ u_prev + dt * δ := rfl

@[simp, grind =]
lemma smoothMPPIControlStep_apply (u_prev dt δ : ℝ) :
    smoothMPPIControlStep u_prev dt δ = u_prev + dt * δ := rfl

/-- Rescaled standard deviation `σ* = σ / dt` in Smooth-MPPI*. -/
def smoothMPPIStarSigma (σ dt : ℝ) : ℝ := σ / dt

theorem smoothMPPIStarSigma_def (σ : ℝ) :
    smoothMPPIStarSigma σ = fun dt ↦ σ / dt := rfl

@[simp, grind =]
lemma smoothMPPIStarSigma_apply (σ dt : ℝ) :
    smoothMPPIStarSigma σ dt = σ / dt := rfl

/-- Under `δ ~ N(0, σ ^ 2)`, `smoothMPPIControlStep u_prev dt` has variance `dt ^ 2 * σ ^ 2`. -/
theorem variance_smoothMPPIControlStep_gaussian (u_prev dt σ : ℝ) :
    Var[fun δ ↦ smoothMPPIControlStep u_prev dt δ; gaussianReal 0 (σ ^ 2).toNNReal] =
      dt ^ 2 * σ ^ 2 := by
  have hfun : (fun δ ↦ smoothMPPIControlStep u_prev dt δ) = fun δ ↦ u_prev + dt * δ := rfl
  rw [hfun, variance_const_add (by fun_prop), variance_const_mul, variance_fun_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg σ)]

/-- General random-variable Smooth-MPPI control-step variance `dt ^ 2 * σ ^ 2`. -/
theorem variance_smoothMPPIControlStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (u_prev dt σ : ℝ) (δ : Ω → ℝ)
    (hδ_meas : AEStronglyMeasurable δ P) (hδ : Var[δ; P] = σ ^ 2) :
    Var[fun ω ↦ smoothMPPIControlStep u_prev dt (δ ω); P] = dt ^ 2 * σ ^ 2 := by
  have hfun : (fun ω ↦ smoothMPPIControlStep u_prev dt (δ ω)) =
      fun ω ↦ u_prev + dt * δ ω := rfl
  rw [hfun, variance_const_add (hδ_meas.const_mul dt), variance_const_mul, hδ]

/-- Step-size variance collapse: as `dt → 0`, the Smooth-MPPI control-step variance vanishes. -/
theorem tendsto_smoothMPPI_variance_zero (u_prev σ : ℝ) :
    Filter.Tendsto
      (fun dt : ℝ ↦
        Var[fun δ ↦ smoothMPPIControlStep u_prev dt δ; gaussianReal 0 (σ ^ 2).toNNReal])
      (nhds 0) (nhds 0) := by
  simp_rw [variance_smoothMPPIControlStep_gaussian]
  have hc : Continuous (fun t : ℝ ↦ t ^ 2 * σ ^ 2) := (continuous_id.pow 2).mul continuous_const
  simpa using hc.tendsto 0

/-- At the double-integrator step size `dt = 0.015`, Smooth-MPPI shrinks single-step variance by
`0.000225`. -/
theorem smoothMPPI_variance_factor_paper_dt (u_prev σ : ℝ) :
    Var[fun δ ↦ smoothMPPIControlStep u_prev 0.015 δ; gaussianReal 0 (σ ^ 2).toNNReal] =
      0.000225 * σ ^ 2 := by
  rw [variance_smoothMPPIControlStep_gaussian]; norm_num

/-- **Smooth-MPPI* variance restoration (Gaussian law)**: for `dt ≠ 0`, `σ* = σ / dt` restores
step variance `σ ^ 2` independent of `dt`. -/
theorem variance_smoothMPPIStar_gaussian (u_prev σ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    Var[fun δ ↦ smoothMPPIControlStep u_prev dt δ;
        gaussianReal 0 ((smoothMPPIStarSigma σ dt) ^ 2).toNNReal] = σ ^ 2 := by
  rw [variance_smoothMPPIControlStep_gaussian, smoothMPPIStarSigma_apply, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 hdt)]

/-- **Smooth-MPPI* variance restoration (general random variable)**. -/
theorem variance_smoothMPPIStar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (u_prev σ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (δ : Ω → ℝ)
    (hδ_meas : AEStronglyMeasurable δ P)
    (hδ : Var[δ; P] = (smoothMPPIStarSigma σ dt) ^ 2) :
    Var[fun ω ↦ smoothMPPIControlStep u_prev dt (δ ω); P] = σ ^ 2 := by
  rw [variance_smoothMPPIControlStep u_prev dt (smoothMPPIStarSigma σ dt) δ hδ_meas hδ,
    smoothMPPIStarSigma_apply, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hdt)]

/-- Multi-step Smooth-MPPI* cumulative rollout restores horizon variance `(T : ℝ) * σ ^ 2`. -/
theorem variance_smoothMPPIStar_rollout {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (u₀ σ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (T : ℕ) (δ : ℕ → Ω → ℝ)
    (hδ_mem : ∀ t < T, MemLp (δ t) 2 P)
    (hδ_indep : Pairwise fun i j : Fin T ↦ IndepFun (δ i) (δ j) P)
    (hδ_var : ∀ t < T, Var[δ t; P] = (smoothMPPIStarSigma σ dt) ^ 2) :
    Var[fun ω ↦ scalarAccumulator dt u₀ (fun t ↦ δ t ω) T; P] = (T : ℝ) * σ ^ 2 := by
  rw [variance_scalarAccumulator_uncorr dt u₀ (smoothMPPIStarSigma σ dt) T δ hδ_mem hδ_indep hδ_var,
    smoothMPPIStarSigma_apply, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hdt)]

/-! #### Continuity, Measurability, and Lower-Boundedness of Double-Integrator Horizon Cost -/

/-- Embed `U : EuclideanSpace ℝ (Fin T)` into an infinite-horizon `Fin 1`-valued control sequence.
-/
def horizonScalarToControlSeq {T : ℕ} (U : EuclideanSpace ℝ (Fin T)) :
    ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ if h : t < T then WithLp.toLp 2 (fun _ : Fin 1 ↦ U ⟨t, h⟩) else 0

theorem horizonScalarToControlSeq_def {T : ℕ} (U : EuclideanSpace ℝ (Fin T)) :
    horizonScalarToControlSeq U =
      fun t ↦ if h : t < T then WithLp.toLp 2 (fun _ : Fin 1 ↦ U ⟨t, h⟩) else 0 := rfl

@[simp, grind =]
lemma horizonScalarToControlSeq_apply_lt {T : ℕ} (U : EuclideanSpace ℝ (Fin T)) {t : ℕ}
    (ht : t < T) :
    horizonScalarToControlSeq U t = WithLp.toLp 2 (fun _ : Fin 1 ↦ U ⟨t, ht⟩) :=
  dite_eq_left (c := t < T) ht

@[simp, grind =]
lemma horizonScalarToControlSeq_apply_ge {T : ℕ} (U : EuclideanSpace ℝ (Fin T)) {t : ℕ}
    (ht : T ≤ t) :
    horizonScalarToControlSeq U t = 0 :=
  dite_eq_right (c := t < T) (Nat.not_lt.mpr ht)

/-- Rolled-out finite-horizon double-integrator cost as a function of control sequence `U`. -/
def doubleIntegratorHorizonCost (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState)
    (U : EuclideanSpace ℝ (Fin T)) : ℝ :=
  trajectoryCost doubleIntegratorStageCost (fun _ ↦ 0) T
    (eulerNominalTrajectory doubleIntegratorF dt x₀ (horizonScalarToControlSeq U))

theorem doubleIntegratorHorizonCost_def (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState) :
    doubleIntegratorHorizonCost dt T x₀ = fun U : EuclideanSpace ℝ (Fin T) ↦
      trajectoryCost doubleIntegratorStageCost (fun _ ↦ 0) T
        (eulerNominalTrajectory doubleIntegratorF dt x₀ (horizonScalarToControlSeq U)) := rfl

@[simp, grind =]
lemma doubleIntegratorHorizonCost_apply (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState)
    (U : EuclideanSpace ℝ (Fin T)) :
    doubleIntegratorHorizonCost dt T x₀ U =
      trajectoryCost doubleIntegratorStageCost (fun _ ↦ 0) T
        (eulerNominalTrajectory doubleIntegratorF dt x₀ (horizonScalarToControlSeq U)) := rfl

/-- Continuity of `doubleIntegratorStageCost`. -/
theorem continuous_doubleIntegratorStageCost : Continuous doubleIntegratorStageCost := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  change Continuous (fun x : DoubleIntegratorState ↦ 5 * (x 0 + 4) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2)
  exact (continuous_const.mul ((hp0.add continuous_const).pow 2)).add
    (continuous_const.mul (hp1.pow 2))

/-- Measurability of `doubleIntegratorStageCost`. -/
theorem measurable_doubleIntegratorStageCost : Measurable doubleIntegratorStageCost :=
  continuous_doubleIntegratorStageCost.measurable

/-- Continuity of parameter-dependent double-integrator nominal trajectories. -/
theorem continuous_eulerNominalTrajectory_doubleIntegrator {α : Type*} [TopologicalSpace α]
    (dt : ℝ) (x₀ : DoubleIntegratorState) (u : α → ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ)
    (hu : ∀ s < t, Continuous (fun a ↦ u a s)) :
    Continuous (fun a ↦ eulerNominalTrajectory doubleIntegratorF dt x₀ (u a) t) :=
  continuous_eulerNominalTrajectory_of_continuous doubleIntegratorF continuous_doubleIntegratorF
    dt x₀ u t hu

/-- Measurability of parameter-dependent double-integrator nominal trajectories. -/
theorem measurable_eulerNominalTrajectory_doubleIntegrator {α : Type*} [MeasurableSpace α]
    (dt : ℝ) (x₀ : DoubleIntegratorState) (u : α → ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ)
    (hu : ∀ s < t, Measurable (fun a ↦ u a s)) :
    Measurable (fun a ↦ eulerNominalTrajectory doubleIntegratorF dt x₀ (u a) t) := by
  induction t with
  | zero => simpa only [eulerNominalTrajectory_zero] using measurable_const
  | succ t ih =>
    have ih' := ih fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)
    have hut : Measurable (fun a ↦ u a t) := hu t (Nat.lt_succ_self t)
    simp only [eulerNominalTrajectory_succ]
    exact ih'.add ((continuous_doubleIntegratorF.measurable.comp (ih'.prodMk hut)).const_smul dt)

/-- Continuity of coordinate evaluation along `horizonScalarToControlSeq`. -/
lemma continuous_horizonScalarToControlSeq_apply (T s : ℕ) :
    Continuous (fun U : EuclideanSpace ℝ (Fin T) ↦ horizonScalarToControlSeq U s) := by
  by_cases hs : s < T
  · have heq : (fun U : EuclideanSpace ℝ (Fin T) ↦ horizonScalarToControlSeq U s) =
        fun U ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ U ⟨s, hs⟩) := by ext U i; simp [hs]
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun (_ : Fin 1) ↦ (EuclideanSpace.proj (𝕜 := ℝ) (⟨s, hs⟩ : Fin T)).continuous)
  · have heq : (fun U : EuclideanSpace ℝ (Fin T) ↦ horizonScalarToControlSeq U s) = fun _ ↦ 0 := by
      ext U i; simp [Nat.not_lt.mp hs]
    rw [heq]; exact continuous_const

/-- Continuity of `doubleIntegratorHorizonCost`. -/
theorem continuous_doubleIntegratorHorizonCost (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState) :
    Continuous (doubleIntegratorHorizonCost dt T x₀) := by
  change Continuous fun U : EuclideanSpace ℝ (Fin T) ↦
    0 + ∑ t ∈ Finset.range T, doubleIntegratorStageCost
      (eulerNominalTrajectory doubleIntegratorF dt x₀ (horizonScalarToControlSeq U) t)
  refine continuous_const.add ?_
  have hsum : ∀ K : ℕ, Continuous fun U : EuclideanSpace ℝ (Fin T) ↦
      ∑ t ∈ Finset.range K, doubleIntegratorStageCost
        (eulerNominalTrajectory doubleIntegratorF dt x₀ (horizonScalarToControlSeq U) t) := by
    intro K
    induction K with
    | zero => simp [continuous_const]
    | succ K ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_doubleIntegratorStageCost.comp
        (continuous_eulerNominalTrajectory_doubleIntegrator dt x₀ _ K fun s _ ↦
          continuous_horizonScalarToControlSeq_apply T s))
  exact hsum T

/-- Measurability of `doubleIntegratorHorizonCost`, ready for MPPI log-partition integration. -/
theorem measurable_doubleIntegratorHorizonCost (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState) :
    Measurable (doubleIntegratorHorizonCost dt T x₀) :=
  (continuous_doubleIntegratorHorizonCost dt T x₀).measurable

/-- Nonnegativity of `doubleIntegratorHorizonCost`. -/
theorem doubleIntegratorHorizonCost_nonneg (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState)
    (U : EuclideanSpace ℝ (Fin T)) :
    0 ≤ doubleIntegratorHorizonCost dt T x₀ U := by
  rw [doubleIntegratorHorizonCost_apply]
  exact trajectoryCost_nonneg doubleIntegratorStageCost_nonneg (fun _ ↦ le_rfl) T _

/-- Lower-boundedness of the range of `doubleIntegratorHorizonCost`. -/
theorem bddBelow_range_doubleIntegratorHorizonCost (dt : ℝ) (T : ℕ)
    (x₀ : DoubleIntegratorState) :
    BddBelow (Set.range (doubleIntegratorHorizonCost dt T x₀)) :=
  ⟨0, by rintro _ ⟨U, rfl⟩; exact doubleIntegratorHorizonCost_nonneg dt T x₀ U⟩

/-- General measurability of rolled-out double-integrator horizon cost. -/
theorem measurable_trajectoryCost_eulerNominal_doubleIntegrator {α : Type*} [MeasurableSpace α]
    (dt : ℝ) (T : ℕ) (x₀ : DoubleIntegratorState) (u : α → ℕ → EuclideanSpace ℝ (Fin 1))
    (hu : ∀ s < T, Measurable (fun a ↦ u a s)) :
    Measurable fun a ↦ trajectoryCost doubleIntegratorStageCost (fun _ ↦ 0) T
      (eulerNominalTrajectory doubleIntegratorF dt x₀ (u a)) := by
  change Measurable fun a ↦
    0 + ∑ t ∈ Finset.range T, doubleIntegratorStageCost
      (eulerNominalTrajectory doubleIntegratorF dt x₀ (u a) t)
  refine measurable_const.add (Finset.measurable_sum _ fun t ht ↦ ?_)
  have ht_lt : t < T := Finset.mem_range.mp ht
  exact measurable_doubleIntegratorStageCost.comp
    (measurable_eulerNominalTrajectory_doubleIntegrator dt x₀ u t fun s hs ↦
      hu s (hs.trans ht_lt))

/-- General nonnegativity of rolled-out double-integrator horizon cost. -/
theorem trajectoryCost_eulerNominal_doubleIntegrator_nonneg (dt : ℝ) (T : ℕ)
    (x₀ : DoubleIntegratorState) (u : ℕ → EuclideanSpace ℝ (Fin 1)) :
    0 ≤ trajectoryCost doubleIntegratorStageCost (fun _ ↦ 0) T
      (eulerNominalTrajectory doubleIntegratorF dt x₀ u) :=
  trajectoryCost_nonneg doubleIntegratorStageCost_nonneg (fun _ ↦ le_rfl) T _

/-- Bounded-disturbance trajectory deviation specialized to the double integrator (`L = 1`). -/
theorem norm_doubleIntegrator_disturbed_sub_nominal_le (dt : ℝ)
    (w : ℕ → DoubleIntegratorState) (x₀ : DoubleIntegratorState)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) {T : ℕ} {W : ℝ}
    (hdt : 0 ≤ dt) (hw : ∀ t < T, ‖w t‖ ≤ W) {t : ℕ} (ht : t ≤ T) :
    ‖eulerStateTrajectory doubleIntegratorF dt w x₀ u t -
        eulerNominalTrajectory doubleIntegratorF dt x₀ u t‖ ≤
      W * ∑ k ∈ Finset.range t, (1 + dt) ^ k := by
  simpa only [mul_one] using
    norm_eulerStateTrajectory_sub_nominal_le doubleIntegratorF dt w x₀ u zero_le_one hdt
      norm_doubleIntegratorF_sub_le hw ht

/-- Concrete zero-control evaluation on the double integrator (`x₀ = (-9, 0)`, `T = 65`,
`dt = 0.015`): zero acceleration yields total cost `8125`. -/
theorem witness_doubleIntegratorHorizonCost_zero :
    doubleIntegratorHorizonCost (0.015 : ℝ) 65 doubleIntegratorInit 0 = 8125 := by
  have hstay : ∀ t : ℕ,
      eulerNominalTrajectory doubleIntegratorF (0.015 : ℝ) doubleIntegratorInit
        (horizonScalarToControlSeq (0 : EuclideanSpace ℝ (Fin 65))) t = doubleIntegratorInit := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [eulerNominalTrajectory_succ, ih]
      ext i
      fin_cases i
      · simp [doubleIntegratorF, doubleIntegratorInit]
      · by_cases ht : t < 65
        · simp [doubleIntegratorF, doubleIntegratorInit, ht]
        · simp [doubleIntegratorF, doubleIntegratorInit, Nat.not_lt.mp ht]
  rw [doubleIntegratorHorizonCost_apply, trajectoryCost_apply]
  simp only [hstay, doubleIntegratorStageCost_init, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  norm_num

end DoubleIntegrator

end Papers.arxiv_2404_03094
