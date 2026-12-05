module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Fackrell, Hritika Gupta, Peter G.
   Taylor, "Performance Evaluation of Small Call Centres in a Transient Regime",
   arXiv:2403.16399, https://arxiv.org/abs/2403.16399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.Aliasing
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.Basic
public import PaperLib.Analysis.LaplaceTransform.EulerBinomialAcceleration
public import Papers.arxiv_2403_16399.FirstStepLaplace
public import Papers.arxiv_2403_16399.FourLevelState

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Transient Cost, Laplace Equations, Occupation Time, and Arrival Distributions for Four Levels

Formalizes the transient abandon/loss cost, threshold optimization, numerical Laplace inversion
bridge, state occupation times, and uniform-arrival state distributions of the four-level
hierarchical call centre under threshold reservation policies under standard Lean axioms:

1. **Expected transient cost and rational Laplace equations**: defines `fourLevelBlockingRate`,
   `fourLevelAbandonCostRate`, `fourLevelTotalCostRate`, `expectedAbandonLossCost`, and
   `expectedAbandonLossLaplace` on `FourLevelSpace P Θ`, avoiding state-pair impulse ambiguity on
   shared post-transition states. Proves nonnegativity, the backward Kolmogorov ODE, the general
   Chiera–Taylor first-step sojourn equation (`expectedAbandonLossCost_eq_firstStep`), the
   twelve-term interior level-4 queue specialization (`fourLevelTotalRate_eq_level4_queue`,
   `fourLevelCondBranchSum_eq_level4_queue`, `expectedAbandonLossCost_eq_level4_queue_integral`,
   `level4QueueWitness_table4Example1`), and existence/uniqueness of the rational Laplace equations
   (`expectedAbandonLossLaplace_eq_xi_div_psi`, `eq_expectedAbandonLossLaplace_of_eq_xi_div_psi`).
2. **Cost decomposition, queue waiting time, threshold optimization, and Euler inversion**:
   defines `withUnitAbandonCost`, `withUnitBlockingCost`, `expectedLevelAbandonments`,
   `expectedBlockedCallers`, `expectedCumulativeQueueWait`, and `expectedAbandonLossEulerApprox`,
   proving `expectedAbandonLossCost_eq_sum`, `expectedLevelAbandonments = θ_i *
   expectedCumulativeQueueWait`, `exists_optimal_cost_thresholds`, and unconditional Abate–Whitt
   Euler convergence and aliasing (`tendsto_expectedAbandonLossEulerApprox_atTop`,
   `abateWhittDisc_expectedAbandonLossCost_sub`).
3. **Occupation times and uniform-arrival distributions**: defines `fourLevelOccupationTime`,
   `fourLevelOccupationLaplace`, `fourLevelArrivalDist`, `fourLevelArrivalPMF`, and
   `queueExceedanceProb`, proving total occupation conservation, first-step and rational Laplace
   equations (`fourLevelOccupationLaplace_eq_xi_div_psi`,
   `eq_fourLevelOccupationLaplace_of_eq_xi_div_psi`), `PMF` normalization, and exceedance bounds.

## Main declarations

* Transient cost and Laplace equations: `fourLevelBlockingRate`, `fourLevelAbandonCostRate`,
  `fourLevelTotalCostRate`, `expectedAbandonLossCost`, `expectedAbandonLossLaplace`,
  `fourLevelCondBranchSum`, `fourLevelCostPsi`, `fourLevelCostXiOf`, `fourLevelCostXiExtendOf`,
  `fourLevelCostXi`, `fourLevelCostXiExtend`, `expectedAbandonLossCost_eq_firstStep`,
  `fourLevelCondBranchSum_eq_level4_queue`, `level4QueueWitness_table4Example1`,
  `expectedAbandonLossLaplace_eq_xi_div_psi`, `eq_expectedAbandonLossLaplace_of_eq_xi_div_psi`.
* Decomposition, waiting time, optimization, and Euler inversion: `withUnitAbandonCost`,
  `withUnitBlockingCost`, `expectedLevelAbandonments`, `expectedBlockedCallers`,
  `expectedCumulativeQueueWait`, `expectedAbandonLossCost_eq_sum`,
  `expectedLevelAbandonments_eq_mul_expectedCumulativeQueueWait`, `exists_optimal_cost_thresholds`,
  `expectedAbandonLossEulerApprox`, `tendsto_expectedAbandonLossEulerApprox_atTop`,
  `abateWhittDisc_expectedAbandonLossCost_sub`.
* Occupation time and uniform-arrival distribution: `fourLevelOccupationTime`,
  `fourLevelOccupationLaplace`, `fourLevelOccupationPsi`, `fourLevelOccupationXi`,
  `fourLevelOccupationXiExtend`, `fourLevelOccupationLaplace_eq_xi_div_psi`,
  `eq_fourLevelOccupationLaplace_of_eq_xi_div_psi`, `fourLevelArrivalDist`, `fourLevelArrivalPMF`,
  `queueExceedanceProb`, `sum_fourLevelArrivalDist_eq_one`, `queueExceedanceProb_le_one`.

## Source correspondence

* `main.tex`, Section 4.3 (`\label{Subs:LT_Ab4}`, lines 617–663)
  and Appendix B (`\label{laplace}`, lines 1495–1514): `fourLevelBlockingRate`,
  `fourLevelAbandonCostRate`, `expectedAbandonLossCost`, `expectedAbandonLossCost_eq_firstStep`,
  `fourLevelCondBranchSum_eq_level4_queue`, `expectedAbandonLossLaplace_eq_xi_div_psi`,
  `eq_expectedAbandonLossLaplace_of_eq_xi_div_psi`, `expectedAbandonLossCost_eq_sum`,
  `expectedLevelAbandonments_eq_mul_expectedCumulativeQueueWait`,
  `tendsto_expectedAbandonLossEulerApprox_atTop`.
* `main.tex`, Section 4.4 (`\label{num}`, lines 664–820):
  `exists_optimal_cost_thresholds`, `exists_max_cost_thresholds`,
  `level4QueueWitness_table4Example1`.
* `main.tex`, Section 4.5.1–4.5.2 (`\label{dist4}`, lines 825–859)
  and Appendix C (`\label{Ts1}`, lines 1516–1535): `fourLevelOccupationTime`,
  `fourLevelOccupationLaplace_eq_xi_div_psi`, `eq_fourLevelOccupationLaplace_of_eq_xi_div_psi`,
  `fourLevelArrivalDist`, `fourLevelArrivalPMF`, `queueExceedanceProb`.

## Formalization Notes

* In `arXiv:2403.16399`, Appendix B (`\label{laplace}`, line 1504) and Appendix C (`\label{Ts1}`,
  line 1525), the displayed post-arrival and post-service subscripts inherit the unoffset
  capacity indicator typos documented in `FourLevelState.lean` (lines 1468, 1480–1481 of Appendix
  A). Here `fourLevelCostXi` / `fourLevelCostXiExtend` and `fourLevelOccupationXi` /
  `fourLevelOccupationXiExtend` use the state-space-preserving operators `arrNext1`–`arrNext4`,
  `srvSameNext1`–`srvSameNext4`, `srvOverNext1`–`srvOverNext3`, and `abNext1`–`abNext4`.
-/

public section

open MeasureTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2403_16399

/-! ### 1. Expected transient cost of losses and abandonments and rational Laplace equations -/

section TransientAbandonLossCost
variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
/-- Instantaneous blocking cost rate `(∑ᵢ λᵢ) β` at capacity `a + b + c + d = ℓ`, and `0` below. -/
def fourLevelBlockingRate (s : FourLevelSpace P Θ) : ℝ :=
  if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β else 0
theorem fourLevelBlockingRate_def (s : FourLevelSpace P Θ) :
    fourLevelBlockingRate P Θ s =
      if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β else 0 := by rfl
@[simp, grind =] theorem fourLevelBlockingRate_apply (s : FourLevelSpace P Θ) :
    fourLevelBlockingRate P Θ s =
      if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β else 0 := by rfl
/-- Below capacity `ℓ`, the instantaneous blocking cost rate vanishes. -/
theorem fourLevelBlockingRate_of_lt {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {s : FourLevelSpace P Θ} (hcap : s.1.totalCallers < P.ℓ) :
    fourLevelBlockingRate P Θ s = 0 := by simp only [fourLevelBlockingRate_def, hcap.ne, ↓reduceIte]
/-- At full capacity `ℓ`, `fourLevelBlockingRate` equals `totalArrivalRate P * P.β`. -/
theorem fourLevelBlockingRate_of_eq {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {s : FourLevelSpace P Θ} (hcap : s.1.totalCallers = P.ℓ) :
    fourLevelBlockingRate P Θ s = totalArrivalRate P * P.β := by
  simp only [fourLevelBlockingRate_def, hcap, ↓reduceIte]
/-- Nonnegativity of `fourLevelBlockingRate` under nonnegative call centre parameters. -/
theorem fourLevelBlockingRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (s : FourLevelSpace P Θ) : 0 ≤ fourLevelBlockingRate P Θ s := by
  rw [fourLevelBlockingRate_def]; split_ifs
  · have hlam := totalArrivalRate_nonneg hP; rw [hasNonnegFourLevelParams_iff] at hP
    exact mul_nonneg hlam hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact le_rfl
/-- Instantaneous expected abandonment cost rate across all four caller queues in state `s`. -/
def fourLevelAbandonCostRate (s : FourLevelSpace P Θ) : ℝ :=
  (queueCount1 P s.1 : ℝ) * P.θ₁ * P.γ₁ + (queueCount2 P s.1 : ℝ) * P.θ₂ * P.γ₂ +
  (queueCount3 P s.1 : ℝ) * P.θ₃ * P.γ₃ + (queueCount4 P s.1 : ℝ) * P.θ₄ * P.γ₄
theorem fourLevelAbandonCostRate_def (s : FourLevelSpace P Θ) :
    fourLevelAbandonCostRate P Θ s =
      (queueCount1 P s.1 : ℝ) * P.θ₁ * P.γ₁ + (queueCount2 P s.1 : ℝ) * P.θ₂ * P.γ₂ +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * P.γ₃ + (queueCount4 P s.1 : ℝ) * P.θ₄ * P.γ₄ := by rfl
@[simp, grind =] theorem fourLevelAbandonCostRate_apply (s : FourLevelSpace P Θ) :
    fourLevelAbandonCostRate P Θ s =
      (queueCount1 P s.1 : ℝ) * P.θ₁ * P.γ₁ + (queueCount2 P s.1 : ℝ) * P.θ₂ * P.γ₂ +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * P.γ₃ + (queueCount4 P s.1 : ℝ) * P.θ₄ * P.γ₄ := by rfl
/-- Nonnegativity of `fourLevelAbandonCostRate` under nonnegative call centre parameters. -/
theorem fourLevelAbandonCostRate_nonneg {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) (s : FourLevelSpace P Θ) :
    0 ≤ fourLevelAbandonCostRate P Θ s := by
  rw [hasNonnegFourLevelParams_iff] at hP
  rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, hθ₁, hθ₂, hθ₃, hθ₄, hγ₁, hγ₂, hγ₃, hγ₄, _⟩
  rw [fourLevelAbandonCostRate_def]; positivity
/-- Total instantaneous expected cost rate combining blocking at capacity and queue abandonments. -/
def fourLevelTotalCostRate (s : FourLevelSpace P Θ) : ℝ :=
  fourLevelBlockingRate P Θ s + fourLevelAbandonCostRate P Θ s
theorem fourLevelTotalCostRate_def (s : FourLevelSpace P Θ) :
    fourLevelTotalCostRate P Θ s =
      fourLevelBlockingRate P Θ s + fourLevelAbandonCostRate P Θ s := by rfl
@[simp, grind =] theorem fourLevelTotalCostRate_apply (s : FourLevelSpace P Θ) :
    fourLevelTotalCostRate P Θ s =
      fourLevelBlockingRate P Θ s + fourLevelAbandonCostRate P Θ s := by rfl
/-- Nonnegativity of `fourLevelTotalCostRate` under nonnegative call centre parameters. -/
theorem fourLevelTotalCostRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (s : FourLevelSpace P Θ) : 0 ≤ fourLevelTotalCostRate P Θ s :=
  add_nonneg (fourLevelBlockingRate_nonneg hP Θ s) (fourLevelAbandonCostRate_nonneg hP Θ s)
/-- Expected cumulative cost of call losses and abandonments over `[0, T]` starting from `s`. -/
noncomputable def expectedAbandonLossCost (T : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  transientCost (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 T s
theorem expectedAbandonLossCost_def (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossCost P Θ T s =
      transientCost (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 T s := by rfl
/-- Unilateral real Laplace transform of `T ↦ expectedAbandonLossCost P Θ T s` at `s_lap`. -/
noncomputable def expectedAbandonLossLaplace (s_lap : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  transientCostLaplace (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 s_lap s
theorem expectedAbandonLossLaplace_def (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossLaplace P Θ s_lap s =
      transientCostLaplace (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 s_lap s := by
  rfl
/-- Direct representation of `expectedAbandonLossLaplace` via `realLaplaceTransform`. -/
theorem expectedAbandonLossLaplace_eq_realLaplaceTransform (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossLaplace P Θ s_lap s =
      LaplaceTransform.realLaplaceTransform (fun T ↦ expectedAbandonLossCost P Θ T s) s_lap := by
  simp_rw [expectedAbandonLossLaplace_def, transientCostLaplace_def, expectedAbandonLossCost_def]
/-- At horizon `T = 0`, the expected cost of losses and abandonments is `0`. -/
@[simp, grind =] theorem expectedAbandonLossCost_zero (s : FourLevelSpace P Θ) :
    expectedAbandonLossCost P Θ 0 s = 0 := by rw [expectedAbandonLossCost_def, transientCost_zero]
/-- Scalar interval-integral formula for `expectedAbandonLossCost`. -/
theorem expectedAbandonLossCost_eq_integral (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossCost P Θ T s =
      ∫ u in (0 : ℝ)..T,
        (NormedSpace.exp (u • fourLevelGenerator P Θ) *ᵥ fourLevelTotalCostRate P Θ) s := by
  have hr : instantaneousCostRate (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 =
      fourLevelTotalCostRate P Θ := by ext k; simp [instantaneousCostRate_apply]
  rw [expectedAbandonLossCost_def, transientCost_eq_integral, hr]
/-- Nonnegativity of `expectedAbandonLossCost` for `HasNonnegFourLevelParams P` and `0 ≤ T`. -/
theorem expectedAbandonLossCost_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 ≤ T) (s : FourLevelSpace P Θ) :
    0 ≤ expectedAbandonLossCost P Θ T s := by
  rw [expectedAbandonLossCost_def]
  exact transientCost_nonneg (isMarkovGenerator_fourLevelGenerator hP Θ)
    (fourLevelTotalCostRate_nonneg hP Θ) (fun _ _ _ ↦ le_rfl) hT s
/-- Forward semigroup derivative of `T ↦ expectedAbandonLossCost P Θ T s`. -/
theorem hasDerivAt_expectedAbandonLossCost_exp (T : ℝ) (s : FourLevelSpace P Θ) :
    HasDerivAt (fun u ↦ expectedAbandonLossCost P Θ u s)
      ((NormedSpace.exp (T • fourLevelGenerator P Θ) *ᵥ fourLevelTotalCostRate P Θ) s) T := by
  have hr : instantaneousCostRate (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 =
      fourLevelTotalCostRate P Θ := by ext k; simp [instantaneousCostRate_apply]
  simpa only [expectedAbandonLossCost_def, hr] using
    hasDerivAt_transientCost_exp (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 T s
/-- Backward Kolmogorov differential equation for `T ↦ expectedAbandonLossCost P Θ T s`. -/
theorem hasDerivAt_expectedAbandonLossCost (T : ℝ) (s : FourLevelSpace P Θ) :
    HasDerivAt (fun u ↦ expectedAbandonLossCost P Θ u s)
      ((fourLevelGenerator P Θ *ᵥ expectedAbandonLossCost P Θ T) s +
        fourLevelTotalCostRate P Θ s) T := by
  have hr : instantaneousCostRate (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 s =
      fourLevelTotalCostRate P Θ s := by simp [instantaneousCostRate_apply]
  have heq : expectedAbandonLossCost P Θ T =
      transientCost (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 T := rfl
  rw [heq]; simpa only [expectedAbandonLossCost_def, hr] using
    hasDerivAt_transientCost (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 T s
/-- Conditional post-sojourn transition branch sum across all fifteen arrival, service, and
abandonment channels at remaining horizon `u`, adding `γᵢ` on each abandonment channel. -/
noncomputable def fourLevelCondBranchSum (u : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  (if hcap : s.1.totalCallers < P.ℓ then
    P.«λ₁» * expectedAbandonLossCost P Θ u ⟨arrNext1 P Θ s.1, memFourLevelSpace_arrNext1 s.2 hcap⟩ +
    P.«λ₂» * expectedAbandonLossCost P Θ u ⟨arrNext2 P Θ s.1, memFourLevelSpace_arrNext2 s.2 hcap⟩ +
    P.«λ₃» * expectedAbandonLossCost P Θ u ⟨arrNext3 P Θ s.1, memFourLevelSpace_arrNext3 s.2 hcap⟩ +
    P.«λ₄» * expectedAbandonLossCost P Θ u ⟨arrNext4 s.1, memFourLevelSpace_arrNext4 s.2 hcap⟩
  else 0) +
  (inServiceSame1 P s.1 : ℝ) * P.μ₁ * expectedAbandonLossCost P Θ u (srvSameNext1Space s) +
  (s.1.a₁ : ℝ) * P.μ₁' * expectedAbandonLossCost P Θ u (srvOverNext1Space s) +
  (inServiceSame2 P s.1 : ℝ) * P.μ₂ * expectedAbandonLossCost P Θ u (srvSameNext2Space s) +
  (s.1.b₁ : ℝ) * P.μ₂' * expectedAbandonLossCost P Θ u (srvOverNext2Space s) +
  (inServiceSame3 P s.1 : ℝ) * P.μ₃ * expectedAbandonLossCost P Θ u (srvSameNext3Space s) +
  (s.1.c₁ : ℝ) * P.μ₃' * expectedAbandonLossCost P Θ u (srvOverNext3Space s) +
  (inServiceSame4 P s.1 : ℝ) * P.μ₄ * expectedAbandonLossCost P Θ u (srvSameNext4Space s) +
  (queueCount1 P s.1 : ℝ) * P.θ₁ * (P.γ₁ + expectedAbandonLossCost P Θ u (abNext1Space s)) +
  (queueCount2 P s.1 : ℝ) * P.θ₂ * (P.γ₂ + expectedAbandonLossCost P Θ u (abNext2Space s)) +
  (queueCount3 P s.1 : ℝ) * P.θ₃ * (P.γ₃ + expectedAbandonLossCost P Θ u (abNext3Space s)) +
  (queueCount4 P s.1 : ℝ) * P.θ₄ * (P.γ₄ + expectedAbandonLossCost P Θ u (abNext4Space s))
theorem fourLevelCondBranchSum_def (u : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCondBranchSum P Θ u s =
      (if hcap : s.1.totalCallers < P.ℓ then
        P.«λ₁» * expectedAbandonLossCost P Θ u
          ⟨arrNext1 P Θ s.1, memFourLevelSpace_arrNext1 s.2 hcap⟩ +
        P.«λ₂» * expectedAbandonLossCost P Θ u
          ⟨arrNext2 P Θ s.1, memFourLevelSpace_arrNext2 s.2 hcap⟩ +
        P.«λ₃» * expectedAbandonLossCost P Θ u
          ⟨arrNext3 P Θ s.1, memFourLevelSpace_arrNext3 s.2 hcap⟩ +
        P.«λ₄» * expectedAbandonLossCost P Θ u
          ⟨arrNext4 s.1, memFourLevelSpace_arrNext4 s.2 hcap⟩ else 0) +
      (inServiceSame1 P s.1 : ℝ) * P.μ₁ * expectedAbandonLossCost P Θ u (srvSameNext1Space s) +
      (s.1.a₁ : ℝ) * P.μ₁' * expectedAbandonLossCost P Θ u (srvOverNext1Space s) +
      (inServiceSame2 P s.1 : ℝ) * P.μ₂ * expectedAbandonLossCost P Θ u (srvSameNext2Space s) +
      (s.1.b₁ : ℝ) * P.μ₂' * expectedAbandonLossCost P Θ u (srvOverNext2Space s) +
      (inServiceSame3 P s.1 : ℝ) * P.μ₃ * expectedAbandonLossCost P Θ u (srvSameNext3Space s) +
      (s.1.c₁ : ℝ) * P.μ₃' * expectedAbandonLossCost P Θ u (srvOverNext3Space s) +
      (inServiceSame4 P s.1 : ℝ) * P.μ₄ * expectedAbandonLossCost P Θ u (srvSameNext4Space s) +
      (queueCount1 P s.1 : ℝ) * P.θ₁ * (P.γ₁ + expectedAbandonLossCost P Θ u (abNext1Space s)) +
      (queueCount2 P s.1 : ℝ) * P.θ₂ * (P.γ₂ + expectedAbandonLossCost P Θ u (abNext2Space s)) +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * (P.γ₃ + expectedAbandonLossCost P Θ u (abNext3Space s)) +
      (queueCount4 P s.1 : ℝ) * P.θ₄ * (P.γ₄ + expectedAbandonLossCost P Θ u (abNext4Space s)) :=
  by rfl
/-- Identification of `fourLevelCondBranchSum` with `fourLevelAbandonCostRate` plus the
off-diagonal generator expectation of `expectedAbandonLossCost`. -/
theorem fourLevelCondBranchSum_eq_abandon_add_sum_erase (u : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCondBranchSum P Θ u s =
      fourLevelAbandonCostRate P Θ s +
        ∑ s' ∈ Finset.univ.erase s,
          fourLevelGenerator P Θ s s' * expectedAbandonLossCost P Θ u s' := by
  rw [sum_erase_fourLevelGenerator_mul, fourLevelCondBranchSum_def, fourLevelAbandonCostRate_def]
  ring
/-- Zero-extended raw-state representation of `fourLevelCondBranchSum` via `extendFourLevel`. -/
theorem fourLevelCondBranchSum_eq_extend (u : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCondBranchSum P Θ u s =
      let C := extendFourLevel P Θ (expectedAbandonLossCost P Θ u)
      (if s.1.totalCallers < P.ℓ then
        P.«λ₁» * C (arrNext1 P Θ s.1) + P.«λ₂» * C (arrNext2 P Θ s.1) +
        P.«λ₃» * C (arrNext3 P Θ s.1) + P.«λ₄» * C (arrNext4 s.1) else 0) +
      (inServiceSame1 P s.1 : ℝ) * P.μ₁ * C (srvSameNext1 s.1) +
      (s.1.a₁ : ℝ) * P.μ₁' * C (srvOverNext1 P Θ s.1) +
      (inServiceSame2 P s.1 : ℝ) * P.μ₂ * C (srvSameNext2 P Θ s.1) +
      (s.1.b₁ : ℝ) * P.μ₂' * C (srvOverNext2 P Θ s.1) +
      (inServiceSame3 P s.1 : ℝ) * P.μ₃ * C (srvSameNext3 P Θ s.1) +
      (s.1.c₁ : ℝ) * P.μ₃' * C (srvOverNext3 P Θ s.1) +
      (inServiceSame4 P s.1 : ℝ) * P.μ₄ * C (srvSameNext4 P Θ s.1) +
      (queueCount1 P s.1 : ℝ) * P.θ₁ * (P.γ₁ + C (abNext1 s.1)) +
      (queueCount2 P s.1 : ℝ) * P.θ₂ * (P.γ₂ + C (abNext2 s.1)) +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * (P.γ₃ + C (abNext3 s.1)) +
      (queueCount4 P s.1 : ℝ) * P.θ₄ * (P.γ₄ + C (abNext4 s.1)) := by
  rw [fourLevelCondBranchSum_eq_abandon_add_sum_erase, sum_erase_fourLevelGenerator_mul_extend,
    fourLevelAbandonCostRate_def]
  dsimp only; ring
end TransientAbandonLossCost

private lemma integral_one_sub_mul_exp_neg (κ T : ℝ) :
    (∫ x in (0 : ℝ)..T, (1 - κ * x) * Real.exp (-κ * x)) = T * Real.exp (-κ * T) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun τ : ℝ ↦ τ * Real.exp (-κ * τ)) ((1 - κ * x) * Real.exp (-κ * x)) x :=
    fun x _ ↦ by
      have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-κ * τ)) (-κ * Real.exp (-κ * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-κ)).exp
      exact ((hasDerivAt_id' x).mul h2).congr_deriv (by ring)
  have hcont : Continuous fun x : ℝ ↦ (1 - κ * x) * Real.exp (-κ * x) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 T)

/-- **General Chiera–Taylor first-step sojourn integral equation** for `expectedAbandonLossCost`,
conditioning on the exponentially distributed sojourn time `x` at departure rate
`κ = fourLevelTotalRate P s.1`. -/
theorem expectedAbandonLossCost_eq_firstStep {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) (T : ℝ)
    (s : FourLevelSpace P Θ) :
    let κ := fourLevelTotalRate P s.1
    expectedAbandonLossCost P Θ T s =
      Real.exp (-κ * T) * (T * fourLevelBlockingRate P Θ s) +
        ∫ x in (0 : ℝ)..T, Real.exp (-κ * x) *
          (κ * x * fourLevelBlockingRate P Θ s + fourLevelCondBranchSum P Θ (T - x) s) := by
  dsimp only; set κ := fourLevelTotalRate P s.1
  have hfs := transientCost_eq_firstStep_integral (isMarkovGenerator_fourLevelGenerator hP Θ)
    (fourLevelTotalCostRate P Θ) 0 T s
  simp only [← expectedAbandonLossCost_def, departureRate_fourLevelGenerator,
    Pi.zero_apply, zero_add] at hfs
  have hC_cont : ∀ s' : FourLevelSpace P Θ,
      Continuous fun u ↦ expectedAbandonLossCost P Θ u s' := fun s' ↦
    Differentiable.continuous fun u ↦
      (hasDerivAt_expectedAbandonLossCost P Θ u s').differentiableAt
  have hcont_ibp : Continuous fun x : ℝ ↦
      ((1 - κ * x) * Real.exp (-κ * x)) * fourLevelAbandonCostRate P Θ s :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul continuous_const
  have hcont_rhs : Continuous fun x : ℝ ↦ Real.exp (-κ * x) *
      (κ * x * fourLevelBlockingRate P Θ s + fourLevelCondBranchSum P Θ (T - x) s) := by
    simp_rw [fourLevelCondBranchSum_eq_abandon_add_sum_erase]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul <|
      ((continuous_const.mul continuous_id).mul continuous_const).add <|
        continuous_const.add <| continuous_finsetSum _ fun s' _ ↦
          continuous_const.mul ((hC_cont s').comp (continuous_const.sub continuous_id))
  have hsplit : (fun x : ℝ ↦ Real.exp (-κ * x) *
      (κ * x * fourLevelTotalCostRate P Θ s +
        ∑ j ∈ Finset.univ.erase s,
          fourLevelGenerator P Θ s j * expectedAbandonLossCost P Θ (T - x) j)) =
      fun x : ℝ ↦ Real.exp (-κ * x) *
        (κ * x * fourLevelBlockingRate P Θ s + fourLevelCondBranchSum P Θ (T - x) s) -
        ((1 - κ * x) * Real.exp (-κ * x)) * fourLevelAbandonCostRate P Θ s := by
    ext x; rw [fourLevelTotalCostRate_def, fourLevelCondBranchSum_eq_abandon_add_sum_erase]
    dsimp only [κ]; ring
  rw [hfs, hsplit,
    intervalIntegral.integral_sub (hcont_rhs.intervalIntegrable 0 T)
      (hcont_ibp.intervalIntegrable 0 T),
    intervalIntegral.integral_mul_const, integral_one_sub_mul_exp_neg, fourLevelTotalCostRate_def]
  dsimp only [κ]; ring

/-- Below capacity `s.1.totalCallers < P.ℓ` with `0 < κ`, the first-step integral factors through
`fourLevelCondBranchSum P Θ (T - x) s / κ` against the exponential density `κ e^{-κ x}`. -/
theorem expectedAbandonLossCost_eq_firstStep_of_lt_cap {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) (T : ℝ)
    {s : FourLevelSpace P Θ} (hcap : s.1.totalCallers < P.ℓ)
    (hκ : 0 < fourLevelTotalRate P s.1) :
    let κ := fourLevelTotalRate P s.1
    expectedAbandonLossCost P Θ T s =
      ∫ x in (0 : ℝ)..T, (κ * Real.exp (-κ * x)) * (fourLevelCondBranchSum P Θ (T - x) s / κ) := by
  dsimp only
  rw [expectedAbandonLossCost_eq_firstStep hP Θ T s, fourLevelBlockingRate_of_lt hcap,
    mul_zero, mul_zero, zero_add]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_zero, zero_add]; field_simp [hκ.ne']

/-- Below capacity, strictly positive four-level parameters guarantee `0 < fourLevelTotalRate`. -/
theorem fourLevelTotalRate_pos_of_lt_cap {P : FourLevelCallCentre}
    (hP : HasPositiveFourLevelParams P) {s : FourLevelState} (hcap : s.totalCallers < P.ℓ) :
    0 < fourLevelTotalRate P s := by
  have hnn := hP.hasNonneg; have hlam := totalArrivalRate_pos hP
  rw [hasNonnegFourLevelParams_iff] at hnn
  rcases hnn with ⟨_, _, _, _, hm1, hm2, hm3, hm4, hm1', hm2', hm3', ht1, ht2, ht3, ht4, _⟩
  simp only [fourLevelTotalRate_def, hcap, ↓reduceIte, ← totalArrivalRate_def]; positivity

/-- Explicit departure-rate formula in the interior level-4 queue regime (`a < k₁`,
`b + a₁ < k₂`, `c + b₁ < k₃`, `k₄ < d + c₁`, and `totalCallers < ℓ`). -/
theorem fourLevelTotalRate_eq_level4_queue {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) (ha : s.1.a < P.k₁) (hb : s.1.b + s.1.a₁ < P.k₂)
    (hc : s.1.c + s.1.b₁ < P.k₃) (hd : P.k₄ < s.1.d + s.1.c₁)
    (hcap : s.1.totalCallers < P.ℓ) :
    fourLevelTotalRate P s.1 =
      (P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄») +
      ((s.1.a - s.1.a₁ : ℕ) : ℝ) * P.μ₁ + ((s.1.b - s.1.b₁ : ℕ) : ℝ) * P.μ₂ +
      ((s.1.c - s.1.c₁ : ℕ) : ℝ) * P.μ₃ + ((P.k₄ - s.1.c₁ : ℕ) : ℝ) * P.μ₄ +
      (s.1.a₁ : ℝ) * P.μ₁' + (s.1.b₁ : ℝ) * P.μ₂' + (s.1.c₁ : ℝ) * P.μ₃' +
      ((s.1.d - (P.k₄ - s.1.c₁) : ℕ) : ℝ) * P.θ₄ := by
  obtain ⟨_, _, _, ha₁k₂, hb₁k₃, hc₁k₄⟩ := s.2.bounds
  have hs1 : inServiceSame1 P s.1 = s.1.a - s.1.a₁ := by rw [inServiceSame1_def]; omega
  have hs2 : inServiceSame2 P s.1 = s.1.b - s.1.b₁ := by rw [inServiceSame2_def]; omega
  have hs3 : inServiceSame3 P s.1 = s.1.c - s.1.c₁ := by rw [inServiceSame3_def]; omega
  have hs4 : inServiceSame4 P s.1 = P.k₄ - s.1.c₁ := by rw [inServiceSame4_def]; omega
  have hq1 : queueCount1 P s.1 = 0 := by rw [queueCount1_def]; omega
  have hq2 : queueCount2 P s.1 = 0 := by rw [queueCount2_def]; omega
  have hq3 : queueCount3 P s.1 = 0 := by rw [queueCount3_def]; omega
  simp only [fourLevelTotalRate_def, hcap, ↓reduceIte, hs1, hs2, hs3, hs4, hq1, hq2, hq3,
    queueCount4_def]
  push_cast; ring

/-- Term-for-term twelve-channel simplification of `fourLevelCondBranchSum P Θ (T - x) s` in the
interior level-4 queue regime (`a < k₁`, `b + a₁ < k₂`, `c + b₁ < k₃`, `k₄ < d + c₁`, and
`totalCallers < ℓ`). -/
theorem fourLevelCondBranchSum_eq_level4_queue {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} (s : FourLevelSpace P Θ) (T x : ℝ)
    (ha : s.1.a < P.k₁) (hb : s.1.b + s.1.a₁ < P.k₂)
    (hc : s.1.c + s.1.b₁ < P.k₃) (hd : P.k₄ < s.1.d + s.1.c₁)
    (hcap : s.1.totalCallers < P.ℓ) :
    fourLevelCondBranchSum P Θ (T - x) s =
      let C := extendFourLevel P Θ (expectedAbandonLossCost P Θ (T - x))
      P.«λ₁» * C ⟨s.1.a + 1, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
      P.«λ₂» * C ⟨s.1.a, s.1.a₁, s.1.b + 1, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
      P.«λ₃» * C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c + 1, s.1.c₁, s.1.d⟩ +
      P.«λ₄» * C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d + 1⟩ +
      ((s.1.a - s.1.a₁ : ℕ) : ℝ) * P.μ₁ *
        C ⟨s.1.a - 1, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
      ((s.1.b - s.1.b₁ : ℕ) : ℝ) * P.μ₂ *
        C ⟨s.1.a, s.1.a₁, s.1.b - 1, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
      ((s.1.c - s.1.c₁ : ℕ) : ℝ) * P.μ₃ *
        C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c - 1, s.1.c₁, s.1.d⟩ +
      ((P.k₄ - s.1.c₁ : ℕ) : ℝ) * P.μ₄ *
        C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d - 1⟩ +
      (s.1.a₁ : ℝ) * P.μ₁' * C ⟨s.1.a - 1, s.1.a₁ - 1, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
      (s.1.b₁ : ℝ) * P.μ₂' * C ⟨s.1.a, s.1.a₁, s.1.b - 1, s.1.b₁ - 1, s.1.c, s.1.c₁, s.1.d⟩ +
      (s.1.c₁ : ℝ) * P.μ₃' * C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c - 1, s.1.c₁ - 1, s.1.d⟩ +
      ((s.1.d - (P.k₄ - s.1.c₁) : ℕ) : ℝ) * P.θ₄ *
        (P.γ₄ + C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d - 1⟩) := by
  obtain ⟨_, _, _, ha₁k₂, hb₁k₃, hc₁k₄⟩ := s.2.bounds
  have hs1 : inServiceSame1 P s.1 = s.1.a - s.1.a₁ := by rw [inServiceSame1_def]; omega
  have hs2 : inServiceSame2 P s.1 = s.1.b - s.1.b₁ := by rw [inServiceSame2_def]; omega
  have hs3 : inServiceSame3 P s.1 = s.1.c - s.1.c₁ := by rw [inServiceSame3_def]; omega
  have hs4 : inServiceSame4 P s.1 = P.k₄ - s.1.c₁ := by rw [inServiceSame4_def]; omega
  have hq1 : queueCount1 P s.1 = 0 := by rw [queueCount1_def]; omega
  have hq2 : queueCount2 P s.1 = 0 := by rw [queueCount2_def]; omega
  have hq3 : queueCount3 P s.1 = 0 := by rw [queueCount3_def]; omega
  have han1 : arrNext1 P Θ s.1 = ⟨s.1.a + 1, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by
    rw [arrNext1_def]; split_ifs <;> first | omega | simp
  have han2 : arrNext2 P Θ s.1 = ⟨s.1.a, s.1.a₁, s.1.b + 1, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by
    rw [arrNext2_def]; split_ifs <;> first | omega | simp
  have han3 : arrNext3 P Θ s.1 = ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c + 1, s.1.c₁, s.1.d⟩ := by
    rw [arrNext3_def]; split_ifs <;> first | omega | simp
  have hsn2 : srvSameNext2 P Θ s.1 = ⟨s.1.a, s.1.a₁, s.1.b - 1, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by
    rw [srvSameNext2_def]; split_ifs <;> first | omega | simp
  have hsn3 : srvSameNext3 P Θ s.1 = ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c - 1, s.1.c₁, s.1.d⟩ := by
    rw [srvSameNext3_def]; split_ifs <;> first | omega | simp
  have hsn4 : srvSameNext4 P Θ s.1 = ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d - 1⟩ := by
    rw [srvSameNext4_def]; split_ifs <;> first | omega | simp
  have hon1 : srvOverNext1 P Θ s.1 =
      ⟨s.1.a - 1, s.1.a₁ - 1, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by
    rw [srvOverNext1_def]; split_ifs <;> first | omega | simp
  have hon2 : srvOverNext2 P Θ s.1 =
      ⟨s.1.a, s.1.a₁, s.1.b - 1, s.1.b₁ - 1, s.1.c, s.1.c₁, s.1.d⟩ := by
    rw [srvOverNext2_def]; split_ifs <;> first | omega | simp
  have hon3 : srvOverNext3 P Θ s.1 =
      ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c - 1, s.1.c₁ - 1, s.1.d⟩ := by
    rw [srvOverNext3_def]; split_ifs <;> first | omega | simp
  rw [fourLevelCondBranchSum_eq_extend]; dsimp only
  simp only [hcap, ↓reduceIte, hs1, hs2, hs3, hs4, hq1, hq2, hq3, queueCount4_def, han1, han2,
    han3, arrNext4_def, srvSameNext1_def, hsn2, hsn3, hsn4, hon1, hon2, hon3, abNext4_def]
  push_cast; ring

/-- Combined first-step sojourn integral identity in the interior level-4 queue regime. -/
theorem expectedAbandonLossCost_eq_level4_queue_integral {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) (T : ℝ)
    (s : FourLevelSpace P Θ) (ha : s.1.a < P.k₁) (hb : s.1.b + s.1.a₁ < P.k₂)
    (hc : s.1.c + s.1.b₁ < P.k₃) (hd : P.k₄ < s.1.d + s.1.c₁)
    (hcap : s.1.totalCallers < P.ℓ) (hκ : 0 < fourLevelTotalRate P s.1) :
    let κ := (P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄») +
      ((s.1.a - s.1.a₁ : ℕ) : ℝ) * P.μ₁ + ((s.1.b - s.1.b₁ : ℕ) : ℝ) * P.μ₂ +
      ((s.1.c - s.1.c₁ : ℕ) : ℝ) * P.μ₃ + ((P.k₄ - s.1.c₁ : ℕ) : ℝ) * P.μ₄ +
      (s.1.a₁ : ℝ) * P.μ₁' + (s.1.b₁ : ℝ) * P.μ₂' + (s.1.c₁ : ℝ) * P.μ₃' +
      ((s.1.d - (P.k₄ - s.1.c₁) : ℕ) : ℝ) * P.θ₄
    expectedAbandonLossCost P Θ T s =
      ∫ x in (0 : ℝ)..T, (κ * Real.exp (-κ * x)) *
        ((let C := extendFourLevel P Θ (expectedAbandonLossCost P Θ (T - x))
          P.«λ₁» * C ⟨s.1.a + 1, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
          P.«λ₂» * C ⟨s.1.a, s.1.a₁, s.1.b + 1, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
          P.«λ₃» * C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c + 1, s.1.c₁, s.1.d⟩ +
          P.«λ₄» * C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d + 1⟩ +
          ((s.1.a - s.1.a₁ : ℕ) : ℝ) * P.μ₁ *
            C ⟨s.1.a - 1, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
          ((s.1.b - s.1.b₁ : ℕ) : ℝ) * P.μ₂ *
            C ⟨s.1.a, s.1.a₁, s.1.b - 1, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
          ((s.1.c - s.1.c₁ : ℕ) : ℝ) * P.μ₃ *
            C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c - 1, s.1.c₁, s.1.d⟩ +
          ((P.k₄ - s.1.c₁ : ℕ) : ℝ) * P.μ₄ *
            C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d - 1⟩ +
          (s.1.a₁ : ℝ) * P.μ₁' * C ⟨s.1.a - 1, s.1.a₁ - 1, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ +
          (s.1.b₁ : ℝ) * P.μ₂' * C ⟨s.1.a, s.1.a₁, s.1.b - 1, s.1.b₁ - 1, s.1.c, s.1.c₁, s.1.d⟩ +
          (s.1.c₁ : ℝ) * P.μ₃' * C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c - 1, s.1.c₁ - 1, s.1.d⟩ +
          ((s.1.d - (P.k₄ - s.1.c₁) : ℕ) : ℝ) * P.θ₄ *
            (P.γ₄ + C ⟨s.1.a, s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d - 1⟩)) / κ) := by
  dsimp only; rw [expectedAbandonLossCost_eq_firstStep_of_lt_cap hP Θ T hcap hκ]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourLevelTotalRate_eq_level4_queue s ha hb hc hd hcap,
    fourLevelCondBranchSum_eq_level4_queue s T x ha hb hc hd hcap]

/-- Non-vacuity witness on `table4Example1`: for every threshold vector `Θ`, the state
`⟨0, 0, 0, 0, 0, 0, 3⟩` belongs to `FourLevelSpace table4Example1 Θ` and satisfies all interior
level-4 queue hypotheses. -/
theorem level4QueueWitness_table4Example1 (Θ : FourLevelThresholds) :
    let s₀ : FourLevelState := ⟨0, 0, 0, 0, 0, 0, 3⟩
    ∃ hs₀ : MemFourLevelSpace table4Example1 Θ s₀,
      let s : FourLevelSpace table4Example1 Θ := ⟨s₀, hs₀⟩
      s.1.a < table4Example1.k₁ ∧ s.1.b + s.1.a₁ < table4Example1.k₂ ∧
      s.1.c + s.1.b₁ < table4Example1.k₃ ∧ table4Example1.k₄ < s.1.d + s.1.c₁ ∧
      s.1.totalCallers < table4Example1.ℓ ∧ 0 < fourLevelTotalRate table4Example1 s.1 := by
  dsimp only
  have hs₀ : MemFourLevelSpace table4Example1 Θ ⟨0, 0, 0, 0, 0, 0, 3⟩ := by
    simp only [memFourLevelSpace_iff, table4Example1_def, FourLevelState.totalCallers_apply]; omega
  have hcap : (⟨0, 0, 0, 0, 0, 0, 3⟩ : FourLevelState).totalCallers < table4Example1.ℓ := by
    simp [table4Example1_def, FourLevelState.totalCallers_apply]
  refine ⟨hs₀, ?_, ?_, ?_, ?_, hcap,
    fourLevelTotalRate_pos_of_lt_cap hasPositiveFourLevelParams_table4Example1 hcap⟩ <;>
    simp [table4Example1_def]

section CostLaplace
variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
/-- Integrability of `T ↦ e^{-s_lap T} expectedAbandonLossCost P Θ T s` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_expectedAbandonLossCost {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (s : FourLevelSpace P Θ) :
    IntegrableOn (fun T : ℝ ↦ Real.exp (-s_lap * T) * expectedAbandonLossCost P Θ T s) (Ioi 0) := by
  simp_rw [expectedAbandonLossCost_def]
  exact integrableOn_exp_neg_mul_transientCost (isMarkovGenerator_fourLevelGenerator hP Θ)
    (fourLevelTotalCostRate P Θ) 0 hs s
/-- Matrix-resolvent representation of `expectedAbandonLossLaplace` for `0 < s_lap`. -/
theorem expectedAbandonLossLaplace_eq_resolvent {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap) :
    expectedAbandonLossLaplace P Θ s_lap =
      ctmcResolvent (fourLevelGenerator P Θ) s_lap *ᵥ (s_lap⁻¹ • fourLevelTotalCostRate P Θ) := by
  have hr : instantaneousCostRate (fourLevelGenerator P Θ) (fourLevelTotalCostRate P Θ) 0 =
      fourLevelTotalCostRate P Θ := by ext k; simp [instantaneousCostRate_apply]
  ext s; rw [expectedAbandonLossLaplace_def,
    congr_fun (transientCostLaplace_eq_resolvent (isMarkovGenerator_fourLevelGenerator hP Θ)
      (fourLevelTotalCostRate P Θ) 0 hs) s, hr]
/-- Denominator `ψ(s) = fourLevelTotalRate P s + s_lap` of the transient cost Laplace equations. -/
def fourLevelCostPsi (s_lap : ℝ) (s : FourLevelState) : ℝ := fourLevelTotalRate P s + s_lap
theorem fourLevelCostPsi_def (s_lap : ℝ) (s : FourLevelState) :
    fourLevelCostPsi P s_lap s = fourLevelTotalRate P s + s_lap := by rfl
@[simp, grind =] theorem fourLevelCostPsi_apply (s_lap : ℝ) (s : FourLevelState) :
    fourLevelCostPsi P s_lap s = fourLevelTotalRate P s + s_lap := by rfl
/-- Strict positivity of `fourLevelCostPsi` for `HasNonnegFourLevelParams P` and `0 < s_lap`. -/
theorem fourLevelCostPsi_pos {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    {s_lap : ℝ} (hs : 0 < s_lap) (s : FourLevelState) : 0 < fourLevelCostPsi P s_lap s := by
  rw [fourLevelCostPsi_def]; linarith [fourLevelTotalRate_nonneg hP s]
/-- Explicit thirteen-term expansion of `fourLevelCostPsi`. -/
theorem fourLevelCostPsi_eq_expanded (s_lap : ℝ) (s : FourLevelState) :
    fourLevelCostPsi P s_lap s =
      (if s.totalCallers < P.ℓ then P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
      (inServiceSame1 P s : ℝ) * P.μ₁ + (s.a₁ : ℝ) * P.μ₁' +
      (inServiceSame2 P s : ℝ) * P.μ₂ + (s.b₁ : ℝ) * P.μ₂' +
      (inServiceSame3 P s : ℝ) * P.μ₃ + (s.c₁ : ℝ) * P.μ₃' + (inServiceSame4 P s : ℝ) * P.μ₄ +
      (queueCount1 P s : ℝ) * P.θ₁ + (queueCount2 P s : ℝ) * P.θ₂ +
      (queueCount3 P s : ℝ) * P.θ₃ + (queueCount4 P s : ℝ) * P.θ₄ + s_lap := by
  rw [fourLevelCostPsi_def, fourLevelTotalRate_def]
/-- Intrinsic numerator operator `ξ` of the four-level transient cost Laplace equation. -/
noncomputable def fourLevelCostXiOf (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (s : FourLevelSpace P Θ) : ℝ :=
  (if hcap : s.1.totalCallers < P.ℓ then
    P.«λ₁» * f ⟨arrNext1 P Θ s.1, memFourLevelSpace_arrNext1 s.2 hcap⟩ +
    P.«λ₂» * f ⟨arrNext2 P Θ s.1, memFourLevelSpace_arrNext2 s.2 hcap⟩ +
    P.«λ₃» * f ⟨arrNext3 P Θ s.1, memFourLevelSpace_arrNext3 s.2 hcap⟩ +
    P.«λ₄» * f ⟨arrNext4 s.1, memFourLevelSpace_arrNext4 s.2 hcap⟩ else 0) +
  (inServiceSame1 P s.1 : ℝ) * P.μ₁ * f (srvSameNext1Space s) +
  (s.1.a₁ : ℝ) * P.μ₁' * f (srvOverNext1Space s) +
  (inServiceSame2 P s.1 : ℝ) * P.μ₂ * f (srvSameNext2Space s) +
  (s.1.b₁ : ℝ) * P.μ₂' * f (srvOverNext2Space s) +
  (inServiceSame3 P s.1 : ℝ) * P.μ₃ * f (srvSameNext3Space s) +
  (s.1.c₁ : ℝ) * P.μ₃' * f (srvOverNext3Space s) +
  (inServiceSame4 P s.1 : ℝ) * P.μ₄ * f (srvSameNext4Space s) +
  (queueCount1 P s.1 : ℝ) * P.θ₁ * (f (abNext1Space s) + P.γ₁ / s_lap) +
  (queueCount2 P s.1 : ℝ) * P.θ₂ * (f (abNext2Space s) + P.γ₂ / s_lap) +
  (queueCount3 P s.1 : ℝ) * P.θ₃ * (f (abNext3Space s) + P.γ₃ / s_lap) +
  (queueCount4 P s.1 : ℝ) * P.θ₄ * (f (abNext4Space s) + P.γ₄ / s_lap) +
  (if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β / s_lap else 0)
theorem fourLevelCostXiOf_def (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (s : FourLevelSpace P Θ) : fourLevelCostXiOf P Θ f s_lap s =
      (if hcap : s.1.totalCallers < P.ℓ then
        P.«λ₁» * f ⟨arrNext1 P Θ s.1, memFourLevelSpace_arrNext1 s.2 hcap⟩ +
        P.«λ₂» * f ⟨arrNext2 P Θ s.1, memFourLevelSpace_arrNext2 s.2 hcap⟩ +
        P.«λ₃» * f ⟨arrNext3 P Θ s.1, memFourLevelSpace_arrNext3 s.2 hcap⟩ +
        P.«λ₄» * f ⟨arrNext4 s.1, memFourLevelSpace_arrNext4 s.2 hcap⟩ else 0) +
      (inServiceSame1 P s.1 : ℝ) * P.μ₁ * f (srvSameNext1Space s) +
      (s.1.a₁ : ℝ) * P.μ₁' * f (srvOverNext1Space s) +
      (inServiceSame2 P s.1 : ℝ) * P.μ₂ * f (srvSameNext2Space s) +
      (s.1.b₁ : ℝ) * P.μ₂' * f (srvOverNext2Space s) +
      (inServiceSame3 P s.1 : ℝ) * P.μ₃ * f (srvSameNext3Space s) +
      (s.1.c₁ : ℝ) * P.μ₃' * f (srvOverNext3Space s) +
      (inServiceSame4 P s.1 : ℝ) * P.μ₄ * f (srvSameNext4Space s) +
      (queueCount1 P s.1 : ℝ) * P.θ₁ * (f (abNext1Space s) + P.γ₁ / s_lap) +
      (queueCount2 P s.1 : ℝ) * P.θ₂ * (f (abNext2Space s) + P.γ₂ / s_lap) +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * (f (abNext3Space s) + P.γ₃ / s_lap) +
      (queueCount4 P s.1 : ℝ) * P.θ₄ * (f (abNext4Space s) + P.γ₄ / s_lap) +
      (if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β / s_lap else 0) := by rfl
/-- Zero-extended numerator operator `ξ` via `extendFourLevel P Θ f`. -/
noncomputable def fourLevelCostXiExtendOf (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (s : FourLevelSpace P Θ) : ℝ :=
  let g := extendFourLevel P Θ f
  (if s.1.totalCallers < P.ℓ then
    P.«λ₁» * g (arrNext1 P Θ s.1) + P.«λ₂» * g (arrNext2 P Θ s.1) +
    P.«λ₃» * g (arrNext3 P Θ s.1) + P.«λ₄» * g (arrNext4 s.1) else 0) +
  (inServiceSame1 P s.1 : ℝ) * P.μ₁ * g (srvSameNext1 s.1) +
  (s.1.a₁ : ℝ) * P.μ₁' * g (srvOverNext1 P Θ s.1) +
  (inServiceSame2 P s.1 : ℝ) * P.μ₂ * g (srvSameNext2 P Θ s.1) +
  (s.1.b₁ : ℝ) * P.μ₂' * g (srvOverNext2 P Θ s.1) +
  (inServiceSame3 P s.1 : ℝ) * P.μ₃ * g (srvSameNext3 P Θ s.1) +
  (s.1.c₁ : ℝ) * P.μ₃' * g (srvOverNext3 P Θ s.1) +
  (inServiceSame4 P s.1 : ℝ) * P.μ₄ * g (srvSameNext4 P Θ s.1) +
  (queueCount1 P s.1 : ℝ) * P.θ₁ * (g (abNext1 s.1) + P.γ₁ / s_lap) +
  (queueCount2 P s.1 : ℝ) * P.θ₂ * (g (abNext2 s.1) + P.γ₂ / s_lap) +
  (queueCount3 P s.1 : ℝ) * P.θ₃ * (g (abNext3 s.1) + P.γ₃ / s_lap) +
  (queueCount4 P s.1 : ℝ) * P.θ₄ * (g (abNext4 s.1) + P.γ₄ / s_lap) +
  (if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β / s_lap else 0)
theorem fourLevelCostXiExtendOf_def (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (s : FourLevelSpace P Θ) : fourLevelCostXiExtendOf P Θ f s_lap s =
      let g := extendFourLevel P Θ f
      (if s.1.totalCallers < P.ℓ then
        P.«λ₁» * g (arrNext1 P Θ s.1) + P.«λ₂» * g (arrNext2 P Θ s.1) +
        P.«λ₃» * g (arrNext3 P Θ s.1) + P.«λ₄» * g (arrNext4 s.1) else 0) +
      (inServiceSame1 P s.1 : ℝ) * P.μ₁ * g (srvSameNext1 s.1) +
      (s.1.a₁ : ℝ) * P.μ₁' * g (srvOverNext1 P Θ s.1) +
      (inServiceSame2 P s.1 : ℝ) * P.μ₂ * g (srvSameNext2 P Θ s.1) +
      (s.1.b₁ : ℝ) * P.μ₂' * g (srvOverNext2 P Θ s.1) +
      (inServiceSame3 P s.1 : ℝ) * P.μ₃ * g (srvSameNext3 P Θ s.1) +
      (s.1.c₁ : ℝ) * P.μ₃' * g (srvOverNext3 P Θ s.1) +
      (inServiceSame4 P s.1 : ℝ) * P.μ₄ * g (srvSameNext4 P Θ s.1) +
      (queueCount1 P s.1 : ℝ) * P.θ₁ * (g (abNext1 s.1) + P.γ₁ / s_lap) +
      (queueCount2 P s.1 : ℝ) * P.θ₂ * (g (abNext2 s.1) + P.γ₂ / s_lap) +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * (g (abNext3 s.1) + P.γ₃ / s_lap) +
      (queueCount4 P s.1 : ℝ) * P.θ₄ * (g (abNext4 s.1) + P.γ₄ / s_lap) +
      (if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β / s_lap else 0) := by rfl
/-- Intrinsic numerator `ξ(Θ, s)` of `expectedAbandonLossLaplace`. -/
noncomputable def fourLevelCostXi (s_lap : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  fourLevelCostXiOf P Θ (expectedAbandonLossLaplace P Θ s_lap) s_lap s
theorem fourLevelCostXi_def (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCostXi P Θ s_lap s =
      fourLevelCostXiOf P Θ (expectedAbandonLossLaplace P Θ s_lap) s_lap s := by rfl
@[simp, grind =] theorem fourLevelCostXi_apply (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCostXi P Θ s_lap s =
      fourLevelCostXiOf P Θ (expectedAbandonLossLaplace P Θ s_lap) s_lap s := by rfl
/-- Zero-extended numerator `ξ(Θ, s)` of `expectedAbandonLossLaplace` via `extendFourLevel`. -/
noncomputable def fourLevelCostXiExtend (s_lap : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  fourLevelCostXiExtendOf P Θ (expectedAbandonLossLaplace P Θ s_lap) s_lap s
theorem fourLevelCostXiExtend_def (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCostXiExtend P Θ s_lap s =
      fourLevelCostXiExtendOf P Θ (expectedAbandonLossLaplace P Θ s_lap) s_lap s := by rfl
@[simp, grind =] theorem fourLevelCostXiExtend_apply (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCostXiExtend P Θ s_lap s =
      fourLevelCostXiExtendOf P Θ (expectedAbandonLossLaplace P Θ s_lap) s_lap s := by rfl
/-- Identification of `fourLevelCostXiOf` with `fourLevelTotalCostRate / s_lap` plus off-diagonal
generator sum. -/
theorem fourLevelCostXiOf_eq_rate_add_sum_erase (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (s : FourLevelSpace P Θ) : fourLevelCostXiOf P Θ f s_lap s =
      fourLevelTotalCostRate P Θ s / s_lap +
        ∑ s' ∈ Finset.univ.erase s, fourLevelGenerator P Θ s s' * f s' := by
  have hblk : (if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β / s_lap else 0) =
      fourLevelBlockingRate P Θ s / s_lap := by rw [fourLevelBlockingRate_def]; split_ifs <;> ring
  rw [sum_erase_fourLevelGenerator_mul, fourLevelCostXiOf_def, hblk,
    fourLevelTotalCostRate_def, fourLevelAbandonCostRate_def]; ring
/-- Zero-extended and intrinsic numerator operators coincide identically on `FourLevelSpace`. -/
theorem fourLevelCostXiExtendOf_eq_fourLevelCostXiOf (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (s : FourLevelSpace P Θ) :
    fourLevelCostXiExtendOf P Θ f s_lap s = fourLevelCostXiOf P Θ f s_lap s := by
  have hblk : (if s.1.totalCallers = P.ℓ then totalArrivalRate P * P.β / s_lap else 0) =
      fourLevelBlockingRate P Θ s / s_lap := by rw [fourLevelBlockingRate_def]; split_ifs <;> ring
  rw [fourLevelCostXiOf_eq_rate_add_sum_erase, sum_erase_fourLevelGenerator_mul_extend,
    fourLevelCostXiExtendOf_def, hblk, fourLevelTotalCostRate_def, fourLevelAbandonCostRate_def]
  dsimp only; ring
/-- `fourLevelCostXiExtend` coincides with `fourLevelCostXi` at every state. -/
theorem fourLevelCostXiExtend_eq_fourLevelCostXi (s_lap : ℝ) (s : FourLevelSpace P Θ) :
    fourLevelCostXiExtend P Θ s_lap s = fourLevelCostXi P Θ s_lap s := by
  rw [fourLevelCostXiExtend_def, fourLevelCostXi_def, fourLevelCostXiExtendOf_eq_fourLevelCostXiOf]
/-- **Rational unilateral Laplace transform identity** `C̃ = ξ / ψ` (intrinsic form). -/
theorem expectedAbandonLossLaplace_eq_xi_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (s : FourLevelSpace P Θ) :
    expectedAbandonLossLaplace P Θ s_lap s =
      fourLevelCostXi P Θ s_lap s / fourLevelCostPsi P s_lap s.1 := by
  have hdiv := transientCostLaplace_eq_div (isMarkovGenerator_fourLevelGenerator hP Θ)
    (fourLevelTotalCostRate P Θ) 0 hs s
  simp only [← expectedAbandonLossLaplace_def, departureRate_fourLevelGenerator,
    Pi.zero_apply, zero_div, add_zero] at hdiv
  rw [hdiv, fourLevelCostXi_def, fourLevelCostXiOf_eq_rate_add_sum_erase, fourLevelCostPsi_def]
/-- **Rational unilateral Laplace transform identity** `C̃ = ξ / ψ` (`extendFourLevel` form). -/
theorem expectedAbandonLossLaplace_eq_xiExtend_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (s : FourLevelSpace P Θ) :
    expectedAbandonLossLaplace P Θ s_lap s =
      fourLevelCostXiExtend P Θ s_lap s / fourLevelCostPsi P s_lap s.1 := by
  rw [fourLevelCostXiExtend_eq_fourLevelCostXi]
  exact expectedAbandonLossLaplace_eq_xi_div_psi hP Θ hs s
/-- **Uniqueness of the four-level transient cost Laplace equations** (intrinsic form). -/
theorem eq_expectedAbandonLossLaplace_of_eq_xi_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    {f : FourLevelSpace P Θ → ℝ}
    (hf : ∀ s, f s = fourLevelCostXiOf P Θ f s_lap s / fourLevelCostPsi P s_lap s.1) :
    f = expectedAbandonLossLaplace P Θ s_lap := by
  have hf' : ∀ s, f s = (fourLevelTotalCostRate P Θ s / s_lap +
      ∑ s' ∈ Finset.univ.erase s,
        fourLevelGenerator P Θ s s' * (f s' + (0 : FourLevelSpace P Θ → FourLevelSpace P Θ → ℝ)
          s s' / s_lap)) /
      (Matrix.departureRate (fourLevelGenerator P Θ) s + s_lap) := fun s ↦ by
    simp only [Pi.zero_apply, zero_div, add_zero, departureRate_fourLevelGenerator]
    rw [hf s, fourLevelCostXiOf_eq_rate_add_sum_erase, fourLevelCostPsi_def]
  ext s; rw [congr_fun (eq_transientCostLaplace_of_eq_div
    (isMarkovGenerator_fourLevelGenerator hP Θ) hs hf') s, expectedAbandonLossLaplace_def]
/-- **Uniqueness of the four-level transient cost Laplace equations** (`extendFourLevel` form). -/
theorem eq_expectedAbandonLossLaplace_of_eq_xiExtend_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    {f : FourLevelSpace P Θ → ℝ}
    (hf : ∀ s, f s = fourLevelCostXiExtendOf P Θ f s_lap s / fourLevelCostPsi P s_lap s.1) :
    f = expectedAbandonLossLaplace P Θ s_lap :=
  eq_expectedAbandonLossLaplace_of_eq_xi_div_psi hP Θ hs fun s ↦ by
    rw [← fourLevelCostXiExtendOf_eq_fourLevelCostXiOf, hf s]
end CostLaplace

/-! ### 2. Cost decomposition, queue waiting time, threshold optimization, and Euler inversion -/

section CostDecompositionAndEuler
private lemma matrix_pow_equiv_apply {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] (e : S ≃ S') {A : Matrix S S ℝ} {A' : Matrix S' S' ℝ}
    (hA : ∀ i j, A' (e i) (e j) = A i j) :
    ∀ (k : ℕ) (i j : S), (A' ^ k) (e i) (e j) = (A ^ k) i j
  | 0, i, j => by simp [Matrix.one_apply, e.injective.eq_iff]
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [matrix_pow_equiv_apply e hA k i m, hA m j]
private lemma exp_smul_equiv_apply {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] (e : S ≃ S') {Q : Matrix S S ℝ} {Q' : Matrix S' S' ℝ}
    (hQ : ∀ i j, Q' (e i) (e j) = Q i j) (u : ℝ) (i j : S) :
    NormedSpace.exp (u • Q') (e i) (e j) = NormedSpace.exp (u • Q) i j := by
  let A : Matrix S S ℝ := (1 / (1 : ℝ)) • Q + 1
  let A' : Matrix S' S' ℝ := (1 / (1 : ℝ)) • Q' + 1
  have hA : ∀ a b, A' (e a) (e b) = A a b := fun a b ↦ by
    simp [A, A', Matrix.add_apply, Matrix.one_apply, e.injective.eq_iff, hQ a b]
  let eval : Matrix S S ℝ →+ ℝ := ⟨⟨fun B ↦ B i j, rfl⟩, fun _ _ ↦ rfl⟩
  let eval' : Matrix S' S' ℝ →+ ℝ := ⟨⟨fun B ↦ B (e i) (e j), rfl⟩, fun _ _ ↦ rfl⟩
  have hs1 : HasSum (fun k : ℕ ↦
      (Real.exp (-(1 : ℝ) * u) * (((1 : ℝ) * u) ^ k / (Nat.factorial k : ℝ))) * (A ^ k) i j)
      (NormedSpace.exp (u • Q) i j) :=
    ((hasSum_poisson_uniformization Q one_ne_zero u).map eval
      (continuous_apply_apply i j)).congr_fun fun _ ↦ rfl
  have hs2 : HasSum (fun k : ℕ ↦
      (Real.exp (-(1 : ℝ) * u) * (((1 : ℝ) * u) ^ k / (Nat.factorial k : ℝ))) *
        (A' ^ k) (e i) (e j)) (NormedSpace.exp (u • Q') (e i) (e j)) :=
    ((hasSum_poisson_uniformization Q' one_ne_zero u).map eval'
      (continuous_apply_apply (e i) (e j))).congr_fun fun _ ↦ rfl
  have hcongr : (fun k : ℕ ↦
      (Real.exp (-(1 : ℝ) * u) * (((1 : ℝ) * u) ^ k / (Nat.factorial k : ℝ))) *
        (A' ^ k) (e i) (e j)) = fun k : ℕ ↦
      (Real.exp (-(1 : ℝ) * u) * (((1 : ℝ) * u) ^ k / (Nat.factorial k : ℝ))) * (A ^ k) i j :=
    funext fun k ↦ by rw [matrix_pow_equiv_apply e hA k i j]
  rw [hcongr] at hs2; exact hs2.unique hs1
private lemma transientCost_equiv_zero {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] (e : S ≃ S') {Q : Matrix S S ℝ} {Q' : Matrix S' S' ℝ}
    (hQ : ∀ i j, Q' (e i) (e j) = Q i j) (b' : S' → ℝ) (T : ℝ) (i : S) :
    transientCost Q' b' 0 T (e i) = transientCost Q (b' ∘ e) 0 T i := by
  have hr' : instantaneousCostRate Q' b' 0 = b' := by ext k; simp [instantaneousCostRate_apply]
  have hr : instantaneousCostRate Q (b' ∘ e) 0 = b' ∘ e := by
    ext k; simp [instantaneousCostRate_apply]
  rw [transientCost_eq_integral, transientCost_eq_integral, hr', hr]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [exp_smul_equiv_apply e hQ u i j]
private def withModifiedCosts (P : FourLevelCallCentre) (γ₁ γ₂ γ₃ γ₄ β : ℝ) :
    FourLevelCallCentre := { P with γ₁ := γ₁, γ₂ := γ₂, γ₃ := γ₃, γ₄ := γ₄, β := β }
private lemma memFourLevelSpace_withModifiedCosts (P : FourLevelCallCentre) (γ₁ γ₂ γ₃ γ₄ β : ℝ)
    (Θ : FourLevelThresholds) (u : FourLevelState) :
    MemFourLevelSpace (withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β) Θ u ↔ MemFourLevelSpace P Θ u := by
  simp only [memFourLevelSpace_iff, withModifiedCosts]
private def equivWithModifiedCosts (P : FourLevelCallCentre) (γ₁ γ₂ γ₃ γ₄ β : ℝ)
    (Θ : FourLevelThresholds) :
    FourLevelSpace P Θ ≃ FourLevelSpace (withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β) Θ where
  toFun s := ⟨s.1, (memFourLevelSpace_withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ s.1).mpr s.2⟩
  invFun s := ⟨s.1, (memFourLevelSpace_withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ s.1).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
private lemma fourLevelGenerator_withModifiedCosts (P : FourLevelCallCentre) (γ₁ γ₂ γ₃ γ₄ β : ℝ)
    (Θ : FourLevelThresholds) (s₁ s₂ : FourLevelSpace P Θ) :
    let e := equivWithModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ
    fourLevelGenerator (withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β) Θ (e s₁) (e s₂) =
      fourLevelGenerator P Θ s₁ s₂ := by
  dsimp only; let e := equivWithModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ
  have h1 : (e s₁).1 = s₁.1 := rfl; have h2 : (e s₂).1 = s₂.1 := rfl
  by_cases hs : s₁ = s₂
  · subst hs; rw [fourLevelGenerator_diag, fourLevelGenerator_diag, h1]
    simp only [fourLevelTotalRate_def, inServiceSame1_apply, inServiceSame2_apply,
      inServiceSame3_apply, inServiceSame4_apply, queueCount1_apply, queueCount2_apply,
      queueCount3_apply, queueCount4_apply, withModifiedCosts]
  · have he : e s₁ ≠ e s₂ := fun h ↦ hs (e.injective h)
    rw [fourLevelGenerator_of_ne _ _ he, fourLevelGenerator_of_ne _ _ hs, h1, h2]
    simp only [fourLevelJumpRate_def, arrNext1_apply, arrNext2_apply, arrNext3_apply,
      srvOverNext1_apply, srvSameNext2_apply, srvOverNext2_apply, srvSameNext3_apply,
      srvOverNext3_apply, srvSameNext4_apply, inServiceSame1_apply, inServiceSame2_apply,
      inServiceSame3_apply, inServiceSame4_apply, queueCount1_apply, queueCount2_apply,
      queueCount3_apply, queueCount4_apply, withModifiedCosts]
private lemma expectedAbandonLossCost_withModifiedCosts (P : FourLevelCallCentre)
    (γ₁ γ₂ γ₃ γ₄ β : ℝ) (Θ : FourLevelThresholds) (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossCost (withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β) Θ T
        (equivWithModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ s) =
      transientCost (fourLevelGenerator P Θ)
        (fun s' ↦ (if s'.1.totalCallers = P.ℓ then totalArrivalRate P * β else 0) +
          ((queueCount1 P s'.1 : ℝ) * P.θ₁ * γ₁ + (queueCount2 P s'.1 : ℝ) * P.θ₂ * γ₂ +
           (queueCount3 P s'.1 : ℝ) * P.θ₃ * γ₃ + (queueCount4 P s'.1 : ℝ) * P.θ₄ * γ₄))
        0 T s := by
  let e := equivWithModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ
  rw [expectedAbandonLossCost_def,
    transientCost_equiv_zero e (fourLevelGenerator_withModifiedCosts P γ₁ γ₂ γ₃ γ₄ β Θ)]
  congr 2; ext s'
  have hs' : (e s').1 = s'.1 := rfl
  rw [Function.comp_apply, fourLevelTotalCostRate_def, fourLevelBlockingRate_def,
    fourLevelAbandonCostRate_def, hs']
  simp only [totalArrivalRate_apply, queueCount1_apply, queueCount2_apply, queueCount3_apply,
    queueCount4_apply, withModifiedCosts]
variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
/-- Parameter set setting `β = 0`, `γ_{lvl} = 1`, and `γ_{j ≠ lvl} = 0`. -/
def withUnitAbandonCost (lvl : Fin 4) : FourLevelCallCentre :=
  { P with γ₁ := if lvl = 0 then 1 else 0, γ₂ := if lvl = 1 then 1 else 0,
           γ₃ := if lvl = 2 then 1 else 0, γ₄ := if lvl = 3 then 1 else 0, β := 0 }
theorem withUnitAbandonCost_def (lvl : Fin 4) :
    withUnitAbandonCost P lvl =
      { P with γ₁ := if lvl = 0 then 1 else 0, γ₂ := if lvl = 1 then 1 else 0,
               γ₃ := if lvl = 2 then 1 else 0, γ₄ := if lvl = 3 then 1 else 0, β := 0 } := by rfl
@[simp, grind =] theorem withUnitAbandonCost_apply (lvl : Fin 4) :
    withUnitAbandonCost P lvl =
      { P with γ₁ := if lvl = 0 then 1 else 0, γ₂ := if lvl = 1 then 1 else 0,
               γ₃ := if lvl = 2 then 1 else 0, γ₄ := if lvl = 3 then 1 else 0, β := 0 } := by rfl
/-- Parameter set setting all `γᵢ = 0` and unit blocking cost `β = 1`. -/
def withUnitBlockingCost : FourLevelCallCentre :=
  { P with γ₁ := 0, γ₂ := 0, γ₃ := 0, γ₄ := 0, β := 1 }
theorem withUnitBlockingCost_def :
    withUnitBlockingCost P = { P with γ₁ := 0, γ₂ := 0, γ₃ := 0, γ₄ := 0, β := 1 } := by rfl
@[simp, grind =] theorem withUnitBlockingCost_apply :
    withUnitBlockingCost P = { P with γ₁ := 0, γ₂ := 0, γ₃ := 0, γ₄ := 0, β := 1 } := by rfl
/-- State-space membership is invariant under `withUnitAbandonCost`. -/
theorem memFourLevelSpace_withUnitAbandonCost (lvl : Fin 4) (u : FourLevelState) :
    MemFourLevelSpace (withUnitAbandonCost P lvl) Θ u ↔ MemFourLevelSpace P Θ u :=
  memFourLevelSpace_withModifiedCosts P _ _ _ _ _ Θ u
/-- State-space membership is invariant under `withUnitBlockingCost`. -/
theorem memFourLevelSpace_withUnitBlockingCost (u : FourLevelState) :
    MemFourLevelSpace (withUnitBlockingCost P) Θ u ↔ MemFourLevelSpace P Θ u :=
  memFourLevelSpace_withModifiedCosts P 0 0 0 0 1 Θ u
/-- Queue length at caller level `lvl : Fin 4` (`0, 1, 2, 3` for levels `1, 2, 3, 4`). -/
def fourLevelQueueCount (lvl : Fin 4) (s : FourLevelState) : ℕ :=
  match lvl with
  | 0 => queueCount1 P s | 1 => queueCount2 P s | 2 => queueCount3 P s | 3 => queueCount4 P s
theorem fourLevelQueueCount_def (lvl : Fin 4) (s : FourLevelState) :
    fourLevelQueueCount P lvl s =
      match lvl with
      | 0 => queueCount1 P s | 1 => queueCount2 P s
      | 2 => queueCount3 P s | 3 => queueCount4 P s := by rfl
@[simp, grind =] theorem fourLevelQueueCount_zero (s : FourLevelState) :
    fourLevelQueueCount P 0 s = queueCount1 P s := by rfl
@[simp, grind =] theorem fourLevelQueueCount_one (s : FourLevelState) :
    fourLevelQueueCount P 1 s = queueCount2 P s := by rfl
@[simp, grind =] theorem fourLevelQueueCount_two (s : FourLevelState) :
    fourLevelQueueCount P 2 s = queueCount3 P s := by rfl
@[simp, grind =] theorem fourLevelQueueCount_three (s : FourLevelState) :
    fourLevelQueueCount P 3 s = queueCount4 P s := by rfl
/-- Per-caller exponential abandonment rate `θ_{lvl}` at caller level `lvl : Fin 4`. -/
def fourLevelAbandonRate (lvl : Fin 4) : ℝ :=
  match lvl with | 0 => P.θ₁ | 1 => P.θ₂ | 2 => P.θ₃ | 3 => P.θ₄
theorem fourLevelAbandonRate_def (lvl : Fin 4) :
    fourLevelAbandonRate P lvl =
      match lvl with | 0 => P.θ₁ | 1 => P.θ₂ | 2 => P.θ₃ | 3 => P.θ₄ := by rfl
@[simp, grind =] theorem fourLevelAbandonRate_zero : fourLevelAbandonRate P 0 = P.θ₁ := by rfl
@[simp, grind =] theorem fourLevelAbandonRate_one : fourLevelAbandonRate P 1 = P.θ₂ := by rfl
@[simp, grind =] theorem fourLevelAbandonRate_two : fourLevelAbandonRate P 2 = P.θ₃ := by rfl
@[simp, grind =] theorem fourLevelAbandonRate_three : fourLevelAbandonRate P 3 = P.θ₄ := by rfl
/-- Expected number of abandonments by callers of level `lvl : Fin 4` during `[0, T]`. -/
noncomputable def expectedLevelAbandonments (lvl : Fin 4) (T : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  expectedAbandonLossCost (withUnitAbandonCost P lvl) Θ T
    ⟨s.1, (memFourLevelSpace_withUnitAbandonCost P Θ lvl s.1).mpr s.2⟩
theorem expectedLevelAbandonments_def (lvl : Fin 4) (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedLevelAbandonments P Θ lvl T s =
      expectedAbandonLossCost (withUnitAbandonCost P lvl) Θ T
        ⟨s.1, (memFourLevelSpace_withUnitAbandonCost P Θ lvl s.1).mpr s.2⟩ := by rfl
/-- At horizon `T = 0`, expected abandonments at every level vanish. -/
@[simp, grind =] theorem expectedLevelAbandonments_zero (lvl : Fin 4) (s : FourLevelSpace P Θ) :
    expectedLevelAbandonments P Θ lvl 0 s = 0 := by
  rw [expectedLevelAbandonments_def, expectedAbandonLossCost_zero]
/-- Intrinsic `transientCost` representation of `expectedLevelAbandonments`. -/
theorem expectedLevelAbandonments_eq_transientCost (lvl : Fin 4) (T : ℝ)
    (s : FourLevelSpace P Θ) : expectedLevelAbandonments P Θ lvl T s =
      transientCost (fourLevelGenerator P Θ)
        (fun s' ↦ (fourLevelQueueCount P lvl s'.1 : ℝ) * fourLevelAbandonRate P lvl) 0 T s := by
  rw [expectedLevelAbandonments_def]
  change expectedAbandonLossCost (withModifiedCosts P (if lvl = 0 then 1 else 0)
    (if lvl = 1 then 1 else 0) (if lvl = 2 then 1 else 0) (if lvl = 3 then 1 else 0) 0) Θ T
    (equivWithModifiedCosts P _ _ _ _ _ Θ s) = _
  rw [expectedAbandonLossCost_withModifiedCosts]; congr 2; ext s'; fin_cases lvl <;> simp
/-- Expected number of callers blocked at capacity `ℓ` during `[0, T]` starting from `s`. -/
noncomputable def expectedBlockedCallers (T : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  expectedAbandonLossCost (withUnitBlockingCost P) Θ T
    ⟨s.1, (memFourLevelSpace_withUnitBlockingCost P Θ s.1).mpr s.2⟩
theorem expectedBlockedCallers_def (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedBlockedCallers P Θ T s = expectedAbandonLossCost (withUnitBlockingCost P) Θ T
      ⟨s.1, (memFourLevelSpace_withUnitBlockingCost P Θ s.1).mpr s.2⟩ := by rfl
/-- At horizon `T = 0`, expected blocked callers vanish. -/
@[simp, grind =] theorem expectedBlockedCallers_zero (s : FourLevelSpace P Θ) :
    expectedBlockedCallers P Θ 0 s = 0 := by
  rw [expectedBlockedCallers_def, expectedAbandonLossCost_zero]
/-- Intrinsic `transientCost` representation of `expectedBlockedCallers`. -/
theorem expectedBlockedCallers_eq_transientCost (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedBlockedCallers P Θ T s = transientCost (fourLevelGenerator P Θ)
      (fun s' ↦ if s'.1.totalCallers = P.ℓ then totalArrivalRate P else 0) 0 T s := by
  rw [expectedBlockedCallers_def]
  change expectedAbandonLossCost (withModifiedCosts P 0 0 0 0 1) Θ T
    (equivWithModifiedCosts P 0 0 0 0 1 Θ s) = _
  rw [expectedAbandonLossCost_withModifiedCosts]; congr 2; ext s'; simp
/-- **Exact linear cost decomposition**: `expectedAbandonLossCost` equals `β` times
`expectedBlockedCallers` plus `∑ᵢ γᵢ * expectedLevelAbandonments`. -/
theorem expectedAbandonLossCost_eq_sum (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossCost P Θ T s = P.β * expectedBlockedCallers P Θ T s +
      P.γ₁ * expectedLevelAbandonments P Θ 0 T s + P.γ₂ * expectedLevelAbandonments P Θ 1 T s +
      P.γ₃ * expectedLevelAbandonments P Θ 2 T s + P.γ₄ * expectedLevelAbandonments P Θ 3 T s := by
  let Q := fourLevelGenerator P Θ
  let b₀ : FourLevelSpace P Θ → ℝ :=
    fun s' ↦ if s'.1.totalCallers = P.ℓ then totalArrivalRate P else 0
  let a₁ : FourLevelSpace P Θ → ℝ := fun s' ↦ (queueCount1 P s'.1 : ℝ) * P.θ₁
  let a₂ : FourLevelSpace P Θ → ℝ := fun s' ↦ (queueCount2 P s'.1 : ℝ) * P.θ₂
  let a₃ : FourLevelSpace P Θ → ℝ := fun s' ↦ (queueCount3 P s'.1 : ℝ) * P.θ₃
  let a₄ : FourLevelSpace P Θ → ℝ := fun s' ↦ (queueCount4 P s'.1 : ℝ) * P.θ₄
  have hrate : fourLevelTotalCostRate P Θ =
      P.β • b₀ + P.γ₁ • a₁ + P.γ₂ • a₂ + P.γ₃ • a₃ + P.γ₄ • a₄ := by
    ext s'; simp only [fourLevelTotalCostRate_def, fourLevelBlockingRate_def,
      fourLevelAbandonCostRate_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b₀, a₁, a₂, a₃, a₄]
    split_ifs <;> ring
  have hz : (0 : FourLevelSpace P Θ → FourLevelSpace P Θ → ℝ) =
      P.β • 0 + P.γ₁ • 0 + P.γ₂ • 0 + P.γ₃ • 0 + P.γ₄ • 0 := by simp
  rw [expectedAbandonLossCost_def, expectedBlockedCallers_eq_transientCost,
    expectedLevelAbandonments_eq_transientCost, expectedLevelAbandonments_eq_transientCost,
    expectedLevelAbandonments_eq_transientCost, expectedLevelAbandonments_eq_transientCost]
  simp only [fourLevelQueueCount_zero, fourLevelQueueCount_one, fourLevelQueueCount_two,
    fourLevelQueueCount_three, fourLevelAbandonRate_zero, fourLevelAbandonRate_one,
    fourLevelAbandonRate_two, fourLevelAbandonRate_three]
  change transientCost Q (fourLevelTotalCostRate P Θ) 0 T s =
    P.β * transientCost Q b₀ 0 T s + P.γ₁ * transientCost Q a₁ 0 T s +
      P.γ₂ * transientCost Q a₂ 0 T s + P.γ₃ * transientCost Q a₃ 0 T s +
      P.γ₄ * transientCost Q a₄ 0 T s
  rw [hrate]; nth_rw 1 [hz]; simp only [transientCost_add, transientCost_smul]
/-- Expected cumulative caller-time spent waiting in the level-`lvl` queue over `[0, T]`. -/
noncomputable def expectedCumulativeQueueWait (lvl : Fin 4) (T : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  ∫ u in (0 : ℝ)..T, ∑ s' : FourLevelSpace P Θ,
    NormedSpace.exp (u • fourLevelGenerator P Θ) s s' * (fourLevelQueueCount P lvl s'.1 : ℝ)
theorem expectedCumulativeQueueWait_def (lvl : Fin 4) (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedCumulativeQueueWait P Θ lvl T s = ∫ u in (0 : ℝ)..T, ∑ s' : FourLevelSpace P Θ,
      NormedSpace.exp (u • fourLevelGenerator P Θ) s s' * (fourLevelQueueCount P lvl s'.1 : ℝ) := by
  rfl
/-- At horizon `T = 0`, `expectedCumulativeQueueWait` vanishes. -/
@[simp, grind =] theorem expectedCumulativeQueueWait_zero (lvl : Fin 4) (s : FourLevelSpace P Θ) :
    expectedCumulativeQueueWait P Θ lvl 0 s = 0 := by simp [expectedCumulativeQueueWait_def]
/-- Identification of `expectedCumulativeQueueWait` as `transientCost`. -/
theorem expectedCumulativeQueueWait_eq_transientCost (lvl : Fin 4) (T : ℝ)
    (s : FourLevelSpace P Θ) : expectedCumulativeQueueWait P Θ lvl T s =
      transientCost (fourLevelGenerator P Θ)
        (fun s' ↦ (fourLevelQueueCount P lvl s'.1 : ℝ)) 0 T s := by
  have hr : instantaneousCostRate (fourLevelGenerator P Θ)
      (fun s' ↦ (fourLevelQueueCount P lvl s'.1 : ℝ)) 0 =
      fun s' ↦ (fourLevelQueueCount P lvl s'.1 : ℝ) := by ext k; simp [instantaneousCostRate_apply]
  rw [transientCost_eq_integral, hr, expectedCumulativeQueueWait_def]; rfl
/-- Nonnegativity of `expectedCumulativeQueueWait` for `HasNonnegFourLevelParams P` and `0 ≤ T`. -/
theorem expectedCumulativeQueueWait_nonneg {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) (lvl : Fin 4) {T : ℝ} (hT : 0 ≤ T)
    (s : FourLevelSpace P Θ) : 0 ≤ expectedCumulativeQueueWait P Θ lvl T s := by
  rw [expectedCumulativeQueueWait_eq_transientCost]
  exact transientCost_nonneg (isMarkovGenerator_fourLevelGenerator hP Θ)
    (fun _ ↦ Nat.cast_nonneg _) (fun _ _ _ ↦ le_rfl) hT s
/-- **Waiting-time / abandonment proportionality**: `expectedLevelAbandonments` equals
`fourLevelAbandonRate P lvl * expectedCumulativeQueueWait`. -/
theorem expectedLevelAbandonments_eq_mul_expectedCumulativeQueueWait (lvl : Fin 4) (T : ℝ)
    (s : FourLevelSpace P Θ) : expectedLevelAbandonments P Θ lvl T s =
      fourLevelAbandonRate P lvl * expectedCumulativeQueueWait P Θ lvl T s := by
  rw [expectedLevelAbandonments_eq_transientCost, expectedCumulativeQueueWait_eq_transientCost]
  have hsmul : (fun s' : FourLevelSpace P Θ ↦
      (fourLevelQueueCount P lvl s'.1 : ℝ) * fourLevelAbandonRate P lvl) =
      fourLevelAbandonRate P lvl • (fun s' : FourLevelSpace P Θ ↦
        (fourLevelQueueCount P lvl s'.1 : ℝ)) := by
    ext s'; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hz : (0 : FourLevelSpace P Θ → FourLevelSpace P Θ → ℝ) =
      fourLevelAbandonRate P lvl • 0 := by simp
  rw [hsmul]; nth_rw 1 [hz]
  exact transientCost_smul (fourLevelGenerator P Θ) (fourLevelAbandonRate P lvl) _ 0 T s
/-- For `0 < fourLevelAbandonRate P lvl`, `expectedCumulativeQueueWait` equals
`expectedLevelAbandonments / fourLevelAbandonRate P lvl`. -/
theorem expectedCumulativeQueueWait_eq_div (lvl : Fin 4) (T : ℝ) (s : FourLevelSpace P Θ)
    (hθ : 0 < fourLevelAbandonRate P lvl) : expectedCumulativeQueueWait P Θ lvl T s =
      expectedLevelAbandonments P Θ lvl T s / fourLevelAbandonRate P lvl := by
  rw [expectedLevelAbandonments_eq_mul_expectedCumulativeQueueWait,
    mul_div_cancel_left₀ _ hθ.ne']
/-- **Existence of an optimal admissible reservation threshold vector** minimizing expected
transient cost from the empty call centre state over `[0, T]`. -/
theorem exists_optimal_cost_thresholds (T : ℝ) :
    ∃ Θ_opt ∈ admissibleThresholdsFinset P, IsAdmissibleThresholds P Θ_opt ∧
      ∀ Θ', IsAdmissibleThresholds P Θ' →
        expectedAbandonLossCost P Θ_opt T (emptyFourLevelSpaceState P Θ_opt) ≤
          expectedAbandonLossCost P Θ' T (emptyFourLevelSpaceState P Θ') := by
  obtain ⟨Θ_opt, hmem, hmin⟩ := Finset.exists_min_image (admissibleThresholdsFinset P)
    (fun Θ' ↦ expectedAbandonLossCost P Θ' T (emptyFourLevelSpaceState P Θ'))
    (admissibleThresholdsFinset_nonempty P)
  exact ⟨Θ_opt, hmem, (mem_admissibleThresholdsFinset P Θ_opt).mp hmem,
    fun Θ' hΘ' ↦ hmin Θ' ((mem_admissibleThresholdsFinset P Θ').mpr hΘ')⟩
/-- **Existence of a worst-case admissible reservation threshold vector** maximizing expected
transient cost from the empty call centre state over `[0, T]`. -/
theorem exists_max_cost_thresholds (T : ℝ) :
    ∃ Θ_max ∈ admissibleThresholdsFinset P, IsAdmissibleThresholds P Θ_max ∧
      ∀ Θ', IsAdmissibleThresholds P Θ' →
        expectedAbandonLossCost P Θ' T (emptyFourLevelSpaceState P Θ') ≤
          expectedAbandonLossCost P Θ_max T (emptyFourLevelSpaceState P Θ_max) := by
  obtain ⟨Θ_max, hmem, hmax⟩ := Finset.exists_max_image (admissibleThresholdsFinset P)
    (fun Θ' ↦ expectedAbandonLossCost P Θ' T (emptyFourLevelSpaceState P Θ'))
    (admissibleThresholdsFinset_nonempty P)
  exact ⟨Θ_max, hmem, (mem_admissibleThresholdsFinset P Θ_max).mp hmem,
    fun Θ' hΘ' ↦ hmax Θ' ((mem_admissibleThresholdsFinset P Θ').mpr hΘ')⟩
/-- Euler-accelerated Abate–Whitt numerical Laplace inversion approximant of order `M₁` and
truncation index `M₂` with damping `a` for `expectedAbandonLossCost P Θ T s`. -/
noncomputable def expectedAbandonLossEulerApprox (a : ℝ) (M₁ M₂ : ℕ) (T : ℝ)
    (s : FourLevelSpace P Θ) : ℝ :=
  eulerAccel (abateWhittPartialSum (fun u ↦ expectedAbandonLossCost P Θ u s) a T) M₁ M₂
theorem expectedAbandonLossEulerApprox_def (a : ℝ) (M₁ M₂ : ℕ) (T : ℝ) (s : FourLevelSpace P Θ) :
    expectedAbandonLossEulerApprox P Θ a M₁ M₂ T s =
      eulerAccel (abateWhittPartialSum (fun u ↦ expectedAbandonLossCost P Θ u s) a T) M₁ M₂ := by
  rfl
/-- Identification of `expectedAbandonLossEulerApprox` with `abateWhittEulerApprox`. -/
theorem expectedAbandonLossEulerApprox_eq_abateWhittEulerApprox (a : ℝ) (M₁ M₂ : ℕ) (T : ℝ)
    (s : FourLevelSpace P Θ) : expectedAbandonLossEulerApprox P Θ a M₁ M₂ T s =
      abateWhittEulerApprox (fun u ↦ expectedAbandonLossCost P Θ u s) a M₁ M₂ T := by
  rw [expectedAbandonLossEulerApprox_def, abateWhittEulerApprox_def]
/-- Order-zero Euler acceleration reduces `expectedAbandonLossEulerApprox` to
`abateWhittPartialSum`. -/
@[simp, grind =] theorem expectedAbandonLossEulerApprox_zero_order (a : ℝ) (M₂ : ℕ) (T : ℝ)
    (s : FourLevelSpace P Θ) : expectedAbandonLossEulerApprox P Θ a 0 M₂ T s =
      abateWhittPartialSum (fun u ↦ expectedAbandonLossCost P Θ u s) a T M₂ := by
  rw [expectedAbandonLossEulerApprox_def, eulerAccel_zero_left]
/-- The zero-frequency Abate–Whitt quadrature term `k = 0` evaluates directly via
`fourLevelCostXi / fourLevelCostPsi` at `s_lap = a / (2 * T)`. -/
theorem abateWhittTerm_zero_expectedAbandonLossCost {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {a T : ℝ} (ha : 0 < a)
    (hT : 0 < T) (s : FourLevelSpace P Θ) :
    abateWhittTerm (fun u ↦ expectedAbandonLossCost P Θ u s) a T 0 =
      fourLevelCostXi P Θ (a / (2 * T)) s / fourLevelCostPsi P (a / (2 * T)) s.1 := by
  have hs : 0 < a / (2 * T) := div_pos ha (by positivity)
  rw [abateWhittTerm_zero, ← expectedAbandonLossLaplace_eq_realLaplaceTransform,
    expectedAbandonLossLaplace_eq_xi_div_psi hP Θ hs s]
private lemma expectedAbandonLossCost_exp_bounds {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {γ : ℝ} (hγ : 0 < γ)
    (s : FourLevelSpace P Θ) :
    let Q := fourLevelGenerator P Θ
    let v := fourLevelTotalCostRate P Θ
    let M := ∑ j : FourLevelSpace P Θ, |v j|
    (∀ u > 0, |expectedAbandonLossCost P Θ u s| ≤ (M * γ⁻¹) * Real.exp (γ * u)) ∧
    (∀ u > 0, |(NormedSpace.exp (u • Q) *ᵥ v) s| ≤ M * Real.exp (γ * u)) := by
  dsimp only; set Q := fourLevelGenerator P Θ; set v := fourLevelTotalCostRate P Θ
  set M := ∑ j : FourLevelSpace P Θ, |v j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (v j)
  have hsub := IsMarkovGenerator.isSubMarkovGenerator (isMarkovGenerator_fourLevelGenerator hP Θ)
  have hpt : ∀ τ : ℝ, 0 ≤ τ → |(NormedSpace.exp (τ • Q) *ᵥ v) s| ≤ M := fun τ hτ ↦ by
    have hnn := isEntrywiseNonneg_exp_smul_of_isSubMarkovGenerator hsub hτ
    calc |(NormedSpace.exp (τ • Q) *ᵥ v) s|
        ≤ ∑ j, |NormedSpace.exp (τ • Q) s j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, NormedSpace.exp (τ • Q) s j * |v j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hnn.apply s j)]
      _ ≤ ∑ j, 1 * |v j| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (exp_smul_apply_le_one_of_isSubMarkovGenerator hsub hτ s j) (abs_nonneg (v j))
      _ = M := by simp [M]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ (hpt u hu.le).trans
    (le_mul_of_one_le_right hM_nn (Real.one_le_exp (by positivity)))⟩
  have hcont : Continuous fun τ : ℝ ↦ |(NormedSpace.exp (τ • Q) *ᵥ v) s| := by
    simp only [Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply_apply s j).comp (Matrix.continuous_exp_smul Q)).mul continuous_const).abs
  have hlin : |expectedAbandonLossCost P Θ u s| ≤ M * u := by
    calc |expectedAbandonLossCost P Θ u s|
        = |∫ τ in (0 : ℝ)..u, (NormedSpace.exp (τ • Q) *ᵥ v) s| := by
            rw [expectedAbandonLossCost_eq_integral]
      _ ≤ ∫ τ in (0 : ℝ)..u, |(NormedSpace.exp (τ • Q) *ᵥ v) s| :=
            intervalIntegral.abs_integral_le_integral_abs hu.le
      _ ≤ ∫ _ in (0 : ℝ)..u, M :=
            intervalIntegral.integral_mono_on hu.le (hcont.intervalIntegrable 0 u)
              intervalIntegrable_const fun τ hτ ↦ hpt τ hτ.1
      _ = M * u := by simp [mul_comm]
  have hu_exp : u ≤ γ⁻¹ * Real.exp (γ * u) := by
    have h1 : γ * u ≤ Real.exp (γ * u) :=
      (by linarith : γ * u ≤ γ * u + 1).trans (Real.add_one_le_exp (γ * u))
    calc u = γ⁻¹ * (γ * u) := by field_simp [hγ.ne']
      _ ≤ γ⁻¹ * Real.exp (γ * u) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ.le)
  exact hlin.trans ((mul_le_mul_of_nonneg_left hu_exp hM_nn).trans_eq (by ring))
/-- Unconditional summability of Abate–Whitt quadrature modes for `expectedAbandonLossCost`. -/
theorem summable_abateWhittTerm_expectedAbandonLossCost {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {a T : ℝ} (ha : 0 < a)
    (hT : 0 < T) (s : FourLevelSpace P Θ) :
    Summable (fun k : ℕ ↦
      abateWhittTerm (fun u ↦ expectedAbandonLossCost P Θ u s) a T (k + 1)) := by
  let γ : ℝ := a / (4 * T); have hγ_pos : 0 < γ := div_pos ha (by positivity)
  have hγ_lt : γ < a / (2 * T) := by
    have h2 : 0 < a / (2 * T) := div_pos ha (by positivity)
    have heq : γ = (a / (2 * T)) / 2 := by dsimp [γ]; ring
    linarith
  obtain ⟨hb, hb'⟩ := expectedAbandonLossCost_exp_bounds hP Θ hγ_pos s
  have hcont : Continuous fun u : ℝ ↦ expectedAbandonLossCost P Θ u s :=
    Differentiable.continuous fun u ↦
      (hasDerivAt_expectedAbandonLossCost_exp P Θ u s).differentiableAt
  exact summable_abateWhittTerm_of_hasDeriv_right hT hγ_lt hcont.continuousOn
    (fun u _ ↦ (hasDerivAt_expectedAbandonLossCost_exp P Θ u s).hasDerivWithinAt) hb hb'
/-- **Abate–Whitt Euler numerical inversion convergence** for `expectedAbandonLossCost`. -/
theorem tendsto_expectedAbandonLossEulerApprox_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {a T : ℝ} (ha : 0 < a)
    (hT : 0 < T) (M₁ : ℕ) (s : FourLevelSpace P Θ) :
    Tendsto (fun M₂ : ℕ ↦ expectedAbandonLossEulerApprox P Θ a M₁ M₂ T s) atTop
      (𝓝 (abateWhittDisc (fun u ↦ expectedAbandonLossCost P Θ u s) a T)) := by
  simp_rw [expectedAbandonLossEulerApprox_eq_abateWhittEulerApprox]
  exact tendsto_abateWhittEulerApprox_atTop
    (summable_abateWhittTerm_expectedAbandonLossCost hP Θ ha hT s) M₁
/-- **Exact Poisson-summation aliasing identity** for Abate–Whitt inversion of
`expectedAbandonLossCost`. -/
theorem abateWhittDisc_expectedAbandonLossCost_sub {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {a T : ℝ} (ha : 0 < a)
    (hT : 0 < T) (s : FourLevelSpace P Θ) :
    abateWhittDisc (fun u ↦ expectedAbandonLossCost P Θ u s) a T -
        expectedAbandonLossCost P Θ T s =
      ∑' k : ℕ, abateWhittAliasingTerm (fun u ↦ expectedAbandonLossCost P Θ u s) a T k ∧
    0 ≤ abateWhittDisc (fun u ↦ expectedAbandonLossCost P Θ u s) a T -
        expectedAbandonLossCost P Θ T s := by
  let γ : ℝ := a / (4 * T); have hγ_pos : 0 < γ := div_pos ha (by positivity)
  have hγ_lt : γ < a / (2 * T) := by
    have h2 : 0 < a / (2 * T) := div_pos ha (by positivity)
    have heq : γ = (a / (2 * T)) / 2 := by dsimp [γ]; ring
    linarith
  obtain ⟨hb, hb'⟩ := expectedAbandonLossCost_exp_bounds hP Θ hγ_pos s
  have hcont : Continuous fun u : ℝ ↦ expectedAbandonLossCost P Θ u s :=
    Differentiable.continuous fun u ↦
      (hasDerivAt_expectedAbandonLossCost_exp P Θ u s).differentiableAt
  have halias := abateWhittDisc_sub_eq_tsum_of_hasDeriv_right hT hγ_lt hcont.continuousOn
    (fun u _ ↦ (hasDerivAt_expectedAbandonLossCost_exp P Θ u s).hasDerivWithinAt) hb hb'
  exact ⟨halias, abateWhittDisc_sub_nonneg_of_aliasing_eq hT
    (fun _ ht ↦ expectedAbandonLossCost_nonneg hP Θ ht.le s) halias⟩
end CostDecompositionAndEuler

/-! ### 3. Expected occupation times, Appendix C Laplace equations, and arrival distributions -/

section OccupationAndArrival
variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
/-- Expected time spent by the four-level CTMC in state `s` during `[0, T]` from initial `ν₀`. -/
noncomputable def fourLevelOccupationTime (T : ℝ) (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  occupationTime (fourLevelGenerator P Θ) T ν₀ s
theorem fourLevelOccupationTime_def (T : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationTime P Θ T ν₀ s = occupationTime (fourLevelGenerator P Θ) T ν₀ s := by rfl
/-- At horizon `T = 0`, `fourLevelOccupationTime` vanishes. -/
@[simp, grind =] theorem fourLevelOccupationTime_zero (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationTime P Θ 0 ν₀ s = 0 := by
  rw [fourLevelOccupationTime_def, occupationTime_zero]
/-- Nonnegativity of `fourLevelOccupationTime` for `HasNonnegFourLevelParams P` and `0 ≤ T`. -/
theorem fourLevelOccupationTime_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 ≤ T) (ν₀ s : FourLevelSpace P Θ) :
    0 ≤ fourLevelOccupationTime P Θ T ν₀ s := by
  rw [fourLevelOccupationTime_def]
  exact occupationTime_nonneg (isMarkovGenerator_fourLevelGenerator hP Θ) hT ν₀ s
/-- Total occupation time across all states in `FourLevelSpace P Θ` during `[0, T]` equals `T`. -/
theorem sum_fourLevelOccupationTime_eq {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    ∑ s : FourLevelSpace P Θ, fourLevelOccupationTime P Θ T ν₀ s = T := by
  simp_rw [fourLevelOccupationTime_def]
  exact sum_occupationTime_eq (isMarkovGenerator_fourLevelGenerator hP Θ) T ν₀
/-- Decomposition of `expectedCumulativeQueueWait` via `fourLevelOccupationTime`. -/
theorem expectedCumulativeQueueWait_eq_sum_occupationTime (lvl : Fin 4) (T : ℝ)
    (ν₀ : FourLevelSpace P Θ) : expectedCumulativeQueueWait P Θ lvl T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        fourLevelOccupationTime P Θ T ν₀ s * (fourLevelQueueCount P lvl s.1 : ℝ) := by
  rw [expectedCumulativeQueueWait_def, intervalIntegral.integral_finsetSum fun s _ ↦
    (Matrix.intervalIntegrable_apply_of_continuous
      (Matrix.continuous_exp_smul (fourLevelGenerator P Θ)) 0 T ν₀ s).mul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, fourLevelOccupationTime_def, occupationTime_def,
    Matrix.matrixIntervalIntegral_apply]
/-- First-step sojourn integral equation for `fourLevelOccupationTime`. -/
theorem fourLevelOccupationTime_eq_firstStep {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) (T : ℝ)
    (ν₀ s : FourLevelSpace P Θ) :
    let κ := fourLevelTotalRate P ν₀.1
    fourLevelOccupationTime P Θ T ν₀ s =
      Real.exp (-κ * T) * (if ν₀ = s then T else 0) +
        ∫ x in (0 : ℝ)..T, Real.exp (-κ * x) *
          ((if ν₀ = s then κ * x else 0) +
            ∑ ν' ∈ Finset.univ.erase ν₀,
              fourLevelGenerator P Θ ν₀ ν' * fourLevelOccupationTime P Θ (T - x) ν' s) := by
  dsimp only; simp_rw [fourLevelOccupationTime_def]
  simpa only [departureRate_fourLevelGenerator] using
    occupationTime_eq_firstStep_integral (isMarkovGenerator_fourLevelGenerator hP Θ) T ν₀ s
/-- Unilateral real Laplace transform of `T ↦ fourLevelOccupationTime P Θ T ν₀ s` at `s_lap`. -/
noncomputable def fourLevelOccupationLaplace (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  occupationTimeLaplace (fourLevelGenerator P Θ) s_lap ν₀ s
theorem fourLevelOccupationLaplace_def (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationLaplace P Θ s_lap ν₀ s =
      occupationTimeLaplace (fourLevelGenerator P Θ) s_lap ν₀ s := by rfl
/-- Direct representation of `fourLevelOccupationLaplace` via `realLaplaceTransform`. -/
theorem fourLevelOccupationLaplace_eq_realLaplaceTransform (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : fourLevelOccupationLaplace P Θ s_lap ν₀ s =
      LaplaceTransform.realLaplaceTransform (fun T ↦ fourLevelOccupationTime P Θ T ν₀ s) s_lap := by
  simp_rw [fourLevelOccupationLaplace_def, occupationTimeLaplace_def, fourLevelOccupationTime_def]
/-- Resolvent entry identity `fourLevelOccupationLaplace = s_lap⁻¹ * ctmcResolvent`. -/
theorem fourLevelOccupationLaplace_eq_resolvent {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationLaplace P Θ s_lap ν₀ s =
      s_lap⁻¹ * ctmcResolvent (fourLevelGenerator P Θ) s_lap ν₀ s := by
  rw [fourLevelOccupationLaplace_def,
    occupationTimeLaplace_eq_resolvent (isMarkovGenerator_fourLevelGenerator hP Θ) hs ν₀ s]
/-- Denominator `ψ^s(s_lap) = fourLevelTotalRate P u + s_lap` of occupation-time Laplace equations.
-/
def fourLevelOccupationPsi (s_lap : ℝ) (u : FourLevelState) : ℝ := fourLevelTotalRate P u + s_lap
theorem fourLevelOccupationPsi_def (s_lap : ℝ) (u : FourLevelState) :
    fourLevelOccupationPsi P s_lap u = fourLevelTotalRate P u + s_lap := by rfl
@[simp, grind =] theorem fourLevelOccupationPsi_apply (s_lap : ℝ) (u : FourLevelState) :
    fourLevelOccupationPsi P s_lap u = fourLevelTotalRate P u + s_lap := by rfl
/-- `fourLevelOccupationPsi` coincides with `fourLevelCostPsi`. -/
theorem fourLevelOccupationPsi_eq_fourLevelCostPsi (s_lap : ℝ) (u : FourLevelState) :
    fourLevelOccupationPsi P s_lap u = fourLevelCostPsi P s_lap u := by rfl
/-- Intrinsic sixteen-term numerator operator `ξ^s` of the occupation-time Laplace equation. -/
noncomputable def fourLevelOccupationXiOf (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  (if ν₀ = s then 1 / s_lap else 0) +
  (if hcap : ν₀.1.totalCallers < P.ℓ then
    P.«λ₁» * f ⟨arrNext1 P Θ ν₀.1, memFourLevelSpace_arrNext1 ν₀.2 hcap⟩ +
    P.«λ₂» * f ⟨arrNext2 P Θ ν₀.1, memFourLevelSpace_arrNext2 ν₀.2 hcap⟩ +
    P.«λ₃» * f ⟨arrNext3 P Θ ν₀.1, memFourLevelSpace_arrNext3 ν₀.2 hcap⟩ +
    P.«λ₄» * f ⟨arrNext4 ν₀.1, memFourLevelSpace_arrNext4 ν₀.2 hcap⟩ else 0) +
  (inServiceSame1 P ν₀.1 : ℝ) * P.μ₁ * f (srvSameNext1Space ν₀) +
  (ν₀.1.a₁ : ℝ) * P.μ₁' * f (srvOverNext1Space ν₀) +
  (inServiceSame2 P ν₀.1 : ℝ) * P.μ₂ * f (srvSameNext2Space ν₀) +
  (ν₀.1.b₁ : ℝ) * P.μ₂' * f (srvOverNext2Space ν₀) +
  (inServiceSame3 P ν₀.1 : ℝ) * P.μ₃ * f (srvSameNext3Space ν₀) +
  (ν₀.1.c₁ : ℝ) * P.μ₃' * f (srvOverNext3Space ν₀) +
  (inServiceSame4 P ν₀.1 : ℝ) * P.μ₄ * f (srvSameNext4Space ν₀) +
  (queueCount1 P ν₀.1 : ℝ) * P.θ₁ * f (abNext1Space ν₀) +
  (queueCount2 P ν₀.1 : ℝ) * P.θ₂ * f (abNext2Space ν₀) +
  (queueCount3 P ν₀.1 : ℝ) * P.θ₃ * f (abNext3Space ν₀) +
  (queueCount4 P ν₀.1 : ℝ) * P.θ₄ * f (abNext4Space ν₀)
theorem fourLevelOccupationXiOf_def (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : fourLevelOccupationXiOf P Θ f s_lap ν₀ s =
      (if ν₀ = s then 1 / s_lap else 0) +
      (if hcap : ν₀.1.totalCallers < P.ℓ then
        P.«λ₁» * f ⟨arrNext1 P Θ ν₀.1, memFourLevelSpace_arrNext1 ν₀.2 hcap⟩ +
        P.«λ₂» * f ⟨arrNext2 P Θ ν₀.1, memFourLevelSpace_arrNext2 ν₀.2 hcap⟩ +
        P.«λ₃» * f ⟨arrNext3 P Θ ν₀.1, memFourLevelSpace_arrNext3 ν₀.2 hcap⟩ +
        P.«λ₄» * f ⟨arrNext4 ν₀.1, memFourLevelSpace_arrNext4 ν₀.2 hcap⟩ else 0) +
      (inServiceSame1 P ν₀.1 : ℝ) * P.μ₁ * f (srvSameNext1Space ν₀) +
      (ν₀.1.a₁ : ℝ) * P.μ₁' * f (srvOverNext1Space ν₀) +
      (inServiceSame2 P ν₀.1 : ℝ) * P.μ₂ * f (srvSameNext2Space ν₀) +
      (ν₀.1.b₁ : ℝ) * P.μ₂' * f (srvOverNext2Space ν₀) +
      (inServiceSame3 P ν₀.1 : ℝ) * P.μ₃ * f (srvSameNext3Space ν₀) +
      (ν₀.1.c₁ : ℝ) * P.μ₃' * f (srvOverNext3Space ν₀) +
      (inServiceSame4 P ν₀.1 : ℝ) * P.μ₄ * f (srvSameNext4Space ν₀) +
      (queueCount1 P ν₀.1 : ℝ) * P.θ₁ * f (abNext1Space ν₀) +
      (queueCount2 P ν₀.1 : ℝ) * P.θ₂ * f (abNext2Space ν₀) +
      (queueCount3 P ν₀.1 : ℝ) * P.θ₃ * f (abNext3Space ν₀) +
      (queueCount4 P ν₀.1 : ℝ) * P.θ₄ * f (abNext4Space ν₀) := by rfl
/-- Zero-extended sixteen-term numerator operator `ξ^s` via `extendFourLevel P Θ f`. -/
noncomputable def fourLevelOccupationXiExtendOf (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  let g := extendFourLevel P Θ f
  (if ν₀ = s then 1 / s_lap else 0) +
  (if ν₀.1.totalCallers < P.ℓ then
    P.«λ₁» * g (arrNext1 P Θ ν₀.1) + P.«λ₂» * g (arrNext2 P Θ ν₀.1) +
    P.«λ₃» * g (arrNext3 P Θ ν₀.1) + P.«λ₄» * g (arrNext4 ν₀.1) else 0) +
  (inServiceSame1 P ν₀.1 : ℝ) * P.μ₁ * g (srvSameNext1 ν₀.1) +
  (ν₀.1.a₁ : ℝ) * P.μ₁' * g (srvOverNext1 P Θ ν₀.1) +
  (inServiceSame2 P ν₀.1 : ℝ) * P.μ₂ * g (srvSameNext2 P Θ ν₀.1) +
  (ν₀.1.b₁ : ℝ) * P.μ₂' * g (srvOverNext2 P Θ ν₀.1) +
  (inServiceSame3 P ν₀.1 : ℝ) * P.μ₃ * g (srvSameNext3 P Θ ν₀.1) +
  (ν₀.1.c₁ : ℝ) * P.μ₃' * g (srvOverNext3 P Θ ν₀.1) +
  (inServiceSame4 P ν₀.1 : ℝ) * P.μ₄ * g (srvSameNext4 P Θ ν₀.1) +
  (queueCount1 P ν₀.1 : ℝ) * P.θ₁ * g (abNext1 ν₀.1) +
  (queueCount2 P ν₀.1 : ℝ) * P.θ₂ * g (abNext2 ν₀.1) +
  (queueCount3 P ν₀.1 : ℝ) * P.θ₃ * g (abNext3 ν₀.1) +
  (queueCount4 P ν₀.1 : ℝ) * P.θ₄ * g (abNext4 ν₀.1)
theorem fourLevelOccupationXiExtendOf_def (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : fourLevelOccupationXiExtendOf P Θ f s_lap ν₀ s =
      let g := extendFourLevel P Θ f
      (if ν₀ = s then 1 / s_lap else 0) +
      (if ν₀.1.totalCallers < P.ℓ then
        P.«λ₁» * g (arrNext1 P Θ ν₀.1) + P.«λ₂» * g (arrNext2 P Θ ν₀.1) +
        P.«λ₃» * g (arrNext3 P Θ ν₀.1) + P.«λ₄» * g (arrNext4 ν₀.1) else 0) +
      (inServiceSame1 P ν₀.1 : ℝ) * P.μ₁ * g (srvSameNext1 ν₀.1) +
      (ν₀.1.a₁ : ℝ) * P.μ₁' * g (srvOverNext1 P Θ ν₀.1) +
      (inServiceSame2 P ν₀.1 : ℝ) * P.μ₂ * g (srvSameNext2 P Θ ν₀.1) +
      (ν₀.1.b₁ : ℝ) * P.μ₂' * g (srvOverNext2 P Θ ν₀.1) +
      (inServiceSame3 P ν₀.1 : ℝ) * P.μ₃ * g (srvSameNext3 P Θ ν₀.1) +
      (ν₀.1.c₁ : ℝ) * P.μ₃' * g (srvOverNext3 P Θ ν₀.1) +
      (inServiceSame4 P ν₀.1 : ℝ) * P.μ₄ * g (srvSameNext4 P Θ ν₀.1) +
      (queueCount1 P ν₀.1 : ℝ) * P.θ₁ * g (abNext1 ν₀.1) +
      (queueCount2 P ν₀.1 : ℝ) * P.θ₂ * g (abNext2 ν₀.1) +
      (queueCount3 P ν₀.1 : ℝ) * P.θ₃ * g (abNext3 ν₀.1) +
      (queueCount4 P ν₀.1 : ℝ) * P.θ₄ * g (abNext4 ν₀.1) := by rfl
/-- Intrinsic numerator `ξ^s` of `fourLevelOccupationLaplace`. -/
noncomputable def fourLevelOccupationXi (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  fourLevelOccupationXiOf P Θ (fun ν' ↦ fourLevelOccupationLaplace P Θ s_lap ν' s) s_lap ν₀ s
theorem fourLevelOccupationXi_def (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationXi P Θ s_lap ν₀ s =
      fourLevelOccupationXiOf P Θ (fun ν' ↦ fourLevelOccupationLaplace P Θ s_lap ν' s)
        s_lap ν₀ s := by rfl
@[simp, grind =] theorem fourLevelOccupationXi_apply (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationXi P Θ s_lap ν₀ s =
      fourLevelOccupationXiOf P Θ (fun ν' ↦ fourLevelOccupationLaplace P Θ s_lap ν' s)
        s_lap ν₀ s := by rfl
/-- Zero-extended numerator `ξ^s` of `fourLevelOccupationLaplace` via `extendFourLevel`. -/
noncomputable def fourLevelOccupationXiExtend (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  fourLevelOccupationXiExtendOf P Θ (fun ν' ↦ fourLevelOccupationLaplace P Θ s_lap ν' s) s_lap ν₀ s
theorem fourLevelOccupationXiExtend_def (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationXiExtend P Θ s_lap ν₀ s =
      fourLevelOccupationXiExtendOf P Θ (fun ν' ↦ fourLevelOccupationLaplace P Θ s_lap ν' s)
        s_lap ν₀ s := by rfl
@[simp, grind =] theorem fourLevelOccupationXiExtend_apply (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : fourLevelOccupationXiExtend P Θ s_lap ν₀ s =
      fourLevelOccupationXiExtendOf P Θ (fun ν' ↦ fourLevelOccupationLaplace P Θ s_lap ν' s)
        s_lap ν₀ s := by rfl
/-- Identification of `fourLevelOccupationXiOf` with indicator plus off-diagonal generator sum. -/
theorem fourLevelOccupationXiOf_eq_ind_add_sum_erase (f : FourLevelSpace P Θ → ℝ) (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) : fourLevelOccupationXiOf P Θ f s_lap ν₀ s =
      (if ν₀ = s then 1 / s_lap else 0) +
        ∑ ν' ∈ Finset.univ.erase ν₀, fourLevelGenerator P Θ ν₀ ν' * f ν' := by
  rw [sum_erase_fourLevelGenerator_mul, fourLevelOccupationXiOf_def]; ring
/-- Zero-extended and intrinsic occupation-time numerator operators coincide identically. -/
theorem fourLevelOccupationXiExtendOf_eq_fourLevelOccupationXiOf (f : FourLevelSpace P Θ → ℝ)
    (s_lap : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationXiExtendOf P Θ f s_lap ν₀ s = fourLevelOccupationXiOf P Θ f s_lap ν₀ s := by
  rw [fourLevelOccupationXiOf_eq_ind_add_sum_erase, sum_erase_fourLevelGenerator_mul_extend,
    fourLevelOccupationXiExtendOf_def]; dsimp only; ring
/-- `fourLevelOccupationXiExtend` coincides with `fourLevelOccupationXi` at every state pair. -/
theorem fourLevelOccupationXiExtend_eq_fourLevelOccupationXi (s_lap : ℝ)
    (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationXiExtend P Θ s_lap ν₀ s = fourLevelOccupationXi P Θ s_lap ν₀ s := by
  rw [fourLevelOccupationXiExtend_def, fourLevelOccupationXi_def,
    fourLevelOccupationXiExtendOf_eq_fourLevelOccupationXiOf]
/-- **Rational unilateral Laplace transform identity** `ṽ = ξ^s / ψ^s` (intrinsic form). -/
theorem fourLevelOccupationLaplace_eq_xi_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationLaplace P Θ s_lap ν₀ s =
      fourLevelOccupationXi P Θ s_lap ν₀ s / fourLevelOccupationPsi P s_lap ν₀.1 := by
  have hdiv := occupationTimeLaplace_eq_div (isMarkovGenerator_fourLevelGenerator hP Θ) hs ν₀ s
  simp only [← fourLevelOccupationLaplace_def, departureRate_fourLevelGenerator] at hdiv
  rw [hdiv, fourLevelOccupationXi_def, fourLevelOccupationXiOf_eq_ind_add_sum_erase,
    fourLevelOccupationPsi_def]
/-- **Rational unilateral Laplace transform identity** `ṽ = ξ^s / ψ^s` (`extendFourLevel` form). -/
theorem fourLevelOccupationLaplace_eq_xiExtend_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (ν₀ s : FourLevelSpace P Θ) :
    fourLevelOccupationLaplace P Θ s_lap ν₀ s =
      fourLevelOccupationXiExtend P Θ s_lap ν₀ s / fourLevelOccupationPsi P s_lap ν₀.1 := by
  rw [fourLevelOccupationXiExtend_eq_fourLevelOccupationXi]
  exact fourLevelOccupationLaplace_eq_xi_div_psi hP Θ hs ν₀ s
/-- **Uniqueness of the four-level occupation-time Laplace equations** (intrinsic form). -/
theorem eq_fourLevelOccupationLaplace_of_eq_xi_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (s : FourLevelSpace P Θ) {f : FourLevelSpace P Θ → ℝ}
    (hf : ∀ ν₀, f ν₀ =
      fourLevelOccupationXiOf P Θ f s_lap ν₀ s / fourLevelOccupationPsi P s_lap ν₀.1) :
    ∀ ν₀, f ν₀ = fourLevelOccupationLaplace P Θ s_lap ν₀ s := by
  have hf' : ∀ ν₀, f ν₀ = ((if ν₀ = s then 1 / s_lap else 0) +
      ∑ ν' ∈ Finset.univ.erase ν₀, fourLevelGenerator P Θ ν₀ ν' * f ν') /
      (Matrix.departureRate (fourLevelGenerator P Θ) ν₀ + s_lap) := fun ν₀ ↦ by
    rw [departureRate_fourLevelGenerator, hf ν₀, fourLevelOccupationXiOf_eq_ind_add_sum_erase,
      fourLevelOccupationPsi_def]
  intro ν₀; rw [eq_occupationTimeLaplace_of_eq_div
    (isMarkovGenerator_fourLevelGenerator hP Θ) hs s hf' ν₀, fourLevelOccupationLaplace_def]
/-- **Uniqueness of the four-level occupation-time Laplace equations** (`extendFourLevel` form). -/
theorem eq_fourLevelOccupationLaplace_of_eq_xiExtend_div_psi {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s_lap : ℝ} (hs : 0 < s_lap)
    (s : FourLevelSpace P Θ) {f : FourLevelSpace P Θ → ℝ}
    (hf : ∀ ν₀, f ν₀ =
      fourLevelOccupationXiExtendOf P Θ f s_lap ν₀ s / fourLevelOccupationPsi P s_lap ν₀.1) :
    ∀ ν₀, f ν₀ = fourLevelOccupationLaplace P Θ s_lap ν₀ s :=
  eq_fourLevelOccupationLaplace_of_eq_xi_div_psi hP Θ hs s fun ν₀ ↦ by
    rw [← fourLevelOccupationXiExtendOf_eq_fourLevelOccupationXiOf, hf ν₀]
/-- Probability `r_{ν₀, s}(T) = fourLevelOccupationTime P Θ T ν₀ s / T` observed by a uniformly
arriving caller in `(0, T)`. -/
noncomputable def fourLevelArrivalDist (T : ℝ) (ν₀ s : FourLevelSpace P Θ) : ℝ :=
  arrivalStateDist (fourLevelGenerator P Θ) T ν₀ s
theorem fourLevelArrivalDist_def (T : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelArrivalDist P Θ T ν₀ s = arrivalStateDist (fourLevelGenerator P Θ) T ν₀ s := by rfl
/-- Quotient formula `fourLevelArrivalDist P Θ T ν₀ s = fourLevelOccupationTime P Θ T ν₀ s / T`. -/
theorem fourLevelArrivalDist_eq_div (T : ℝ) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelArrivalDist P Θ T ν₀ s = fourLevelOccupationTime P Θ T ν₀ s / T := by
  rw [fourLevelArrivalDist_def, arrivalStateDist_def, fourLevelOccupationTime_def]
/-- `fourLevelArrivalDist` vanishes at `T = 0`. -/
@[simp, grind =] theorem fourLevelArrivalDist_zero (ν₀ s : FourLevelSpace P Θ) :
    fourLevelArrivalDist P Θ 0 ν₀ s = 0 := by rw [fourLevelArrivalDist_def, arrivalStateDist_zero]
/-- Nonnegativity of `fourLevelArrivalDist` for `HasNonnegFourLevelParams P` and `0 < T`. -/
theorem fourLevelArrivalDist_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ s : FourLevelSpace P Θ) :
    0 ≤ fourLevelArrivalDist P Θ T ν₀ s := by
  rw [fourLevelArrivalDist_def]
  exact arrivalStateDist_nonneg (isMarkovGenerator_fourLevelGenerator hP Θ) hT ν₀ s
/-- Upper bound `fourLevelArrivalDist P Θ T ν₀ s ≤ 1` for `0 < T`. -/
theorem fourLevelArrivalDist_le_one {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ s : FourLevelSpace P Θ) :
    fourLevelArrivalDist P Θ T ν₀ s ≤ 1 := by
  rw [fourLevelArrivalDist_def]
  exact arrivalStateDist_le_one (isMarkovGenerator_fourLevelGenerator hP Θ) hT ν₀ s
/-- The uniform-arrival state probabilities sum to `1` over `FourLevelSpace P Θ` for `0 < T`. -/
theorem sum_fourLevelArrivalDist_eq_one {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    ∑ s : FourLevelSpace P Θ, fourLevelArrivalDist P Θ T ν₀ s = 1 := by
  simp_rw [fourLevelArrivalDist_def]
  exact sum_arrivalStateDist_eq_one (isMarkovGenerator_fourLevelGenerator hP Θ) hT ν₀
/-- Open-interval uniform-arrival integral representation of `fourLevelArrivalDist` over `(0, T)`.
-/
theorem fourLevelArrivalDist_eq_uniform_integral {T : ℝ} (hT : 0 < T)
    (ν₀ s : FourLevelSpace P Θ) : fourLevelArrivalDist P Θ T ν₀ s =
      T⁻¹ * ∫ u in Ioo 0 T, NormedSpace.exp (u • fourLevelGenerator P Θ) ν₀ s := by
  rw [fourLevelArrivalDist_def, arrivalStateDist_eq_setIntegral_Ioo _ hT]
/-- Probability mass function `PMF (FourLevelSpace P Θ)` observed by a uniform arrival in `(0, T)`.
-/
noncomputable def fourLevelArrivalPMF {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    PMF (FourLevelSpace P Θ) :=
  arrivalStatePMF (isMarkovGenerator_fourLevelGenerator hP Θ) hT ν₀
theorem fourLevelArrivalPMF_def {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    fourLevelArrivalPMF hP Θ hT ν₀ =
      arrivalStatePMF (isMarkovGenerator_fourLevelGenerator hP Θ) hT ν₀ := by rfl
@[simp, grind =] theorem fourLevelArrivalPMF_apply {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ s : FourLevelSpace P Θ) :
    fourLevelArrivalPMF hP Θ hT ν₀ s = ENNReal.ofReal (fourLevelArrivalDist P Θ T ν₀ s) := by
  rw [fourLevelArrivalPMF_def, arrivalStatePMF_apply, fourLevelArrivalDist_def]
/-- Probability that total queued callers across all four levels observed by a uniform arrival in
`(0, T)` strictly exceed `q`. -/
noncomputable def queueExceedanceProb (q : ℕ) (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ with
    q < queueCount1 P s.1 + queueCount2 P s.1 + queueCount3 P s.1 + queueCount4 P s.1,
    fourLevelArrivalDist P Θ T ν₀ s
theorem queueExceedanceProb_def (q : ℕ) (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    queueExceedanceProb P Θ q T ν₀ =
      ∑ s : FourLevelSpace P Θ with
        q < queueCount1 P s.1 + queueCount2 P s.1 + queueCount3 P s.1 + queueCount4 P s.1,
        fourLevelArrivalDist P Θ T ν₀ s := by rfl
/-- At `T = 0`, `queueExceedanceProb` vanishes. -/
@[simp, grind =] theorem queueExceedanceProb_zero (q : ℕ) (ν₀ : FourLevelSpace P Θ) :
    queueExceedanceProb P Θ q 0 ν₀ = 0 := by simp [queueExceedanceProb_def]
/-- Nonnegativity `0 ≤ queueExceedanceProb P Θ q T ν₀` for `0 < T`. -/
theorem queueExceedanceProb_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (q : ℕ) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    0 ≤ queueExceedanceProb P Θ q T ν₀ := by
  rw [queueExceedanceProb_def]
  exact Finset.sum_nonneg fun s _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s
/-- Upper bound `queueExceedanceProb P Θ q T ν₀ ≤ 1` for `0 < T`. -/
theorem queueExceedanceProb_le_one {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (q : ℕ) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    queueExceedanceProb P Θ q T ν₀ ≤ 1 := by
  rw [queueExceedanceProb_def]
  exact (Finset.sum_le_univ_sum_of_nonneg fun s ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s).trans
    (sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀).le
/-- Combined probability bounds `0 ≤ queueExceedanceProb P Θ q T ν₀ ≤ 1` for `0 < T`. -/
theorem queueExceedanceProb_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (q : ℕ) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    0 ≤ queueExceedanceProb P Θ q T ν₀ ∧ queueExceedanceProb P Θ q T ν₀ ≤ 1 :=
  ⟨queueExceedanceProb_nonneg hP Θ q hT ν₀, queueExceedanceProb_le_one hP Θ q hT ν₀⟩
/-- Antitonicity of `q ↦ queueExceedanceProb P Θ q T ν₀` in the queue threshold `q` for `0 < T`. -/
theorem antitone_queueExceedanceProb {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    Antitone (fun q ↦ queueExceedanceProb P Θ q T ν₀) := by
  intro q₁ q₂ hq; simp only [queueExceedanceProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun s _ _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s
  intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
/-- Because total callers never exceed `P.ℓ`, `queueExceedanceProb` vanishes when `P.ℓ ≤ q`. -/
theorem queueExceedanceProb_eq_zero_of_le {q : ℕ} (hq : P.ℓ ≤ q) (T : ℝ)
    (ν₀ : FourLevelSpace P Θ) : queueExceedanceProb P Θ q T ν₀ = 0 := by
  rw [queueExceedanceProb_def]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hmem := s.2; rw [memFourLevelSpace_iff, FourLevelState.totalCallers_apply] at hmem
  simp only [queueCount1_apply, queueCount2_apply, queueCount3_apply, queueCount4_apply] at hs
  omega
end OccupationAndArrival

end Papers.arxiv_2403_16399
