module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_09250.MarkovCore
public import Papers.arxiv_2408_09250.Preliminaries
public import Papers.arxiv_2408_09250.IndirectParkingTransitions

/-!
# Parking Orbit Stationary Distributions (`arxiv-2408.09250`, Section 4.2)

This module formalizes the remainder of Section 4.2 of Seungyeop Han, Takumi Noro, and Koki Ho,
*Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain*
(`arXiv:2408.09250v1`, `AAStemplatev2_0_6.tex`, lines 512–572)
under standard Lean axioms:

1. **Waiting-period distribution $\pi^{\mathrm{wp}_p}$ and duration $T^{\mathrm{wp}_p}$
   (lines 512–532)**: segment vectors `parkingWaitSeg1`, `parkingWaitSeg2`, `parkingWaitSeg3`,
   and `parkingWaitSeg4`, unnormalized sum `parkingWaitUnnorm`, entrywise nonnegativity, exact
   closed-form duration `parkingWaitDuration_eq`, positivity `parkingWaitDuration_pos`,
   normalized distribution `parkingPiWP`, and parameter `ContinuousOn`.
2. **Non-reordering period $\pi^{\mathrm{np}_p}$ and duration $T^{\mathrm{np}_p}$
   (lines 534–561)**: residual cycle duration `parkingCycleRemTime` ($\bar{T}_l$), arrival-slot
   probability `parkingCycleArrivalProb` ($\bar{\rho}_l$), normalization
   `sum_parkingCycleArrivalProb_eq_one`, unnormalized vector `parkingNonReorderUnnorm`, strict
   positivity `parkingNonReorderDuration_pos`, normalized distribution `parkingPiNP`, and
   parameter `ContinuousOn`.
3. **Combined parking stationary distribution $\pi^{\mathrm{ir}_p}$ and cycle period
   $T_{\mathrm{cycle}}^{\mathrm{ir}_p}$ (lines 563–571)**: `parkingPiIR`,
   `parkingCycleDuration`, `isProbDist_parkingPiIR`, `mem_standardSimplex_parkingPiIR`,
   `parkingCycleDuration_pos`, and `continuousOn_parkingPiIR`.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 4.2
  (lines 512–572): waiting-period segments $\pi^{\mathrm{wp}_p, 1..4}$, $T^{\mathrm{wp}_p}$,
  and $\pi^{\mathrm{wp}_p}$ (lines 512–532); non-reordering period $\pi^{\mathrm{np}_p}$,
  $T^{\mathrm{np}_p}$, $\bar{T}_l$, and $\bar{\rho}_l$ (`\label{eq:indirect_pi_np_park}`,
  lines 534–561); combined parking distribution $\pi^{\mathrm{ir}_p}$ and cycle period
  $T_{\mathrm{cycle}}^{\mathrm{ir}_p}$ (`\label{eq:indirect_park_sol}`, lines 563–571).

-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2408_09250

/-! ### 1. Waiting-period distribution $\pi^{\mathrm{wp}_p}$ and duration $T^{\mathrm{wp}_p}$ -/

section IndirectParkingWait

/-- First waiting-period segment $\pi^{\mathrm{wp}_p, 1} =
k_p \bigl(\sum_{j=0}^{m_p - 1} P_{f_p}^j\bigr) \pi^{r_p}$ over the first $m_p$ parking cycles. -/
noncomputable def parkingWaitSeg1 (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (T_LV T_park : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  (k_p : ℝ) •
    ((∑ j ∈ Finset.range (parkingQuot T_LV T_park),
        parkingFailureMatrix (q_p + r_p) η ^ j) *ᵥ pi_r)

/-- Definitional formula for `parkingWaitSeg1`. -/
theorem parkingWaitSeg1_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (T_LV T_park : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r =
      (k_p : ℝ) •
        ((∑ j ∈ Finset.range (parkingQuot T_LV T_park),
            parkingFailureMatrix (q_p + r_p) η ^ j) *ᵥ pi_r) := rfl

/-- Coordinate evaluation formula for `parkingWaitSeg1`. -/
@[simp, grind =]
theorem parkingWaitSeg1_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (T_LV T_park : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r i =
      (k_p : ℝ) *
        ((∑ j ∈ Finset.range (parkingQuot T_LV T_park),
            parkingFailureMatrix (q_p + r_p) η ^ j) *ᵥ pi_r) i := rfl

/-- Second waiting-period segment
$\pi^{\mathrm{wp}_p, 2} = \frac{T_{lp}}{T_{\mathrm{mc}}} P_{f_p}^{m_p} \pi^{r_p}$. -/
noncomputable def parkingWaitSeg2 (q_p r_p : ℕ) (η : ℕ → ℝ) (T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  (parkingLeftTime T_LV T_park / T_mc) •
    ((parkingFailureMatrix (q_p + r_p) η ^ parkingQuot T_LV T_park) *ᵥ pi_r)

/-- Definitional formula for `parkingWaitSeg2`. -/
theorem parkingWaitSeg2_def (q_p r_p : ℕ) (η : ℕ → ℝ) (T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r =
      (parkingLeftTime T_LV T_park / T_mc) •
        ((parkingFailureMatrix (q_p + r_p) η ^ parkingQuot T_LV T_park) *ᵥ pi_r) := rfl

/-- Coordinate evaluation formula for `parkingWaitSeg2`. -/
@[simp, grind =]
theorem parkingWaitSeg2_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r i =
      (parkingLeftTime T_LV T_park / T_mc) *
        ((parkingFailureMatrix (q_p + r_p) η ^ parkingQuot T_LV T_park) *ᵥ pi_r) i := rfl

/-- Third waiting-period segment
$\pi^{\mathrm{wp}_p, 3} = \frac{e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}
(e^{-\mu_{\mathrm{LV}} T_{rp}} - 1)}{e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} - 1}
P_{f_p}^{m_p} \pi^{r_p}$. -/
noncomputable def parkingWaitSeg3 (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  ((Real.exp (-(mu_LV * T_mc)) * (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1)) /
      (Real.exp (-(mu_LV * T_mc)) - 1)) •
    ((parkingFailureMatrix (q_p + r_p) η ^ parkingQuot T_LV T_park) *ᵥ pi_r)

/-- Definitional formula for `parkingWaitSeg3`. -/
theorem parkingWaitSeg3_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r =
      ((Real.exp (-(mu_LV * T_mc)) * (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1)) /
          (Real.exp (-(mu_LV * T_mc)) - 1)) •
        ((parkingFailureMatrix (q_p + r_p) η ^ parkingQuot T_LV T_park) *ᵥ pi_r) := rfl

/-- Coordinate evaluation formula for `parkingWaitSeg3`. -/
@[simp, grind =]
theorem parkingWaitSeg3_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r i =
      ((Real.exp (-(mu_LV * T_mc)) * (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1)) /
          (Real.exp (-(mu_LV * T_mc)) - 1)) *
        ((parkingFailureMatrix (q_p + r_p) η ^ parkingQuot T_LV T_park) *ᵥ pi_r) i := rfl

/-- Fourth waiting-period segment
$\pi^{\mathrm{wp}_p, 4} = \frac{e^{-\mu_{\mathrm{LV}} (T_{rp} + T_{\mathrm{mc}})}
(e^{-\mu_{\mathrm{LV}} T_{\mathrm{park}}} - 1)}{e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} - 1}
P_{f_p}^{m_p + 1} (I - e^{-\mu_{\mathrm{LV}} T_{\mathrm{park}}} P_{f_p})^{-1} \pi^{r_p}$. -/
noncomputable def parkingWaitSeg4 (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  ((Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) *
        (Real.exp (-(mu_LV * T_park)) - 1)) /
      (Real.exp (-(mu_LV * T_mc)) - 1)) •
    ((parkingFailureMatrix (q_p + r_p) η ^ (parkingQuot T_LV T_park + 1) *
        (1 - Real.exp (-(mu_LV * T_park)) • parkingFailureMatrix (q_p + r_p) η)⁻¹) *ᵥ
      pi_r)

/-- Definitional formula for `parkingWaitSeg4`. -/
theorem parkingWaitSeg4_def (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r =
      ((Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) *
            (Real.exp (-(mu_LV * T_park)) - 1)) /
          (Real.exp (-(mu_LV * T_mc)) - 1)) •
        ((parkingFailureMatrix (q_p + r_p) η ^ (parkingQuot T_LV T_park + 1) *
            (1 - Real.exp (-(mu_LV * T_park)) • parkingFailureMatrix (q_p + r_p) η)⁻¹) *ᵥ
          pi_r) := rfl

/-- Coordinate evaluation formula for `parkingWaitSeg4`. -/
@[simp, grind =]
theorem parkingWaitSeg4_apply (q_p r_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r i =
      ((Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) *
            (Real.exp (-(mu_LV * T_park)) - 1)) /
          (Real.exp (-(mu_LV * T_mc)) - 1)) *
        ((parkingFailureMatrix (q_p + r_p) η ^ (parkingQuot T_LV T_park + 1) *
            (1 - Real.exp (-(mu_LV * T_park)) • parkingFailureMatrix (q_p + r_p) η)⁻¹) *ᵥ
          pi_r) i := rfl

/-- Unnormalized waiting-period vector $\sum_{k=1}^4 \pi^{\mathrm{wp}_p, k}$. -/
noncomputable def parkingWaitUnnorm (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r +
    parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r +
    parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r +
    parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r

/-- Definitional formula for `parkingWaitUnnorm`. -/
theorem parkingWaitUnnorm_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r =
      parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r +
        parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r +
        parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r +
        parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r := rfl

/-- Coordinate evaluation formula for `parkingWaitUnnorm`. -/
@[simp, grind =]
theorem parkingWaitUnnorm_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i =
      parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r i +
        parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r i +
        parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r i +
        parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r i := rfl

/-- Expected waiting-period duration $T^{\mathrm{wp}_p} =
\sum_i \mathrm{parkingWaitUnnorm}\dots i$ in units of $T_{\mathrm{mc}}$. -/
noncomputable def parkingWaitDuration (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : ℝ :=
  ∑ i : Fin (q_p + r_p + 1), parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i

/-- Definitional formula for `parkingWaitDuration`. -/
theorem parkingWaitDuration_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r =
      ∑ i : Fin (q_p + r_p + 1),
        parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i := rfl

/-- Evaluation formula for `parkingWaitDuration`. -/
theorem parkingWaitDuration_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r =
      ∑ i : Fin (q_p + r_p + 1),
        parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i := rfl

/-- Stationary state distribution $\pi^{\mathrm{wp}_p}$ during the parking reorder waiting
period. -/
noncomputable def parkingPiWP (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) : Fin (q_p + r_p + 1) → ℝ :=
  (parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r)⁻¹ •
    parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r

/-- Definitional formula for `parkingPiWP`. -/
theorem parkingPiWP_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) :
    parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r =
      (parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r)⁻¹ •
        parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r := rfl

/-- Coordinate evaluation formula for `parkingPiWP`. -/
theorem parkingPiWP_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (pi_r : Fin (q_p + r_p + 1) → ℝ) (i : Fin (q_p + r_p + 1)) :
    parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i =
      (parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r)⁻¹ *
        parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i := rfl

/-- Entrywise nonnegativity of `parkingWaitSeg1`. -/
theorem parkingWaitSeg1_nonneg (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (T_LV T_park : ℝ)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i) (i : Fin (q_p + r_p + 1)) :
    0 ≤ parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r i := by
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  rw [parkingWaitSeg1_apply, Matrix.sum_mulVec, Finset.sum_apply]
  refine mul_nonneg (Nat.cast_nonneg k_p) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact Matrix.nonneg_mulVec_of_mem_colStochastic (pow_mem hP j) hpi i

/-- Entrywise nonnegativity of `parkingWaitSeg2`. -/
theorem parkingWaitSeg2_nonneg (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {T_LV T_park T_mc : ℝ}
    (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i) (i : Fin (q_p + r_p + 1)) :
    0 ≤ parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r i := by
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  rw [parkingWaitSeg2_apply]
  exact mul_nonneg (div_nonneg (parkingLeftTime_nonneg hT_LV hT_park) hT_mc.le)
    (Matrix.nonneg_mulVec_of_mem_colStochastic (pow_mem hP _) hpi i)

/-- Entrywise nonnegativity of `parkingWaitSeg3`. -/
theorem parkingWaitSeg3_nonneg (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV T_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i) (i : Fin (q_p + r_p + 1)) :
    0 ≤ parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r i := by
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  have hmc_lt : Real.exp (-(mu_LV * T_mc)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc))
  have hrp_lt : Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu (parkingRightTime_pos hT_park)))
  have hnum : Real.exp (-(mu_LV * T_mc)) *
      (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hrp_lt.le)
  have hden : Real.exp (-(mu_LV * T_mc)) - 1 < 0 := sub_neg.mpr hmc_lt
  rw [parkingWaitSeg3_apply]
  exact mul_nonneg (div_nonneg_of_nonpos hnum hden.le)
    (Matrix.nonneg_mulVec_of_mem_colStochastic (pow_mem hP _) hpi i)

/-- Entrywise nonnegativity of `parkingWaitSeg4`. -/
theorem parkingWaitSeg4_nonneg (q_p r_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV T_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i) (i : Fin (q_p + r_p + 1)) :
    0 ≤ parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r i := by
  let c : ℝ := Real.exp (-(mu_LV * T_park))
  let P := parkingFailureMatrix (q_p + r_p) η
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_park))
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  have hmc_lt : Real.exp (-(mu_LV * T_mc)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc))
  have hnum : Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) *
      (Real.exp (-(mu_LV * T_park)) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hc1.le)
  have hden : Real.exp (-(mu_LV * T_mc)) - 1 < 0 := sub_neg.mpr hmc_lt
  rw [parkingWaitSeg4_apply, ← Matrix.mulVec_mulVec]
  refine mul_nonneg (div_nonneg_of_nonpos hnum hden.le) ?_
  refine Matrix.nonneg_mulVec_of_mem_colStochastic (pow_mem hP _) (fun j ↦ ?_) i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun m _ ↦
    mul_nonneg (inv_one_sub_smul_nonneg_of_colStochastic hP hc0 hc1 j m) (hpi m)

/-- Entrywise nonnegativity of `parkingWaitUnnorm`. -/
theorem parkingWaitUnnorm_nonneg (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV T_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ∀ i, 0 ≤ pi_r i) (i : Fin (q_p + r_p + 1)) :
    0 ≤ parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r i := by
  rw [parkingWaitUnnorm_apply]
  exact add_nonneg
    (add_nonneg
      (add_nonneg (parkingWaitSeg1_nonneg q_p r_p k_p hη hsum T_LV T_park hpi i)
        (parkingWaitSeg2_nonneg q_p r_p hη hsum hT_LV hT_park hT_mc hpi i))
      (parkingWaitSeg3_nonneg q_p r_p hη hsum hmu hT_park hT_mc hpi i))
    (parkingWaitSeg4_nonneg q_p r_p hη hsum hmu hT_park hT_mc hpi i)

/-- Exact closed form
$T^{\mathrm{wp}_p} = k_p m_p + \frac{T_{lp}}{T_{\mathrm{mc}}} +
\frac{e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}}{1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}}$
for any probability distribution `pi_r` whenever `0 < mu_LV` and `0 < T_park`. -/
theorem parkingWaitDuration_eq (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV T_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ProbabilityTheory.IsProbDist pi_r) :
    parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r =
      (k_p : ℝ) * (parkingQuot T_LV T_park : ℝ) + parkingLeftTime T_LV T_park / T_mc +
        Real.exp (-(mu_LV * T_mc)) / (1 - Real.exp (-(mu_LV * T_mc))) := by
  let c : ℝ := Real.exp (-(mu_LV * T_park))
  let P := parkingFailureMatrix (q_p + r_p) η
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_park))
  have hP := parkingFailureMatrix_mem_colStochastic (q_p + r_p) hη hsum
  have hsum_pow : ∀ k : ℕ, ∑ i : Fin (q_p + r_p + 1), (P ^ k *ᵥ pi_r) i = 1 := fun k ↦
    (Matrix.sum_mulVec_of_mem_colStochastic (pow_mem hP k)).trans hpi.sum_eq_one
  have hs1 : ∑ i : Fin (q_p + r_p + 1),
      parkingWaitSeg1 q_p r_p k_p η T_LV T_park pi_r i =
      (k_p : ℝ) * (parkingQuot T_LV T_park : ℝ) := by
    simp_rw [parkingWaitSeg1_apply, ← Finset.mul_sum, Matrix.sum_mulVec, Finset.sum_apply]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ hsum_pow j, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have hs2 : ∑ i : Fin (q_p + r_p + 1),
      parkingWaitSeg2 q_p r_p η T_LV T_park T_mc pi_r i =
      parkingLeftTime T_LV T_park / T_mc := by
    simp_rw [parkingWaitSeg2_apply, ← Finset.mul_sum]
    rw [hsum_pow, mul_one]
  have hs3 : ∑ i : Fin (q_p + r_p + 1),
      parkingWaitSeg3 q_p r_p η mu_LV T_LV T_park T_mc pi_r i =
      (Real.exp (-(mu_LV * T_mc)) * (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1)) /
        (Real.exp (-(mu_LV * T_mc)) - 1) := by
    simp_rw [parkingWaitSeg3_apply, ← Finset.mul_sum]
    rw [hsum_pow, mul_one]
  have hs4 : ∑ i : Fin (q_p + r_p + 1),
      parkingWaitSeg4 q_p r_p η mu_LV T_LV T_park T_mc pi_r i =
      ((Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) * (c - 1)) /
        (Real.exp (-(mu_LV * T_mc)) - 1)) * (1 - c)⁻¹ := by
    simp_rw [parkingWaitSeg4_apply, ← Finset.mul_sum, ← Matrix.mulVec_mulVec]
    rw [Matrix.sum_mulVec_of_mem_colStochastic (pow_mem hP _),
      sum_inv_one_sub_smul_mulVec hP hc0 hc1 pi_r, hpi.sum_eq_one, mul_one]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
  have hexp_split : Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) =
      Real.exp (-(mu_LV * T_mc)) * Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hseg4_simp :
      ((Real.exp (-(mu_LV * (parkingRightTime T_LV T_park + T_mc))) * (c - 1)) /
          (Real.exp (-(mu_LV * T_mc)) - 1)) * (1 - c)⁻¹ =
        (-(Real.exp (-(mu_LV * T_mc)) * Real.exp (-(mu_LV * parkingRightTime T_LV T_park)))) /
          (Real.exp (-(mu_LV * T_mc)) - 1) := by
    rw [hexp_split, show c - 1 = -(1 - c) by ring]
    field_simp [h1c]
  have hseg34 :
      (Real.exp (-(mu_LV * T_mc)) * (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1)) /
          (Real.exp (-(mu_LV * T_mc)) - 1) +
        (-(Real.exp (-(mu_LV * T_mc)) * Real.exp (-(mu_LV * parkingRightTime T_LV T_park)))) /
          (Real.exp (-(mu_LV * T_mc)) - 1) =
        Real.exp (-(mu_LV * T_mc)) / (1 - Real.exp (-(mu_LV * T_mc))) := by
    rw [← add_div,
      show Real.exp (-(mu_LV * T_mc)) * (Real.exp (-(mu_LV * parkingRightTime T_LV T_park)) - 1) +
        -(Real.exp (-(mu_LV * T_mc)) * Real.exp (-(mu_LV * parkingRightTime T_LV T_park))) =
        -Real.exp (-(mu_LV * T_mc)) by ring,
      show Real.exp (-(mu_LV * T_mc)) - 1 = -(1 - Real.exp (-(mu_LV * T_mc))) by ring,
      neg_div_neg_eq]
  rw [parkingWaitDuration_def]
  simp_rw [parkingWaitUnnorm_apply, Finset.sum_add_distrib]
  rw [hs1, hs2, hs3, hs4, hseg4_simp, add_assoc, hseg34]

/-- Strict positivity $T^{\mathrm{wp}_p} > 0$ for any probability distribution `pi_r`. -/
theorem parkingWaitDuration_pos (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV T_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ProbabilityTheory.IsProbDist pi_r) :
    0 < parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r := by
  rw [parkingWaitDuration_eq q_p r_p k_p hη hsum hmu hT_park hpi]
  have h1 : 0 ≤ (k_p : ℝ) * (parkingQuot T_LV T_park : ℝ) := by positivity
  have h2 : 0 ≤ parkingLeftTime T_LV T_park / T_mc :=
    div_nonneg (parkingLeftTime_nonneg hT_LV hT_park) hT_mc.le
  have h1mc : 0 < 1 - Real.exp (-(mu_LV * T_mc)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc)))
  have h3 : 0 < Real.exp (-(mu_LV * T_mc)) / (1 - Real.exp (-(mu_LV * T_mc))) :=
    div_pos (Real.exp_pos _) h1mc
  linarith

/-- `parkingPiWP` is a probability distribution whenever `IsProbDist pi_r`, `0 < mu_LV`,
`0 ≤ T_LV`, `0 < T_park`, and `0 < T_mc`. -/
theorem isProbDist_parkingPiWP (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) {mu_LV T_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    {pi_r : Fin (q_p + r_p + 1) → ℝ} (hpi : ProbabilityTheory.IsProbDist pi_r) :
    ProbabilityTheory.IsProbDist
      (parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r) := by
  have hpos := parkingWaitDuration_pos q_p r_p k_p hη hsum hmu hT_LV hT_park hT_mc hpi
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [parkingPiWP_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (parkingWaitUnnorm_nonneg q_p r_p k_p hη hsum hmu hT_LV hT_park hT_mc hpi.nonneg i)
  · simp_rw [parkingPiWP_apply, ← Finset.mul_sum, ← parkingWaitDuration_def]
    exact inv_mul_cancel₀ hpos.ne'

private lemma continuousOn_matrix_mulVec_apply {E : Type*} [TopologicalSpace E] {N : ℕ}
    {s : Set E} {M : E → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {v : E → Fin (N + 1) → ℝ} (hM : ContinuousOn M s) (hv : ContinuousOn v s)
    (i : Fin (N + 1)) :
    ContinuousOn (fun x ↦ (M x *ᵥ v x) i) s := by
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_multiset_sum _ fun j _ ↦ ?_
  exact ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)).mul
    ((continuous_apply j).comp_continuousOn hv)

/-- Continuity of `x ↦ parkingWaitUnnorm ... (η x) ... (pi_r x)` on `s`. -/
theorem continuousOn_parkingWaitUnnorm {E : Type*} [TopologicalSpace E] (q_p r_p k_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    {pi_r : E → Fin (q_p + r_p + 1) → ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hpi_cont : ContinuousOn pi_r s)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    ContinuousOn
      (fun x ↦ parkingWaitUnnorm q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (pi_r x)) s := by
  let c : ℝ := Real.exp (-(mu_LV * T_park))
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_park))
  have hP : ContinuousOn (fun x ↦ parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_parkingFailureMatrix (q_p + r_p) hη_cont
  have hB : ContinuousOn (fun x ↦ 1 - c • parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_const.sub (hP.const_smul c)
  have hinv : ContinuousOn (fun x ↦ (1 - c • parkingFailureMatrix (q_p + r_p) (η x))⁻¹) s :=
    continuousOn_matrix_inv hB fun x hx ↦ isUnit_one_sub_smul_of_colStochastic
      (parkingFailureMatrix_mem_colStochastic (q_p + r_p) (hη_nonneg x hx) (hη_sum x hx)) hc0 hc1
  have hsumP : ContinuousOn
      (fun x ↦ ∑ j ∈ Finset.range (parkingQuot T_LV T_park),
        parkingFailureMatrix (q_p + r_p) (η x) ^ j) s :=
    continuousOn_multiset_sum _ fun j _ ↦ hP.pow j
  have hPm : ContinuousOn
      (fun x ↦ parkingFailureMatrix (q_p + r_p) (η x) ^ parkingQuot T_LV T_park) s :=
    hP.pow _
  have hM4 : ContinuousOn
      (fun x ↦ parkingFailureMatrix (q_p + r_p) (η x) ^ (parkingQuot T_LV T_park + 1) *
        (1 - c • parkingFailureMatrix (q_p + r_p) (η x))⁻¹) s :=
    (hP.pow _).mul hinv
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [parkingWaitUnnorm_apply, parkingWaitSeg1_apply, parkingWaitSeg2_apply,
    parkingWaitSeg3_apply, parkingWaitSeg4_apply]
  exact ((((continuousOn_matrix_mulVec_apply hsumP hpi_cont i).const_mul _).add
    ((continuousOn_matrix_mulVec_apply hPm hpi_cont i).const_mul _)).add
    ((continuousOn_matrix_mulVec_apply hPm hpi_cont i).const_mul _)).add
    ((continuousOn_matrix_mulVec_apply hM4 hpi_cont i).const_mul _)

/-- Continuity of `x ↦ parkingWaitDuration ... (η x) ... (pi_r x)` on `s`. -/
theorem continuousOn_parkingWaitDuration {E : Type*} [TopologicalSpace E] (q_p r_p k_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    {pi_r : E → Fin (q_p + r_p + 1) → ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hpi_cont : ContinuousOn pi_r s)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    ContinuousOn
      (fun x ↦ parkingWaitDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (pi_r x)) s := by
  have hU := continuousOn_parkingWaitUnnorm q_p r_p k_p (T_LV := T_LV) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hpi_cont hmu hT_park
  refine continuousOn_multiset_sum (Finset.univ : Finset (Fin (q_p + r_p + 1))).val fun i _ ↦ ?_
  exact (continuous_apply i).comp_continuousOn hU

/-- Continuity of `x ↦ parkingPiWP ... (η x) ... (pi_r x)` on `s`. -/
theorem continuousOn_parkingPiWP {E : Type*} [TopologicalSpace E] (q_p r_p k_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    {pi_r : E → Fin (q_p + r_p + 1) → ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hpi_cont : ContinuousOn pi_r s)
    (hpi_prob : ∀ x ∈ s, ProbabilityTheory.IsProbDist (pi_r x))
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc) :
    ContinuousOn
      (fun x ↦ parkingPiWP q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (pi_r x)) s := by
  have hU := continuousOn_parkingWaitUnnorm q_p r_p k_p (T_LV := T_LV) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hpi_cont hmu hT_park
  have hD := continuousOn_parkingWaitDuration q_p r_p k_p (T_LV := T_LV) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hpi_cont hmu hT_park
  refine (hD.inv₀ fun x hx ↦ ?_).smul hU
  exact (parkingWaitDuration_pos q_p r_p k_p (hη_nonneg x hx) (hη_sum x hx)
    hmu hT_LV hT_park hT_mc (hpi_prob x hx)).ne'

end IndirectParkingWait

/-! ### 2. Non-reordering period $\pi^{\mathrm{np}_p}$ and duration $T^{\mathrm{np}_p}$ -/

section IndirectParkingNonReorder

/-- Residual cycle time $\bar{T}_l$ after replenishment arrival at slot `l`. -/
noncomputable def parkingCycleRemTime (T_LV T_park T_mc : ℝ) (l : ℕ) : ℝ :=
  if 0 ≤ parkingRightTime T_LV T_park - (l : ℝ) * T_mc then
    parkingRightTime T_LV T_park - (l : ℝ) * T_mc
  else
    T_park + parkingRightTime T_LV T_park - (l : ℝ) * T_mc

/-- Definitional formula for `parkingCycleRemTime`. -/
theorem parkingCycleRemTime_def :
    parkingCycleRemTime = fun (T_LV T_park T_mc : ℝ) (l : ℕ) ↦
      if 0 ≤ parkingRightTime T_LV T_park - (l : ℝ) * T_mc then
        parkingRightTime T_LV T_park - (l : ℝ) * T_mc
      else
        T_park + parkingRightTime T_LV T_park - (l : ℝ) * T_mc := rfl

/-- Evaluation formula for `parkingCycleRemTime`. -/
@[simp, grind =]
theorem parkingCycleRemTime_apply (T_LV T_park T_mc : ℝ) (l : ℕ) :
    parkingCycleRemTime T_LV T_park T_mc l =
      if 0 ≤ parkingRightTime T_LV T_park - (l : ℝ) * T_mc then
        parkingRightTime T_LV T_park - (l : ℝ) * T_mc
      else
        T_park + parkingRightTime T_LV T_park - (l : ℝ) * T_mc := rfl

/-- Conditional arrival-slot probability
$\bar{\rho}_l = \frac{1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}}{1 -
e^{-\mu_{\mathrm{LV}} T_{\mathrm{park}}}} e^{-l \mu_{\mathrm{LV}} T_{\mathrm{mc}}}$. -/
noncomputable def parkingCycleArrivalProb (mu_LV T_park T_mc : ℝ) (l : ℕ) : ℝ :=
  ((1 - Real.exp (-(mu_LV * T_mc))) / (1 - Real.exp (-(mu_LV * T_park)))) *
    Real.exp (-((l : ℝ) * mu_LV * T_mc))

/-- Definitional formula for `parkingCycleArrivalProb`. -/
theorem parkingCycleArrivalProb_def :
    parkingCycleArrivalProb = fun (mu_LV T_park T_mc : ℝ) (l : ℕ) ↦
      ((1 - Real.exp (-(mu_LV * T_mc))) / (1 - Real.exp (-(mu_LV * T_park)))) *
        Real.exp (-((l : ℝ) * mu_LV * T_mc)) := rfl

/-- Evaluation formula for `parkingCycleArrivalProb`. -/
@[simp, grind =]
theorem parkingCycleArrivalProb_apply (mu_LV T_park T_mc : ℝ) (l : ℕ) :
    parkingCycleArrivalProb mu_LV T_park T_mc l =
      ((1 - Real.exp (-(mu_LV * T_mc))) / (1 - Real.exp (-(mu_LV * T_park)))) *
        Real.exp (-((l : ℝ) * mu_LV * T_mc)) := rfl

/-- Nonnegativity of `parkingCycleRemTime T_LV T_park T_mc l` for `l < k_p` when `0 < T_park`,
`0 < T_mc`, and `T_park = (k_p : ℝ) * T_mc`. -/
theorem parkingCycleRemTime_nonneg {k_p l : ℕ} (hl : l < k_p) {T_LV T_park T_mc : ℝ}
    (hT_park : 0 < T_park) (hT_mc : 0 < T_mc) (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    0 ≤ parkingCycleRemTime T_LV T_park T_mc l := by
  rw [parkingCycleRemTime_apply]
  split_ifs with h
  · exact h
  · have hl_lt : (l : ℝ) * T_mc < T_park := by
      rw [hT_rel]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) hT_mc
    linarith [parkingRightTime_pos (T_LV := T_LV) hT_park]

/-- Strict positivity of `parkingCycleRemTime T_LV T_park T_mc l` for `l < k_p` whenever
`0 < T_park`, `0 < T_mc`, `T_park = (k_p : ℝ) * T_mc`, and
`parkingRightTime T_LV T_park ≠ (l : ℝ) * T_mc`. -/
theorem parkingCycleRemTime_pos {k_p l : ℕ} (hl : l < k_p) {T_LV T_park T_mc : ℝ}
    (hT_park : 0 < T_park) (hT_mc : 0 < T_mc) (hT_rel : T_park = (k_p : ℝ) * T_mc)
    (hne : parkingRightTime T_LV T_park ≠ (l : ℝ) * T_mc) :
    0 < parkingCycleRemTime T_LV T_park T_mc l := by
  have hnn := parkingCycleRemTime_nonneg (T_LV := T_LV) hl hT_park hT_mc hT_rel
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  rw [parkingCycleRemTime_apply] at heq
  split_ifs at heq with h
  · exact hne (sub_eq_zero.mp heq.symm)
  · have hl_lt : (l : ℝ) * T_mc < T_park := by
      rw [hT_rel]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) hT_mc
    linarith [parkingRightTime_pos (T_LV := T_LV) hT_park]

/-- At `l = 0`, `parkingCycleRemTime T_LV T_park T_mc 0` equals `parkingRightTime T_LV T_park > 0`
whenever `0 < T_park`. -/
theorem parkingCycleRemTime_zero_pos (T_LV : ℝ) {T_park : ℝ} (hT_park : 0 < T_park) (T_mc : ℝ) :
    0 < parkingCycleRemTime T_LV T_park T_mc 0 := by
  have hrp := parkingRightTime_pos (T_LV := T_LV) hT_park
  rw [parkingCycleRemTime_apply, Nat.cast_zero, zero_mul, sub_zero,
    ite_eq_left_iff.mpr fun h ↦ (h hrp.le).elim]
  exact hrp

/-- Strict positivity of `parkingCycleArrivalProb mu_LV T_park T_mc l` when `0 < mu_LV`,
`0 < T_park`, and `0 < T_mc`. -/
theorem parkingCycleArrivalProb_pos {mu_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc) (l : ℕ) :
    0 < parkingCycleArrivalProb mu_LV T_park T_mc l := by
  have h1 : 0 < 1 - Real.exp (-(mu_LV * T_mc)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc)))
  have h2 : 0 < 1 - Real.exp (-(mu_LV * T_park)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_park)))
  rw [parkingCycleArrivalProb_apply]
  exact mul_pos (div_pos h1 h2) (Real.exp_pos _)

/-- Normalization $\sum_{l=0}^{k_p - 1} \bar{\rho}_l = 1$ when `1 ≤ k_p`, `0 < mu_LV`,
`0 < T_mc`, and $T_{\mathrm{park}} = k_p T_{\mathrm{mc}}$. -/
theorem sum_parkingCycleArrivalProb_eq_one {k_p : ℕ} (hk : 1 ≤ k_p) {mu_LV T_park T_mc : ℝ}
    (hmu : 0 < mu_LV) (hT_mc : 0 < T_mc) (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    ∑ l ∈ Finset.range k_p, parkingCycleArrivalProb mu_LV T_park T_mc l = 1 := by
  let r : ℝ := Real.exp (-(mu_LV * T_mc))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc))
  have hr_ne : r ≠ 1 := hr_lt.ne
  have hT_park : 0 < T_park := by rw [hT_rel]; exact mul_pos (Nat.cast_pos.mpr hk) hT_mc
  have hpark_exp : Real.exp (-(mu_LV * T_park)) = r ^ k_p := by
    dsimp [r]; rw [← Real.exp_nat_mul, hT_rel]; congr 1; ring
  have hden_ne : 1 - r ^ k_p ≠ 0 := by
    rw [← hpark_exp]
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_park)))).ne'
  have hterm : ∀ l : ℕ, Real.exp (-((l : ℝ) * mu_LV * T_mc)) = r ^ l := fun l ↦ by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [parkingCycleArrivalProb_apply, ← Finset.mul_sum, hterm, geom_sum_eq hr_ne k_p,
    hpark_exp]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  field_simp [h1r, hden_ne]
  ring

/-- Unnormalized non-reordering state vector (`\label{eq:indirect_pi_np_park}`):
$\bigl(k_p C_{r_p}^+ P_{f_p} (I - C_{r_p}^+ P_{f_p})^{-1} +
\frac{1}{T_{\mathrm{mc}}} \sum_{l=0}^{k_p - 1} \bar{T}_l \bar{\rho}_l I\bigr) \pi^{q_p}$. -/
noncomputable def parkingNonReorderUnnorm (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    Fin (q_p + r_p + 1) → ℝ :=
  ((k_p : ℝ) •
      (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) +
    ((1 / T_mc) *
      ∑ l ∈ Finset.range k_p,
        parkingCycleRemTime T_LV T_park T_mc l *
          parkingCycleArrivalProb mu_LV T_park T_mc l) • 1) *ᵥ pi_q

/-- Definitional formula for `parkingNonReorderUnnorm`. -/
theorem parkingNonReorderUnnorm_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q =
      ((k_p : ℝ) •
          (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
            (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) +
        ((1 / T_mc) *
          ∑ l ∈ Finset.range k_p,
            parkingCycleRemTime T_LV T_park T_mc l *
              parkingCycleArrivalProb mu_LV T_park T_mc l) • 1) *ᵥ pi_q := rfl

/-- Coordinate evaluation formula for `parkingNonReorderUnnorm`. -/
@[simp, grind =]
theorem parkingNonReorderUnnorm_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ)
    (i : Fin (q_p + r_p + 1)) :
    parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i =
      (((k_p : ℝ) •
          (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
            (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) +
        ((1 / T_mc) *
          ∑ l ∈ Finset.range k_p,
            parkingCycleRemTime T_LV T_park T_mc l *
              parkingCycleArrivalProb mu_LV T_park T_mc l) • 1) *ᵥ pi_q) i := rfl

/-- Decomposition of `parkingNonReorderUnnorm` into full-cycle and arrival-cycle contributions. -/
theorem parkingNonReorderUnnorm_eq_add (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q =
      (k_p : ℝ) •
          ((stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
            (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) *ᵥ
            pi_q) +
        ((1 / T_mc) *
          ∑ l ∈ Finset.range k_p,
            parkingCycleRemTime T_LV T_park T_mc l *
              parkingCycleArrivalProb mu_LV T_park T_mc l) • pi_q := by
  rw [parkingNonReorderUnnorm_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Expected non-reordering duration $T^{\mathrm{np}_p}$ in units of $T_{\mathrm{mc}}$. -/
noncomputable def parkingNonReorderDuration (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) : ℝ :=
  ∑ i : Fin (q_p + r_p + 1),
    parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i

/-- Definitional formula for `parkingNonReorderDuration`. -/
theorem parkingNonReorderDuration_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q =
      ∑ i : Fin (q_p + r_p + 1),
        parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i := rfl

/-- Evaluation formula for `parkingNonReorderDuration`. -/
theorem parkingNonReorderDuration_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q =
      ∑ i : Fin (q_p + r_p + 1),
        parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i := rfl

/-- Stationary state distribution $\pi^{\mathrm{np}_p}$ during the parking non-reordering
period (`\label{eq:indirect_pi_np_park}`). -/
noncomputable def parkingPiNP (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    Fin (q_p + r_p + 1) → ℝ :=
  (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q)⁻¹ •
    parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q

/-- Definitional formula for `parkingPiNP`. -/
theorem parkingPiNP_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ) :
    parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q)⁻¹ •
        parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q := rfl

/-- Coordinate evaluation formula for `parkingPiNP`. -/
theorem parkingPiNP_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (pi_q : Fin (q_p + r_p + 1) → ℝ)
    (i : Fin (q_p + r_p + 1)) :
    parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q)⁻¹ *
        parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i := rfl

/-- Entrywise nonnegativity of `parkingNonReorderUnnorm`. -/
theorem parkingNonReorderUnnorm_nonneg (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    {mu_LV T_LV T_park T_mc : ℝ} (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) {pi_q : Fin (q_p + r_p + 1) → ℝ}
    (hpi : ∀ i, 0 ≤ pi_q i) (i : Fin (q_p + r_p + 1)) :
    0 ≤ parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q i := by
  have hM_nn : ∀ a b, 0 ≤
      (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) a b := by
    intro a b
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_
      (inv_one_sub_stateDivPos_mul_parkingFailure_nonneg q_p r_p hη hsum hη0 m b)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (stateDivPos_nonneg (q_p + r_p) r_p a l)
      (parkingFailureMatrix_nonneg (q_p + r_p) hη hsum l m)
  have hsum_nn : 0 ≤ (1 / T_mc) * ∑ l ∈ Finset.range k_p,
      parkingCycleRemTime T_LV T_park T_mc l * parkingCycleArrivalProb mu_LV T_park T_mc l := by
    refine mul_nonneg (one_div_nonneg.mpr hT_mc.le) (Finset.sum_nonneg fun l hl ↦ ?_)
    exact mul_nonneg
      (parkingCycleRemTime_nonneg (Finset.mem_range.mp hl) hT_park hT_mc hT_rel)
      (parkingCycleArrivalProb_pos hmu hT_park hT_mc l).le
  rw [parkingNonReorderUnnorm_eq_add, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg k_p) ?_) (mul_nonneg hsum_nn (hpi i))
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn i j) (hpi j)

/-- Nonnegativity of `parkingNonReorderDuration`. -/
theorem parkingNonReorderDuration_nonneg (q_p r_p k_p : ℕ) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    {mu_LV T_LV T_park T_mc : ℝ} (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) {pi_q : Fin (q_p + r_p + 1) → ℝ}
    (hpi : ∀ i, 0 ≤ pi_q i) :
    0 ≤ parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q :=
  Finset.sum_nonneg fun i _ ↦
    parkingNonReorderUnnorm_nonneg q_p r_p k_p hη hsum hη0 hmu hT_park hT_mc hT_rel hpi i

/-- Strict positivity $T^{\mathrm{np}_p} > 0$ for any probability distribution `pi_q` whenever
`1 ≤ k_p`, `0 < mu_LV`, `0 < T_park`, `0 < T_mc`, and $T_{\mathrm{park}} = k_p T_{\mathrm{mc}}$. -/
theorem parkingNonReorderDuration_pos (q_p r_p : ℕ) {k_p : ℕ} (hk : 1 ≤ k_p) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    {mu_LV T_LV T_park T_mc : ℝ} (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) {pi_q : Fin (q_p + r_p + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_q) :
    0 < parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q := by
  have hM_nn : ∀ a b, 0 ≤
      (stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) a b := by
    intro a b
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_
      (inv_one_sub_stateDivPos_mul_parkingFailure_nonneg q_p r_p hη hsum hη0 m b)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (stateDivPos_nonneg (q_p + r_p) r_p a l)
      (parkingFailureMatrix_nonneg (q_p + r_p) hη hsum l m)
  have hterm0 : 0 < parkingCycleRemTime T_LV T_park T_mc 0 *
      parkingCycleArrivalProb mu_LV T_park T_mc 0 :=
    mul_pos (parkingCycleRemTime_zero_pos T_LV hT_park T_mc)
      (parkingCycleArrivalProb_pos hmu hT_park hT_mc 0)
  have hsum_pos : 0 < ∑ l ∈ Finset.range k_p,
      parkingCycleRemTime T_LV T_park T_mc l * parkingCycleArrivalProb mu_LV T_park T_mc l := by
    have hle := Finset.single_le_sum
      (f := fun l ↦ parkingCycleRemTime T_LV T_park T_mc l *
        parkingCycleArrivalProb mu_LV T_park T_mc l)
      (fun l hl ↦ mul_nonneg
        (parkingCycleRemTime_nonneg (Finset.mem_range.mp hl) hT_park hT_mc hT_rel)
        (parkingCycleArrivalProb_pos hmu hT_park hT_mc l).le)
      (Finset.mem_range.mpr hk)
    linarith
  have hc_pos : 0 < (1 / T_mc) * ∑ l ∈ Finset.range k_p,
      parkingCycleRemTime T_LV T_park T_mc l * parkingCycleArrivalProb mu_LV T_park T_mc l :=
    mul_pos (one_div_pos.mpr hT_mc) hsum_pos
  rw [parkingNonReorderDuration_def]
  simp_rw [parkingNonReorderUnnorm_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfst : 0 ≤ (k_p : ℝ) * ∑ i : Fin (q_p + r_p + 1),
      ((stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η *
        (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) η)⁻¹) *ᵥ pi_q) i := by
    refine mul_nonneg (Nat.cast_nonneg k_p) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn i j) (hpi.nonneg j)
  rw [hpi.sum_eq_one, mul_one]
  linarith

/-- `parkingPiNP` is a probability distribution whenever `0 < parkingNonReorderDuration` and the
unnormalized entries are nonnegative. -/
theorem isProbDist_parkingPiNP_of_pos {q_p r_p k_p : ℕ} {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    {mu_LV T_LV T_park T_mc : ℝ} (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) {pi_q : Fin (q_p + r_p + 1) → ℝ}
    (hpi : ∀ i, 0 ≤ pi_q i)
    (hpos : 0 < parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q) :
    ProbabilityTheory.IsProbDist
      (parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [parkingPiNP_apply]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (parkingNonReorderUnnorm_nonneg q_p r_p k_p hη hsum hη0 hmu hT_park hT_mc hT_rel hpi i)
  · simp_rw [parkingPiNP_apply, ← Finset.mul_sum, ← parkingNonReorderDuration_def]
    exact inv_mul_cancel₀ hpos.ne'

/-- `parkingPiNP` is a probability distribution whenever `IsProbDist pi_q`, `1 ≤ k_p`,
`0 < mu_LV`, `0 < T_park`, `0 < T_mc`, and $T_{\mathrm{park}} = k_p T_{\mathrm{mc}}$. -/
theorem isProbDist_parkingPiNP (q_p r_p : ℕ) {k_p : ℕ} (hk : 1 ≤ k_p) {η : ℕ → ℝ}
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hη0 : η 0 < 1)
    {mu_LV T_LV T_park T_mc : ℝ} (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) {pi_q : Fin (q_p + r_p + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_q) :
    ProbabilityTheory.IsProbDist
      (parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q) :=
  isProbDist_parkingPiNP_of_pos hη hsum hη0 hmu hT_park hT_mc hT_rel hpi.nonneg
    (parkingNonReorderDuration_pos q_p r_p hk hη hsum hη0 hmu hT_park hT_mc hT_rel hpi)

/-- Continuity of `x ↦ parkingNonReorderUnnorm ... (η x) ... (pi_q x)` on `s`. -/
theorem continuousOn_parkingNonReorderUnnorm {E : Type*} [TopologicalSpace E] (q_p r_p k_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    {pi_q : E → Fin (q_p + r_p + 1) → ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_zero : ∀ x ∈ s, η x 0 < 1)
    (hpi_cont : ContinuousOn pi_q s) :
    ContinuousOn
      (fun x ↦ parkingNonReorderUnnorm q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (pi_q x)) s := by
  have hP : ContinuousOn (fun x ↦ parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_parkingFailureMatrix (q_p + r_p) hη_cont
  have hB : ContinuousOn
      (fun x ↦ 1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) (η x)) s :=
    continuousOn_const.sub (continuousOn_const.mul hP)
  have hinv : ContinuousOn
      (fun x ↦ (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) (η x))⁻¹) s :=
    continuousOn_matrix_inv hB fun x hx ↦
      isUnit_one_sub_stateDivPos_mul_parkingFailure q_p r_p (hη_nonneg x hx)
        (hη_sum x hx) (hη_zero x hx)
  have hM : ContinuousOn
      (fun x ↦ stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) (η x) *
        (1 - stateDivPos (q_p + r_p) r_p * parkingFailureMatrix (q_p + r_p) (η x))⁻¹) s :=
    (continuousOn_const.mul hP).mul hinv
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [parkingNonReorderUnnorm_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((continuousOn_matrix_mulVec_apply hM hpi_cont i).const_mul _).add
    (((continuous_apply i).comp_continuousOn hpi_cont).const_mul _)

/-- Continuity of `x ↦ parkingNonReorderDuration ... (η x) ... (pi_q x)` on `s`. -/
theorem continuousOn_parkingNonReorderDuration {E : Type*} [TopologicalSpace E] (q_p r_p k_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    {pi_q : E → Fin (q_p + r_p + 1) → ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_zero : ∀ x ∈ s, η x 0 < 1)
    (hpi_cont : ContinuousOn pi_q s) :
    ContinuousOn
      (fun x ↦ parkingNonReorderDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (pi_q x)) s := by
  have hU := continuousOn_parkingNonReorderUnnorm q_p r_p k_p (mu_LV := mu_LV) (T_LV := T_LV)
    (T_park := T_park) (T_mc := T_mc) hη_cont hη_nonneg hη_sum hη_zero hpi_cont
  refine continuousOn_multiset_sum (Finset.univ : Finset (Fin (q_p + r_p + 1))).val fun i _ ↦ ?_
  exact (continuous_apply i).comp_continuousOn hU

/-- Continuity of `x ↦ parkingPiNP ... (η x) ... (pi_q x)` on `s`. -/
theorem continuousOn_parkingPiNP {E : Type*} [TopologicalSpace E] (q_p r_p : ℕ) {k_p : ℕ}
    (hk : 1 ≤ k_p) {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    {pi_q : E → Fin (q_p + r_p + 1) → ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_zero : ∀ x ∈ s, η x 0 < 1)
    (hpi_cont : ContinuousOn pi_q s)
    (hpi_prob : ∀ x ∈ s, ProbabilityTheory.IsProbDist (pi_q x))
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    ContinuousOn
      (fun x ↦ parkingPiNP q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (pi_q x)) s := by
  have hU := continuousOn_parkingNonReorderUnnorm q_p r_p k_p (mu_LV := mu_LV) (T_LV := T_LV)
    (T_park := T_park) (T_mc := T_mc) hη_cont hη_nonneg hη_sum hη_zero hpi_cont
  have hD := continuousOn_parkingNonReorderDuration q_p r_p k_p (mu_LV := mu_LV) (T_LV := T_LV)
    (T_park := T_park) (T_mc := T_mc) hη_cont hη_nonneg hη_sum hη_zero hpi_cont
  refine (hD.inv₀ fun x hx ↦ ?_).smul hU
  exact (parkingNonReorderDuration_pos q_p r_p hk (hη_nonneg x hx) (hη_sum x hx)
    (hη_zero x hx) hmu hT_park hT_mc hT_rel (hpi_prob x hx)).ne'

end IndirectParkingNonReorder

/-! ### 3. Combined parking stationary distribution $\pi^{\mathrm{ir}_p}$ and cycle period -/

section IndirectParkingCombined

/-- Overall stationary state distribution $\pi^{\mathrm{ir}_p}$ of the parking orbit under the
indirect resupply strategy (`\label{eq:indirect_park_sol}`). -/
noncomputable def parkingPiIR (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    Fin (q_p + r_p + 1) → ℝ :=
  let pi_q := parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park
  let pi_r := parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park
  let T_np := parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q
  let T_wp := parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r
  (T_np / (T_np + T_wp)) • parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q +
    (T_wp / (T_np + T_wp)) • parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r

/-- Definitional formula for `parkingPiIR`. -/
theorem parkingPiIR_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    parkingPiIR q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) /
        (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
          parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park))) •
        parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
      (parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) /
        (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
          parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park))) •
        parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) := rfl

/-- Coordinate evaluation formula for `parkingPiIR`. -/
theorem parkingPiIR_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT_park : 0 < T_park)
    (i : Fin (q_p + r_p + 1)) :
    parkingPiIR q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park i =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) /
        (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
          parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park))) *
        parkingPiNP q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) i +
      (parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) /
        (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
          parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park))) *
        parkingPiWP q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) i := rfl

/-- Average replenishment cycle period $T_{\mathrm{cycle}}^{\mathrm{ir}_p} =
(T^{\mathrm{np}_p} + T^{\mathrm{wp}_p}) T_{\mathrm{mc}}$ of the parking orbit. -/
noncomputable def parkingCycleDuration (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT_park : 0 < T_park) : ℝ :=
  (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
      (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
    parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
      (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park)) * T_mc

/-- Definitional formula for `parkingCycleDuration`. -/
theorem parkingCycleDuration_def (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    parkingCycleDuration q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
        parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park)) * T_mc := rfl

/-- Evaluation formula for `parkingCycleDuration`. -/
theorem parkingCycleDuration_apply (q_p r_p k_p : ℕ) (η : ℕ → ℝ) (mu_LV T_LV T_park T_mc : ℝ)
    (hη : ∀ d, 0 ≤ η d) (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1)
    (hpos : ∃ d, 1 ≤ d ∧ 0 < η d) (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    parkingCycleDuration q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
        parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park)) * T_mc := rfl

/-- Unnormalized representation of `parkingPiIR` as
`(T_np + T_wp)⁻¹ • (unnorm_np + unnorm_wp)`. -/
theorem parkingPiIR_eq_inv_smul_add (q_p r_p : ℕ) {k_p : ℕ} (hk : 1 ≤ k_p) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    parkingPiIR q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park =
      (parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
        parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc
          (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park))⁻¹ •
        (parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park) +
          parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc
            (parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park)) := by
  let pi_q := parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park
  let pi_r := parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park
  let u_np := parkingNonReorderUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q
  let u_wp := parkingWaitUnnorm q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r
  let T_np := parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q
  let T_wp := parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r
  have hη0 := zero_lt_one_of_exists_pos hη hsum hpos
  have hTnp_pos : 0 < T_np := parkingNonReorderDuration_pos q_p r_p hk hη hsum hη0 hmu
    hT_park hT_mc hT_rel isProbDist_parkingPiQ
  have hTwp_pos : 0 < T_wp := parkingWaitDuration_pos q_p r_p k_p hη hsum hmu hT_LV hT_park hT_mc
    isProbDist_parkingPiR
  ext i
  rw [parkingPiIR_apply, parkingPiNP_apply, parkingPiWP_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  have hnp : (T_np / (T_np + T_wp)) * (T_np⁻¹ * u_np i) = (T_np + T_wp)⁻¹ * u_np i := by
    field_simp [hTnp_pos.ne']
  have hwp : (T_wp / (T_np + T_wp)) * (T_wp⁻¹ * u_wp i) = (T_np + T_wp)⁻¹ * u_wp i := by
    field_simp [hTwp_pos.ne']
  rw [hnp, hwp, mul_add]

/-- `parkingPiIR` is a probability distribution on `Fin (q_p + r_p + 1)`. -/
theorem isProbDist_parkingPiIR (q_p r_p : ℕ) {k_p : ℕ} (hk : 1 ≤ k_p) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    ProbabilityTheory.IsProbDist
      (parkingPiIR q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park) := by
  let pi_q := parkingPiQ q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park
  let pi_r := parkingPiR q_p r_p η mu_LV T_LV T_park hη hsum hpos hmu hT_park
  let T_np := parkingNonReorderDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_q
  let T_wp := parkingWaitDuration q_p r_p k_p η mu_LV T_LV T_park T_mc pi_r
  have hη0 := zero_lt_one_of_exists_pos hη hsum hpos
  have hpiq : ProbabilityTheory.IsProbDist pi_q := isProbDist_parkingPiQ
  have hpir : ProbabilityTheory.IsProbDist pi_r := isProbDist_parkingPiR
  have hTnp_pos : 0 < T_np :=
    parkingNonReorderDuration_pos q_p r_p hk hη hsum hη0 hmu hT_park hT_mc hT_rel hpiq
  have hTwp_pos : 0 < T_wp :=
    parkingWaitDuration_pos q_p r_p k_p hη hsum hmu hT_LV hT_park hT_mc hpir
  have htot_pos : 0 < T_np + T_wp := add_pos hTnp_pos hTwp_pos
  rw [parkingPiIR_eq_inv_smul_add q_p r_p hk η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_LV
    hT_park hT_mc hT_rel, ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr htot_pos.le) (add_nonneg
      (parkingNonReorderUnnorm_nonneg q_p r_p k_p hη hsum hη0 hmu hT_park hT_mc hT_rel
        hpiq.nonneg i)
      (parkingWaitUnnorm_nonneg q_p r_p k_p hη hsum hmu hT_LV hT_park hT_mc hpir.nonneg i))
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    change (T_np + T_wp)⁻¹ * (T_np + T_wp) = 1
    exact inv_mul_cancel₀ htot_pos.ne'

/-- `parkingPiIR` belongs to `standardSimplex (q_p + r_p)`. -/
theorem mem_standardSimplex_parkingPiIR (q_p r_p : ℕ) {k_p : ℕ} (hk : 1 ≤ k_p) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    parkingPiIR q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park ∈
      standardSimplex (q_p + r_p) :=
  (mem_standardSimplex_iff (q_p + r_p)).mpr
    (isProbDist_parkingPiIR q_p r_p hk η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_LV
      hT_park hT_mc hT_rel)

/-- Strict positivity of `parkingCycleDuration`. -/
theorem parkingCycleDuration_pos (q_p r_p : ℕ) {k_p : ℕ} (hk : 1 ≤ k_p) (η : ℕ → ℝ)
    (mu_LV T_LV T_park T_mc : ℝ) (hη : ∀ d, 0 ≤ η d)
    (hsum : ∀ n, ∑ d ∈ Finset.range n, η d ≤ 1) (hpos : ∃ d, 1 ≤ d ∧ 0 < η d)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    0 < parkingCycleDuration q_p r_p k_p η mu_LV T_LV T_park T_mc hη hsum hpos hmu hT_park := by
  rw [parkingCycleDuration_def]
  have hη0 := zero_lt_one_of_exists_pos hη hsum hpos
  have hTnp := parkingNonReorderDuration_pos q_p r_p hk hη hsum hη0 hmu (T_LV := T_LV)
    hT_park hT_mc hT_rel
    (isProbDist_parkingPiQ (η := η) (mu_LV := mu_LV) (T_LV := T_LV) (T_park := T_park)
      (hη := hη) (hsum := hsum) (hpos := hpos) (hmu := hmu) (hT := hT_park))
  have hTwp := parkingWaitDuration_pos q_p r_p k_p hη hsum hmu hT_LV hT_park hT_mc
    (isProbDist_parkingPiR (η := η) (mu_LV := mu_LV) (T_LV := T_LV) (T_park := T_park)
      (hη := hη) (hsum := hsum) (hpos := hpos) (hmu := hmu) (hT := hT_park))
  exact mul_pos (add_pos hTnp hTwp) hT_mc

/-- Continuity of `x ↦ parkingCycleDuration` on a valid demand-distribution parameter set `s`. -/
theorem continuousOn_parkingCycleDuration {E : Type*} [TopologicalSpace E] (q_p r_p k_p : ℕ)
    {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_pos : ∀ x ∈ s, ∃ d, 1 ≤ d ∧ 0 < η x d)
    (hmu : 0 < mu_LV) (hT_park : 0 < T_park) :
    ContinuousOn
      (fun x ↦ @dite ℝ (x ∈ s) (Classical.propDecidable _)
        (fun hx ↦ parkingCycleDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc
          (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT_park)
        (fun _ ↦ 0))
      s := by
  let piQ_ext : E → Fin (q_p + r_p + 1) → ℝ :=
    fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
      (fun hx ↦ parkingPiQ q_p r_p (η x) mu_LV T_LV T_park
        (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT_park)
      (fun _ ↦ 0)
  let piR_ext : E → Fin (q_p + r_p + 1) → ℝ :=
    fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
      (fun hx ↦ parkingPiR q_p r_p (η x) mu_LV T_LV T_park
        (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT_park)
      (fun _ ↦ 0)
  have hQ_cont : ContinuousOn piQ_ext s :=
    continuousOn_parkingPiQ q_p r_p hη_cont hη_nonneg hη_sum hη_pos hmu hT_park
  have hR_cont : ContinuousOn piR_ext s :=
    continuousOn_parkingPiR q_p r_p hη_cont hη_nonneg hη_sum hη_pos hmu hT_park
  have hη_zero : ∀ x ∈ s, η x 0 < 1 := fun x hx ↦
    zero_lt_one_of_exists_pos (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)
  have hTnp_cont := continuousOn_parkingNonReorderDuration q_p r_p k_p
    (mu_LV := mu_LV) (T_LV := T_LV) (T_park := T_park) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hη_zero hQ_cont
  have hTwp_cont := continuousOn_parkingWaitDuration q_p r_p k_p (T_LV := T_LV) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hR_cont hmu hT_park
  refine ((hTnp_cont.add hTwp_cont).mul (continuousOn_const (c := T_mc))).congr fun x hx ↦ ?_
  simp only [dite_eq_left hx, parkingCycleDuration_def, piQ_ext, piR_ext,
    Pi.add_apply, Pi.mul_apply]

/-- Continuity of `x ↦ parkingPiIR` on a valid demand-distribution parameter set `s`. -/
theorem continuousOn_parkingPiIR {E : Type*} [TopologicalSpace E] (q_p r_p : ℕ) {k_p : ℕ}
    (hk : 1 ≤ k_p) {s : Set E} {η : E → ℕ → ℝ} {mu_LV T_LV T_park T_mc : ℝ}
    (hη_cont : ∀ d, ContinuousOn (fun x ↦ η x d) s)
    (hη_nonneg : ∀ x ∈ s, ∀ d, 0 ≤ η x d)
    (hη_sum : ∀ x ∈ s, ∀ n, ∑ d ∈ Finset.range n, η x d ≤ 1)
    (hη_pos : ∀ x ∈ s, ∃ d, 1 ≤ d ∧ 0 < η x d)
    (hmu : 0 < mu_LV) (hT_LV : 0 ≤ T_LV) (hT_park : 0 < T_park) (hT_mc : 0 < T_mc)
    (hT_rel : T_park = (k_p : ℝ) * T_mc) :
    ContinuousOn
      (fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
        (fun hx ↦ parkingPiIR q_p r_p k_p (η x) mu_LV T_LV T_park T_mc
          (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT_park)
        (fun _ ↦ 0))
      s := by
  let piQ_ext : E → Fin (q_p + r_p + 1) → ℝ :=
    fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
      (fun hx ↦ parkingPiQ q_p r_p (η x) mu_LV T_LV T_park
        (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT_park)
      (fun _ ↦ 0)
  let piR_ext : E → Fin (q_p + r_p + 1) → ℝ :=
    fun x ↦ @dite (Fin (q_p + r_p + 1) → ℝ) (x ∈ s) (Classical.propDecidable _)
      (fun hx ↦ parkingPiR q_p r_p (η x) mu_LV T_LV T_park
        (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx) hmu hT_park)
      (fun _ ↦ 0)
  have hQ_cont : ContinuousOn piQ_ext s :=
    continuousOn_parkingPiQ q_p r_p hη_cont hη_nonneg hη_sum hη_pos hmu hT_park
  have hR_cont : ContinuousOn piR_ext s :=
    continuousOn_parkingPiR q_p r_p hη_cont hη_nonneg hη_sum hη_pos hmu hT_park
  have hQ_prob : ∀ x ∈ s, ProbabilityTheory.IsProbDist (piQ_ext x) := fun x hx ↦ by
    simp only [piQ_ext, dite_eq_left hx]; exact isProbDist_parkingPiQ
  have hR_prob : ∀ x ∈ s, ProbabilityTheory.IsProbDist (piR_ext x) := fun x hx ↦ by
    simp only [piR_ext, dite_eq_left hx]; exact isProbDist_parkingPiR
  have hη_zero : ∀ x ∈ s, η x 0 < 1 := fun x hx ↦
    zero_lt_one_of_exists_pos (hη_nonneg x hx) (hη_sum x hx) (hη_pos x hx)
  have hTnp_cont := continuousOn_parkingNonReorderDuration q_p r_p k_p
    (mu_LV := mu_LV) (T_LV := T_LV) (T_park := T_park) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hη_zero hQ_cont
  have hTwp_cont := continuousOn_parkingWaitDuration q_p r_p k_p (T_LV := T_LV) (T_mc := T_mc)
    hη_cont hη_nonneg hη_sum hR_cont hmu hT_park
  have hNP_cont := continuousOn_parkingPiNP q_p r_p hk (mu_LV := mu_LV) (T_LV := T_LV)
    (T_park := T_park) (T_mc := T_mc) hη_cont hη_nonneg hη_sum hη_zero hQ_cont hQ_prob
    hmu hT_park hT_mc hT_rel
  have hWP_cont := continuousOn_parkingPiWP q_p r_p k_p hη_cont hη_nonneg hη_sum hR_cont hR_prob
    hmu hT_LV hT_park hT_mc
  have htot_ne : ∀ x ∈ s,
      parkingNonReorderDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piQ_ext x) +
        parkingWaitDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piR_ext x) ≠ 0 := by
    intro x hx
    have h1 := parkingNonReorderDuration_pos q_p r_p hk (hη_nonneg x hx) (hη_sum x hx)
      (hη_zero x hx) hmu (T_LV := T_LV) hT_park hT_mc hT_rel (hQ_prob x hx)
    have h2 := parkingWaitDuration_pos q_p r_p k_p (hη_nonneg x hx) (hη_sum x hx)
      hmu hT_LV hT_park hT_mc (hR_prob x hx)
    linarith
  have hcomb : ContinuousOn
      (fun x ↦
        (parkingNonReorderDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piQ_ext x) /
          (parkingNonReorderDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piQ_ext x) +
            parkingWaitDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piR_ext x))) •
          parkingPiNP q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piQ_ext x) +
        (parkingWaitDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piR_ext x) /
          (parkingNonReorderDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piQ_ext x) +
            parkingWaitDuration q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piR_ext x))) •
          parkingPiWP q_p r_p k_p (η x) mu_LV T_LV T_park T_mc (piR_ext x)) s :=
    ((hTnp_cont.div (hTnp_cont.add hTwp_cont) htot_ne).smul hNP_cont).add
      ((hTwp_cont.div (hTnp_cont.add hTwp_cont) htot_ne).smul hWP_cont)
  refine hcomb.congr fun x hx ↦ ?_
  simp only [dite_eq_left hx, parkingPiIR_def, piQ_ext, piR_ext]

end IndirectParkingCombined

end Papers.arxiv_2408_09250
