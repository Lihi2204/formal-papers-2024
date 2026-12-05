module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2405_08401.Kinematics
public import Papers.arxiv_2405_08401.FubiniDecomposition
public import Papers.arxiv_2405_08401.SubstitutionCalculus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Discretization, Precomputed Antiderivatives, and Complexity (`DiscretizationAndComplexity`)

Formalization of Section V ("Problem Solution": Discretization, Area under $\mathbf{B}$, Area
under $\mathbf{C}$) and Section VI ("Practical Results": Algorithmic Equivalence, Global
Optimization, and Asymptotic Complexity) of F. Duerr, J. Ziehn, R. Kohlhaas, M. Roschani, M. Ruf,
and J. Beyerer, *"Realtime Global Optimization of a Fail-Safe Emergency Stop Maneuver for
Arbitrary Electrical / Electronical Failures in Automated Driving"*, `arXiv:2405.08401v1` (2020
IEEE 23rd International Conference on Intelligent Transportation Systems).

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Discretization grids and trajectory envelopes (Section V-A)**:
  `timeGrid`, `timeGrid_def`, `card_timeGrid_le`, `card_timeGrid_eq`,
  `spaceGrid`, `spaceGrid_def`, `card_spaceGrid_le`, `card_spaceGrid_eq`,
  `activeSpaceGrid`, `activeSpaceGrid_def`, `card_activeSpaceGrid_le`,
  `accelGrid`, `accelGrid_def`, `card_accelGrid_le`, `card_accelGrid_eq`, `accelGrid_nonempty`,
  `sigmaMinEnvelope`, `sigmaMaxEnvelope`, `rawSigmaMinEnvelope`, `rawSigmaMaxEnvelope`,
  `stoppingTiming_mono_tFail`, `sigmaMinEnvelope_le_sigmaMaxEnvelope`,
  `sigmaMinEnvelope_gt_sigmaMaxEnvelope_counterexample`, `familyTiming_mem_uniformEnvelope`,
  `firstStepPosDiff_le`.
* **Precomputed antiderivatives and discrete equivalence (Sections V-B and V-C)**:
  `prefixSum`, `prefixSum_def`, `prefixSum_sub_eq_sum_Ioc`, `abs_prefixSum_sub_eq_sum_Ioc`,
  `weightB`, `weightCPlay`, `weightCStop`,
  `antiderivB`, `rawAntiderivB`, `rawAntiderivB_counterexample`,
  `antiderivCPlay`, `antiderivCStop`,
  `evalB`, `evalCPlay`, `evalCStop`, `evalCSplit`, `evalCandidateTotal`,
  `evalB_eq_sum_Ioc`, `evalB_eq_sum_Ioc_of_nonpos`, `evalCPlay_eq_sum_Ioc`,
  `evalCStop_eq_sum_Ioc`, `evalCSplit_eq_sum_Ioc`, `evalCandidateTotal_eq_sum`,
  `exists_minOn_accelGrid`.
* **Algorithmic complexity and speedup (Section VI)**:
  `directSolverOps`, `proposedPrecomputeOps`, `proposedEvalOps`, `proposedTotalOps`,
  `proposedSpaceCells`, `directSolverOps_le_of_tFail_le`, `directSolverOps_isBigO`,
  `proposedTotalOps_isBigO`, `proposedSpaceCells_isBigO`,
  `proposedTotalOps_le_directSolverOps`, `proposedTotalOps_lt_directSolverOps`,
  `proposedTotalOps_speedup_factor`, `benchmark_discretization_and_complexity`.

## Source correspondence

* Section V-A ("Discretization"):
  * Time grid $\hat{T}$, spatial grid $\hat{S}$, active spatial slice $\hat{S}(t)$, and
    candidate deceleration grid $\hat{A}$:
    `timeGrid`, `spaceGrid`, `activeSpaceGrid`, `accelGrid`.
  * Shortest and longest trajectory envelopes $\sigma_{\min}(t)$ and $\sigma_{\max}(t)$:
    `sigmaMinEnvelope`, `sigmaMaxEnvelope`, `rawSigmaMinEnvelope`, `rawSigmaMaxEnvelope`,
    `sigmaMinEnvelope_le_sigmaMaxEnvelope`, `familyTiming_mem_uniformEnvelope`.
  * First-step positional approximation bound over $t \in [t_{\mathrm{now}}, t_{\mathrm{now}} +
    \hat{\Delta} t]$: `firstStepPosDiff_le`.
* Section V-B ("Area under $\mathbf{B}$"):
  * Precomputed weight $W^{\mathbf{B}}(\hat{t}, \hat{s})$ and antiderivative
    $\mathcal{I}^{\mathbf{B}}(\hat{t}, \hat{s})$:
    `weightB`, `antiderivB`, `rawAntiderivB`, `evalB`, `evalB_eq_sum_Ioc`,
    `evalB_eq_sum_Ioc_of_nonpos`.
* Section V-C ("Area under $\mathbf{C}$"):
  * Candidate-invariant weights $W^{\mathbf{C}_\blacktriangleright}$ and
    $W^{\mathbf{C}_\blacksquare}$, prefix-sum tables
    $\mathcal{I}^{\mathbf{C}_\blacktriangleright}$ and $\mathcal{I}^{\mathbf{C}_\blacksquare}$,
    regime evaluators $P^{\mathbf{C}_\blacktriangleright}$ and $P^{\mathbf{C}_\blacksquare}$, and
    regime-splitting evaluator across $[s_\blacksquare, t_\blacksquare]$:
    `weightCPlay`, `weightCStop`, `antiderivCPlay`, `antiderivCStop`,
    `evalCPlay`, `evalCStop`, `evalCSplit`, `evalCandidateTotal`,
    `evalCPlay_eq_sum_Ioc`, `evalCStop_eq_sum_Ioc`, `evalCSplit_eq_sum_Ioc`.
* Section VI ("Practical Results"):
  * Global minimizer attainment over $\hat{A}$: `exists_minOn_accelGrid`.
  * Worst-case time complexity $\mathcal{O}(|\hat{A}| \, |\hat{T}| \, |\hat{T}_{\mathrm{fail}}|)
    \le \mathcal{O}(|\hat{A}| \, |\hat{T}| \, |\hat{S}|)$ for the direct solver, space complexity
    $\mathcal{O}(|\hat{S}| \, |\hat{T}|)$, and time complexity
    $\mathcal{O}(|\hat{S}| \, |\hat{T}| + |\hat{A}| \, |\hat{T}|)$ with speedup factor
    $\Omega(\min(|\hat{A}|, |\hat{S}|))$ for the proposed solver:
    `directSolverOps`, `proposedPrecomputeOps`, `proposedEvalOps`, `proposedTotalOps`,
    `proposedSpaceCells`, `directSolverOps_le_of_tFail_le`, `directSolverOps_isBigO`,
    `proposedTotalOps_isBigO`, `proposedSpaceCells_isBigO`,
    `proposedTotalOps_lt_directSolverOps`, `proposedTotalOps_speedup_factor`.

## Formalization Notes

1. **Swapped deceleration bounds and ordering condition in $\sigma_{\min}(t)$ and
   $\sigma_{\max}(t)$ (Section V-A, `arXiv:2405.08401v1`)**:
   The displayed envelope definitions write
   $\sigma_{\min}(t) = \sigma(t, t_{\mathrm{fail}} = (a_{\max} - a_{\mathrm{prev}})/\kappa,
   a_{\max})$ and
   $\sigma_{\max}(t) = \sigma(t, t_{\mathrm{fail}} = (a_{\min} - a_{\mathrm{prev}})/\kappa,
   a_{\min})$, swapping $a_{\min}$ and $a_{\max}$ (since $a_{\min} < a_{\max} < 0$, stronger
   braking $a_{\min}$ produces shorter distances) and using signed $\kappa$ in
   $(a_{\min} - a_{\mathrm{prev}})/\kappa$. Even after repairing the swap to
   `sigmaMinEnvelope` ($a_{\min}$, $t_{\mathrm{fail}} = (a_{\mathrm{prev}} - a_{\min})/\kappa$)
   and `sigmaMaxEnvelope` ($a_{\max}$, $t_{\mathrm{fail}} = (a_{\max} - a_{\mathrm{prev}})/\kappa$)
   with $\kappa > 0$, the inequality $\sigma_{\min}(t) \le \sigma_{\max}(t)$ holds for all $t$
   only when $(a_{\mathrm{prev}} - a_{\min})/\kappa \le (a_{\max} - a_{\mathrm{prev}})/\kappa$
   (equivalently $2 a_{\mathrm{prev}} \le a_{\min} + a_{\max}$, proved in
   `sigmaMinEnvelope_le_sigmaMaxEnvelope`). When
   $(a_{\max} - a_{\mathrm{prev}})/\kappa < (a_{\mathrm{prev}} - a_{\min})/\kappa$ (such as the
   reference parameters $a_{\min} = -9$, $a_{\mathrm{prev}} = -2$, $a_{\max} = -1$),
   $\sigma_{\min}(t) > \sigma_{\max}(t)$ on
   $t \in ((a_{\max} - a_{\mathrm{prev}})/\kappa, (a_{\mathrm{prev}} - a_{\min})/\kappa]$
   (`sigmaMinEnvelope_gt_sigmaMaxEnvelope_counterexample`). The uniform trajectory enclosure valid
   for all $t_{\mathrm{fail}} \in [t_{\mathrm{now}}, t_{\mathrm{plan}}]$ and
   $a_{\mathrm{next}} \in [a_{\min}, a_{\max}]$ is
   $[\sigma(t, v_0, t_{\mathrm{now}}, a_{\min}),\, \sigma(t, v_0, t_{\mathrm{plan}}, a_{\max})]$
   (`familyTiming_mem_uniformEnvelope`).
2. **First-step positional approximation inequality (Section V-A, `arXiv:2405.08401v1`)**:
   The displayed bound writes
   $v_0 t - (v_0 t + \tfrac{1}{2} a_{\max} \hat{\Delta} t) \le \tfrac{1}{2} a_{\max}
   \hat{\Delta} t^2 = 4.5\,\mathrm{cm}$, omitting the square on $\hat{\Delta} t$ on the left-hand
   side and writing $a_{\max}$ ($-1\,\mathrm{m/s^2}$) instead of $-a_{\min}$ ($9\,\mathrm{m/s^2}$,
   matching $\tfrac{1}{2} \cdot 9 \cdot (0.1)^2 = 0.045\,\mathrm{m} = 4.5\,\mathrm{cm}$). The
   repaired bound is proved in `firstStepPosDiff_le`.
3. **Single-point subtraction in $\mathcal{I}^{\mathbf{B}}$ (Section V-B, `arXiv:2405.08401v1`)**:
   The displayed antiderivative formula writes
   $\mathcal{I}^{\mathbf{B}}(\hat{t}, \hat{s}) = -W^{\mathbf{B}}(\hat{t}, \sigma(\hat{t},
   t_{\mathrm{now}})) + \sum_{s \in \hat{S}(t),\, s \le \hat{s}} W^{\mathbf{B}}(\hat{t}, s)$,
   subtracting a single weight evaluation $-W^{\mathbf{B}}(\hat{t}, \sigma(\hat{t},
   t_{\mathrm{now}}))$ rather than the prefix sum
   $\sum_{s \in \hat{S}(t),\, s \le \sigma(\hat{t}, t_{\mathrm{now}})} W^{\mathbf{B}}(\hat{t}, s)$.
   With single-point subtraction (`rawAntiderivB`), $|\mathcal{I}^{\mathbf{B}}(\hat{t},
   \sigma(\hat{t}, t_{\mathrm{now}}))|$ need not vanish when $a_{\mathrm{next}} = a_{\mathrm{prev}}$
   (`rawAntiderivB_counterexample`), whereas subtracting the prefix sum (`antiderivB`) yields
   exact discrete interval equivalence (`evalB_eq_sum_Ioc`).
4. **Strict operation-count comparison boundary (Section VI, `arXiv:2405.08401v1`)**:
   With `directSolverOps nA nT nS = nA * nT * nS` and
   `proposedTotalOps nA nT nS = 3 * (nT * nS) + nA * nT`, we have
   `proposedTotalOps ≤ directSolverOps` whenever `4 ≤ nA` and `4 ≤ nS`
   (`proposedTotalOps_le_directSolverOps`), with equality at `nA = nS = 4` (`16 = 16`) and strict
   inequality whenever `4 < nA ∨ 4 < nS` and `0 < nT` (`proposedTotalOps_lt_directSolverOps`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open MeasureTheory Set Filter
open scoped Topology

/-! ### Section V-A: Discretization Grids and Trajectory Envelopes -/

/-- Discrete prediction time grid `T_hat = { tNow + m * dtHat | m < nT }`. -/
noncomputable def timeGrid (tNow dtHat : ℝ) (nT : ℕ) : Finset ℝ :=
  (Finset.range nT).image (fun m : ℕ => tNow + (m : ℝ) * dtHat)

/-- Definitional unfolding of `timeGrid`. -/
theorem timeGrid_def (tNow dtHat : ℝ) (nT : ℕ) :
    timeGrid tNow dtHat nT = (Finset.range nT).image (fun m : ℕ => tNow + (m : ℝ) * dtHat) :=
  rfl

/-- Cardinality upper bound `(timeGrid tNow dtHat nT).card ≤ nT`. -/
theorem card_timeGrid_le (tNow dtHat : ℝ) (nT : ℕ) :
    (timeGrid tNow dtHat nT).card ≤ nT := by
  rw [timeGrid_def]
  exact Finset.card_image_le.trans (Finset.card_range nT).le

/-- Exact cardinality `(timeGrid tNow dtHat nT).card = nT` for nonzero time step `dtHat ≠ 0`. -/
theorem card_timeGrid_eq {tNow dtHat : ℝ} (hdt : dtHat ≠ 0) (nT : ℕ) :
    (timeGrid tNow dtHat nT).card = nT := by
  rw [timeGrid_def, Finset.card_image_of_injective _ fun m₁ m₂ hm => ?_, Finset.card_range]
  have hmul : (m₁ : ℝ) * dtHat = (m₂ : ℝ) * dtHat := add_left_cancel hm
  exact Nat.cast_injective (mul_right_cancel₀ hdt hmul)

/-- Discrete spatial grid `S_hat = { n * dsHat | n < nS }`. -/
noncomputable def spaceGrid (dsHat : ℝ) (nS : ℕ) : Finset ℝ :=
  (Finset.range nS).image (fun n : ℕ => (n : ℝ) * dsHat)

/-- Definitional unfolding of `spaceGrid`. -/
theorem spaceGrid_def (dsHat : ℝ) (nS : ℕ) :
    spaceGrid dsHat nS = (Finset.range nS).image (fun n : ℕ => (n : ℝ) * dsHat) :=
  rfl

/-- Cardinality upper bound `(spaceGrid dsHat nS).card ≤ nS`. -/
theorem card_spaceGrid_le (dsHat : ℝ) (nS : ℕ) :
    (spaceGrid dsHat nS).card ≤ nS := by
  rw [spaceGrid_def]
  exact Finset.card_image_le.trans (Finset.card_range nS).le

/-- Exact cardinality `(spaceGrid dsHat nS).card = nS` for nonzero spatial step `dsHat ≠ 0`. -/
theorem card_spaceGrid_eq {dsHat : ℝ} (hds : dsHat ≠ 0) (nS : ℕ) :
    (spaceGrid dsHat nS).card = nS := by
  rw [spaceGrid_def, Finset.card_image_of_injective _ fun n₁ n₂ hn => ?_, Finset.card_range]
  exact Nat.cast_injective (mul_right_cancel₀ hds hn)

/-- Active spatial grid `S_hat(t) = { s ∈ S_hat | sMin ≤ s ∧ s ≤ sMax }` at time `t`. -/
noncomputable def activeSpaceGrid (S_hat : Finset ℝ) (sMin sMax : ℝ) : Finset ℝ :=
  S_hat.filter (fun s => sMin ≤ s ∧ s ≤ sMax)

/-- Definitional unfolding of `activeSpaceGrid`. -/
theorem activeSpaceGrid_def (S_hat : Finset ℝ) (sMin sMax : ℝ) :
    activeSpaceGrid S_hat sMin sMax = S_hat.filter (fun s => sMin ≤ s ∧ s ≤ sMax) :=
  rfl

/-- Cardinality upper bound `(activeSpaceGrid S_hat sMin sMax).card ≤ S_hat.card`. -/
theorem card_activeSpaceGrid_le (S_hat : Finset ℝ) (sMin sMax : ℝ) :
    (activeSpaceGrid S_hat sMin sMax).card ≤ S_hat.card := by
  rw [activeSpaceGrid_def]
  exact Finset.card_filter_le S_hat _

/-- Discrete candidate deceleration grid `A_hat = { aMin + k * da | k < nA }`. -/
noncomputable def accelGrid (aMin da : ℝ) (nA : ℕ) : Finset ℝ :=
  (Finset.range nA).image (fun k : ℕ => aMin + (k : ℝ) * da)

/-- Definitional unfolding of `accelGrid`. -/
theorem accelGrid_def (aMin da : ℝ) (nA : ℕ) :
    accelGrid aMin da nA = (Finset.range nA).image (fun k : ℕ => aMin + (k : ℝ) * da) :=
  rfl

/-- Cardinality upper bound `(accelGrid aMin da nA).card ≤ nA`. -/
theorem card_accelGrid_le (aMin da : ℝ) (nA : ℕ) :
    (accelGrid aMin da nA).card ≤ nA := by
  rw [accelGrid_def]
  exact Finset.card_image_le.trans (Finset.card_range nA).le

/-- Exact cardinality `(accelGrid aMin da nA).card = nA` for nonzero step `da ≠ 0`. -/
theorem card_accelGrid_eq {aMin da : ℝ} (hda : da ≠ 0) (nA : ℕ) :
    (accelGrid aMin da nA).card = nA := by
  rw [accelGrid_def, Finset.card_image_of_injective _ fun k₁ k₂ hk => ?_, Finset.card_range]
  have hmul : (k₁ : ℝ) * da = (k₂ : ℝ) * da := add_left_cancel hk
  exact Nat.cast_injective (mul_right_cancel₀ hda hmul)

/-- Nonemptiness of `accelGrid aMin da nA` whenever `0 < nA`. -/
theorem accelGrid_nonempty (aMin da : ℝ) {nA : ℕ} (hn : 0 < nA) :
    (accelGrid aMin da nA).Nonempty := by
  rw [accelGrid_def]
  exact Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr hn.ne')

/-- Repaired lower trajectory envelope `σ_min(t)` using the strongest deceleration `aMin` and
failure instant `(aPrev - aMin) / κ` (for `tNow = 0` and `κ > 0`). -/
noncomputable def sigmaMinEnvelope (v₀ κ aPrev aMin t : ℝ) : ℝ :=
  stoppingTiming v₀ ((aPrev - aMin) / κ) aMin t

/-- Definitional unfolding of `sigmaMinEnvelope`. -/
theorem sigmaMinEnvelope_def (v₀ κ aPrev aMin t : ℝ) :
    sigmaMinEnvelope v₀ κ aPrev aMin t = stoppingTiming v₀ ((aPrev - aMin) / κ) aMin t :=
  rfl

/-- Repaired upper trajectory envelope `σ_max(t)` using the gentlest deceleration `aMax` and
failure instant `(aMax - aPrev) / κ` (for `tNow = 0` and `κ > 0`). -/
noncomputable def sigmaMaxEnvelope (v₀ κ aPrev aMax t : ℝ) : ℝ :=
  stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t

/-- Definitional unfolding of `sigmaMaxEnvelope`. -/
theorem sigmaMaxEnvelope_def (v₀ κ aPrev aMax t : ℝ) :
    sigmaMaxEnvelope v₀ κ aPrev aMax t = stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t :=
  rfl

/-- Literal lower envelope formula from the source display, evaluating at `aMax` and
`(aMax - aPrev) / κ`. -/
noncomputable def rawSigmaMinEnvelope (v₀ κ aPrev aMax t : ℝ) : ℝ :=
  stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t

/-- Definitional unfolding of `rawSigmaMinEnvelope`. -/
theorem rawSigmaMinEnvelope_def (v₀ κ aPrev aMax t : ℝ) :
    rawSigmaMinEnvelope v₀ κ aPrev aMax t = stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t :=
  rfl

/-- Literal upper envelope formula from the source display, evaluating at `aMin` and
`(aMin - aPrev) / κ`. -/
noncomputable def rawSigmaMaxEnvelope (v₀ κ aPrev aMin t : ℝ) : ℝ :=
  stoppingTiming v₀ ((aMin - aPrev) / κ) aMin t

/-- Definitional unfolding of `rawSigmaMaxEnvelope`. -/
theorem rawSigmaMaxEnvelope_def (v₀ κ aPrev aMin t : ℝ) :
    rawSigmaMaxEnvelope v₀ κ aPrev aMin t = stoppingTiming v₀ ((aMin - aPrev) / κ) aMin t :=
  rfl

/-- Monotonicity of `stoppingTiming v₀ tFail a t` with respect to failure time `tFail`: later
failure yields a greater or equal traveled arc length at every time `t` when `0 ≤ v₀` and
`a < 0`. -/
theorem stoppingTiming_mono_tFail {v₀ a tFail₁ tFail₂ : ℝ}
    (hv : 0 ≤ v₀) (ha : a < 0) (ht : tFail₁ ≤ tFail₂) (t : ℝ) :
    stoppingTiming v₀ tFail₁ a t ≤ stoppingTiming v₀ tFail₂ a t := by
  let tStop₁ := stoppingTime v₀ tFail₁ a
  let tStop₂ := stoppingTime v₀ tFail₂ a
  have htStop₁ : tStop₁ = tFail₁ - v₀ / a := rfl
  have htStop₂ : tStop₂ = tFail₂ - v₀ / a := rfl
  have hstopLe : tStop₁ ≤ tStop₂ := by linarith
  rcases le_total t tFail₂ with ht2 | ht2
  · rw [stoppingTiming_of_le ht2]
    rcases le_total t tFail₁ with ht1 | ht1
    · rw [stoppingTiming_of_le ht1]
    · rcases le_total t tStop₁ with hts1 | hts1
      · rw [stoppingTiming_of_between ht1 hts1]
        have hnonpos : a * (t - tFail₁) ^ 2 / 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _))
            (by norm_num)
        linarith
      · rw [stoppingTiming_of_stoppingTime_le hv ha hts1, stoppingDist_def]
        have hvt : v₀ * tStop₁ ≤ v₀ * t := mul_le_mul_of_nonneg_left hts1 hv
        have ha0 : a ≠ 0 := ha.ne
        have heq : v₀ * tStop₁ - (v₀ * tFail₁ - v₀ ^ 2 / (2 * a)) = -v₀ ^ 2 / (2 * a) := by
          rw [htStop₁]
          field_simp
          ring
        have hnonneg : 0 ≤ -v₀ ^ 2 / (2 * a) :=
          div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg v₀)) (by linarith)
        linarith
  · have ht1 : tFail₁ ≤ t := le_trans ht ht2
    rcases le_total t tStop₁ with hts1 | hts1
    · rw [stoppingTiming_of_between ht1 hts1, stoppingTiming_of_between ht2 (le_trans hts1 hstopLe)]
      have hsq : (t - tFail₂) ^ 2 ≤ (t - tFail₁) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr ht2) (by linarith) 2
      linarith [mul_le_mul_of_nonpos_left hsq ha.le]
    · have hdist1 : stoppingDist v₀ tFail₁ a ≤ stoppingTiming v₀ tFail₂ a tStop₁ := by
        rcases le_total tStop₁ tFail₂ with h12 | h12
        · rw [stoppingTiming_of_le h12, stoppingDist_def]
          have hvt : v₀ * tStop₁ ≤ v₀ * tFail₂ := mul_le_mul_of_nonneg_left h12 hv
          have ha0 : a ≠ 0 := ha.ne
          have heq : v₀ * tStop₁ - (v₀ * tFail₁ - v₀ ^ 2 / (2 * a)) = -v₀ ^ 2 / (2 * a) := by
            rw [htStop₁]
            field_simp
            ring
          have hnonneg : 0 ≤ -v₀ ^ 2 / (2 * a) :=
            div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg v₀)) (by linarith)
          linarith
        · rw [stoppingTiming_of_between h12 hstopLe]
          have ha0 : a ≠ 0 := ha.ne
          have heq : stoppingDist v₀ tFail₁ a =
              v₀ * tStop₁ + a * (tStop₁ - tFail₁) ^ 2 / 2 := by
            rw [stoppingDist_def, htStop₁]
            field_simp
            ring
          have hsq : (tStop₁ - tFail₂) ^ 2 ≤ (tStop₁ - tFail₁) ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.mpr h12) (by linarith) 2
          linarith [mul_le_mul_of_nonpos_left hsq ha.le]
      calc
        stoppingTiming v₀ tFail₁ a t = stoppingDist v₀ tFail₁ a :=
          stoppingTiming_of_stoppingTime_le hv ha hts1
        _ ≤ stoppingTiming v₀ tFail₂ a tStop₁ := hdist1
        _ ≤ stoppingTiming v₀ tFail₂ a t := monotone_stoppingTiming hv ha hts1

/-- Envelope ordering `sigmaMinEnvelope ≤ sigmaMaxEnvelope`: when `0 ≤ v₀`, `0 < κ`,
`aMin ≤ aMax < 0`, and `(aPrev - aMin) / κ ≤ (aMax - aPrev) / κ` (equivalently
`2 * aPrev ≤ aMin + aMax`), the lower trajectory envelope lies below the upper trajectory envelope
for all `t : ℝ`. -/
theorem sigmaMinEnvelope_le_sigmaMaxEnvelope
    {v₀ κ aPrev aMin aMax t : ℝ} (hv : 0 ≤ v₀) (hκ : 0 < κ)
    (haMin : aMin ≤ aPrev) (haMax : aPrev ≤ aMax) (haNeg : aMax < 0)
    (hMid : 2 * aPrev ≤ aMin + aMax) :
    sigmaMinEnvelope v₀ κ aPrev aMin t ≤ sigmaMaxEnvelope v₀ κ aPrev aMax t := by
  rw [sigmaMinEnvelope_def, sigmaMaxEnvelope_def]
  have haLe : aMin ≤ aMax := le_trans haMin haMax
  have haMinNeg : aMin < 0 := lt_of_le_of_lt haLe haNeg
  have htFail : (aPrev - aMin) / κ ≤ (aMax - aPrev) / κ :=
    div_le_div_of_nonneg_right (by linarith) hκ.le
  calc
    stoppingTiming v₀ ((aPrev - aMin) / κ) aMin t
        ≤ stoppingTiming v₀ ((aMax - aPrev) / κ) aMin t :=
      stoppingTiming_mono_tFail hv haMinNeg htFail t
    _ ≤ stoppingTiming v₀ ((aMax - aPrev) / κ) aMax t :=
      stoppingTiming_mono_accel hv (mem_Iio.mpr haMinNeg) (mem_Iio.mpr haNeg) haLe

/-- Counterexample showing that `sigmaMinEnvelope` can strictly exceed `sigmaMaxEnvelope` at
small times `t ∈ ((aMax - aPrev) / κ, (aPrev - aMin) / κ]` when `aMin + aMax < 2 * aPrev`
(e.g. `v₀ = 15`, `κ = 100`, `aMin = -9`, `aPrev = -2`, `aMax = -1`, `t = 0.05`). -/
theorem sigmaMinEnvelope_gt_sigmaMaxEnvelope_counterexample :
    sigmaMaxEnvelope 15 100 (-2) (-1) (1 / 20) <
      sigmaMinEnvelope 15 100 (-2) (-9) (1 / 20) := by
  rw [sigmaMinEnvelope_def, sigmaMaxEnvelope_def]
  have h1 : stoppingTiming 15 (((-2 : ℝ) - (-9)) / 100) (-9) (1 / 20) = 3 / 4 := by
    rw [stoppingTiming_of_le (by norm_num)]
    norm_num
  have h2 : stoppingTiming 15 (((-1 : ℝ) - (-2)) / 100) (-1) (1 / 20) = 7492 / 10000 := by
    have hstop : stoppingTime 15 (((-1 : ℝ) - (-2)) / 100) (-1) = 1501 / 100 := by
      rw [stoppingTime_def]
      norm_num
    rw [stoppingTiming_of_between (by norm_num) (by rw [hstop]; norm_num)]
    norm_num
  linarith

/-- Counterexample showing that the literal swapped formulas `rawSigmaMinEnvelope` and
`rawSigmaMaxEnvelope` invert the shortest and longest stopping trajectories on the reference
parameter range (`v₀ = 15`, `κ = 100`, `aMin = -9`, `aPrev = -9`, `aMax = -1`, `t = 10`). -/
theorem rawSigmaMaxEnvelope_lt_rawSigmaMinEnvelope_counterexample :
    rawSigmaMaxEnvelope 15 100 (-9) (-9) 10 <
      rawSigmaMinEnvelope 15 100 (-9) (-1) 10 := by
  rw [rawSigmaMaxEnvelope_def, rawSigmaMinEnvelope_def]
  have h1 : stoppingTiming 15 (((-9 : ℝ) - (-9)) / 100) (-9) 10 = 25 / 2 := by
    have hstop : stoppingTime 15 (((-9 : ℝ) - (-9)) / 100) (-9) = 5 / 3 := by
      rw [stoppingTime_def]
      norm_num
    rw [stoppingTiming_of_stoppingTime_le (by norm_num) (by norm_num) (by rw [hstop]; norm_num),
      stoppingDist_def]
    norm_num
  have h2 : stoppingTiming 15 (((-1 : ℝ) - (-9)) / 100) (-1) 10 = 150 - 9.92 ^ 2 / 2 := by
    have hstop : stoppingTime 15 (((-1 : ℝ) - (-9)) / 100) (-1) = 1508 / 100 := by
      rw [stoppingTime_def]
      norm_num
    rw [stoppingTiming_of_between (by norm_num) (by rw [hstop]; norm_num)]
    norm_num
  linarith

/-- True uniform trajectory enclosure: for any `tFail ∈ [tNow, tPlan]` and `aNext ∈ [aMin, aMax]`
with `0 ≤ v₀`, `aMin ≤ aPrev ≤ aMax < 0`, the trajectory family `familyTiming` is enclosed
between `stoppingTiming v₀ tNow aMin t` and `stoppingTiming v₀ tPlan aMax t`. -/
theorem familyTiming_mem_uniformEnvelope
    {v₀ tNow tPlan κ aPrev aMin aMax t tFail aNext : ℝ}
    (hv : 0 ≤ v₀) (haPrev : aPrev ∈ Icc aMin aMax) (haNeg : aMax < 0)
    (htFail : tFail ∈ Icc tNow tPlan) (haNext : aNext ∈ Icc aMin aMax) :
    familyTiming v₀ tNow κ aPrev aNext t tFail ∈
      Icc (stoppingTiming v₀ tNow aMin t) (stoppingTiming v₀ tPlan aMax t) := by
  set a := effectiveAccel tNow κ aPrev aNext tFail
  have haMem : a ∈ Icc (min aPrev aNext) (max aPrev aNext) :=
    effectiveAccel_mem_Icc tNow κ aPrev aNext tFail
  have haMinLe : aMin ≤ a := le_trans (le_min haPrev.1 haNext.1) haMem.1
  have haLeMax : a ≤ aMax := le_trans haMem.2 (max_le haPrev.2 haNext.2)
  have haMinNeg : aMin < 0 := lt_of_le_of_lt (le_trans haPrev.1 haPrev.2) haNeg
  have haLtZero : a < 0 := lt_of_le_of_lt haLeMax haNeg
  rw [familyTiming_def]
  constructor
  · calc
      stoppingTiming v₀ tNow aMin t ≤ stoppingTiming v₀ tFail aMin t :=
        stoppingTiming_mono_tFail hv haMinNeg htFail.1 t
      _ ≤ stoppingTiming v₀ tFail a t :=
        stoppingTiming_mono_accel hv (mem_Iio.mpr haMinNeg) (mem_Iio.mpr haLtZero) haMinLe
  · calc
      stoppingTiming v₀ tFail a t ≤ stoppingTiming v₀ tFail aMax t :=
        stoppingTiming_mono_accel hv (mem_Iio.mpr haLtZero) (mem_Iio.mpr haNeg) haLeMax
      _ ≤ stoppingTiming v₀ tPlan aMax t :=
        stoppingTiming_mono_tFail hv haNeg htFail.2 t

/-- First-step positional approximation bound over `t ∈ [tNow, tNow + dtHat]`: for any
deceleration `a ∈ [aMin, 0]`, the positional deviation from constant-speed motion `v₀ * t` is
nonnegative and bounded above by `(-aMin) * dtHat ^ 2 / 2`. -/
theorem firstStepPosDiff_le {v₀ tNow dtHat aMin a t : ℝ}
    (ht : t ∈ Icc tNow (tNow + dtHat)) (ha : a ∈ Icc aMin 0) :
    0 ≤ v₀ * t - (v₀ * t + a * (t - tNow) ^ 2 / 2) ∧
      v₀ * t - (v₀ * t + a * (t - tNow) ^ 2 / 2) ≤ (-aMin) * dtHat ^ 2 / 2 := by
  have heq : v₀ * t - (v₀ * t + a * (t - tNow) ^ 2 / 2) = (-a) * (t - tNow) ^ 2 / 2 := by ring
  rw [heq]
  have haNonneg : 0 ≤ -a := neg_nonneg.mpr ha.2
  have haLe : -a ≤ -aMin := neg_le_neg ha.1
  have htNonneg : 0 ≤ t - tNow := sub_nonneg.mpr ht.1
  have htLe : t - tNow ≤ dtHat := by linarith [ht.2]
  have hsq : (t - tNow) ^ 2 ≤ dtHat ^ 2 := pow_le_pow_left₀ htNonneg htLe 2
  constructor
  · exact div_nonneg (mul_nonneg haNonneg (sq_nonneg _)) (by norm_num)
  · have hmul : (-a) * (t - tNow) ^ 2 ≤ (-aMin) * dtHat ^ 2 :=
      mul_le_mul haLe hsq (sq_nonneg _) (le_trans haNonneg haLe)
    linarith

/-! ### Sections V-B and V-C: Precomputed Antiderivatives and Discrete Equivalence -/

/-- Cumulative spatial prefix sum `∑ s ∈ {s ∈ S_t | s ≤ sHat}, f s` over the active spatial grid
`S_t`. -/
noncomputable def prefixSum (S_t : Finset ℝ) (f : ℝ → ℝ) (sHat : ℝ) : ℝ :=
  ∑ s ∈ S_t.filter (fun s => s ≤ sHat), f s

/-- Definitional unfolding of `prefixSum`. -/
theorem prefixSum_def (S_t : Finset ℝ) (f : ℝ → ℝ) (sHat : ℝ) :
    prefixSum S_t f sHat = ∑ s ∈ S_t.filter (fun s => s ≤ sHat), f s :=
  rfl

/-- Difference of two prefix sums over `sLo ≤ sHi` equals the sum over the half-open interval
`(sLo, sHi]` intersected with `S_t`. -/
theorem prefixSum_sub_eq_sum_Ioc (S_t : Finset ℝ) (f : ℝ → ℝ) {sLo sHi : ℝ} (h : sLo ≤ sHi) :
    prefixSum S_t f sHi - prefixSum S_t f sLo =
      ∑ s ∈ S_t.filter (fun s => sLo < s ∧ s ≤ sHi), f s := by
  rw [prefixSum_def, prefixSum_def]
  have hDisj : Disjoint
      (S_t.filter (fun s => s ≤ sLo))
      (S_t.filter (fun s => sLo < s ∧ s ≤ sHi)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hle : s ≤ sLo := (Finset.mem_filter.mp hs1).2
    have hlt : sLo < s := (Finset.mem_filter.mp hs2).2.1
    linarith
  have hUnion :
      S_t.filter (fun s => s ≤ sLo) ∪ S_t.filter (fun s => sLo < s ∧ s ≤ sHi) =
        S_t.filter (fun s => s ≤ sHi) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hs, h1⟩ | ⟨hs, _, h2⟩)
      · exact ⟨hs, le_trans h1 h⟩
      · exact ⟨hs, h2⟩
    · rintro ⟨hs, h2⟩
      rcases le_or_gt s sLo with h1 | h1
      · exact Or.inl ⟨hs, h1⟩
      · exact Or.inr ⟨hs, h1, h2⟩
  have hSum :
      (∑ s ∈ S_t.filter (fun s => s ≤ sHi), f s) =
        (∑ s ∈ S_t.filter (fun s => s ≤ sLo), f s) +
          ∑ s ∈ S_t.filter (fun s => sLo < s ∧ s ≤ sHi), f s := by
    rw [← hUnion, Finset.sum_union hDisj]
  linarith

/-- Absolute difference of two prefix sums of a nonnegative weight function `f` on `S_t` equals
the sum over the unordered open-closed interval `(min s₀ s₁, max s₀ s₁]` intersected with `S_t`.
-/
theorem abs_prefixSum_sub_eq_sum_Ioc (S_t : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ s ∈ S_t, 0 ≤ f s) (s₀ s₁ : ℝ) :
    |prefixSum S_t f s₁ - prefixSum S_t f s₀| =
      ∑ s ∈ S_t.filter (fun s => min s₀ s₁ < s ∧ s ≤ max s₀ s₁), f s := by
  rcases le_total s₀ s₁ with h | h
  · rw [min_eq_left h, max_eq_right h, prefixSum_sub_eq_sum_Ioc S_t f h]
    exact abs_of_nonneg (Finset.sum_nonneg fun s hs => hf s (Finset.mem_filter.mp hs).1)
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm, prefixSum_sub_eq_sum_Ioc S_t f h]
    exact abs_of_nonneg (Finset.sum_nonneg fun s hs => hf s (Finset.mem_filter.mp hs).1)

/-- Precomputed transition-region weight `W^B(t, s) = W(t, s) * dTauB(t, s)`. -/
noncomputable def weightB (W dTauB : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  W t s * dTauB t s

/-- Definitional unfolding of `weightB`. -/
theorem weightB_def (W dTauB : ℝ → ℝ → ℝ) (t s : ℝ) :
    weightB W dTauB t s = W t s * dTauB t s :=
  rfl

/-- Candidate-invariant decelerating post-transition weight
`W^{C_▶}(t, s) = W(t, s) / √(2 * v₀ * t - 2 * s)`. -/
noncomputable def weightCPlay (W : ℝ → ℝ → ℝ) (v₀ t s : ℝ) : ℝ :=
  W t s / √(2 * v₀ * t - 2 * s)

/-- Definitional unfolding of `weightCPlay`. -/
theorem weightCPlay_def (W : ℝ → ℝ → ℝ) (v₀ t s : ℝ) :
    weightCPlay W v₀ t s = W t s / √(2 * v₀ * t - 2 * s) :=
  rfl

/-- Candidate-invariant stopped post-transition weight `W^{C_■}(t, s) = W(t, s)`. -/
noncomputable def weightCStop (W : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  W t s

/-- Definitional unfolding of `weightCStop`. -/
theorem weightCStop_def (W : ℝ → ℝ → ℝ) (t s : ℝ) :
    weightCStop W t s = W t s :=
  rfl

/-- Repaired precomputed antiderivative `I^B(t, sHat)` relative to the initial trajectory position
`sNow`, defined as the difference of prefix sums `prefixSum S_t wB sHat - prefixSum S_t wB sNow`.
-/
noncomputable def antiderivB (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sHat : ℝ) : ℝ :=
  prefixSum S_t (weightB W dTauB t) sHat - prefixSum S_t (weightB W dTauB t) sNow

/-- Definitional unfolding of `antiderivB`. -/
theorem antiderivB_def (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sHat : ℝ) :
    antiderivB S_t W dTauB t sNow sHat =
      prefixSum S_t (weightB W dTauB t) sHat - prefixSum S_t (weightB W dTauB t) sNow :=
  rfl

/-- Literal antiderivative formula from the source display, subtracting only the single point
evaluation `weightB W dTauB t sNow` instead of the cumulative prefix sum up to `sNow`. -/
noncomputable def rawAntiderivB (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sHat : ℝ) : ℝ :=
  -weightB W dTauB t sNow + prefixSum S_t (weightB W dTauB t) sHat

/-- Definitional unfolding of `rawAntiderivB`. -/
theorem rawAntiderivB_def (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sHat : ℝ) :
    rawAntiderivB S_t W dTauB t sNow sHat =
      -weightB W dTauB t sNow + prefixSum S_t (weightB W dTauB t) sHat :=
  rfl

/-- Counterexample showing that the literal single-point subtraction `rawAntiderivB` fails to vanish
when `sHat = sNow` if there is a grid point `s < sNow` with positive weight (`S_t = {0, 1}`,
`sNow = 1`, `W = 1`, `dTauB = 1`), whereas `antiderivB` vanishes identically at `sHat = sNow`. -/
theorem rawAntiderivB_counterexample :
    let S_t : Finset ℝ := {0, 1}
    let W : ℝ → ℝ → ℝ := fun _ _ => 1
    let dTauB : ℝ → ℝ → ℝ := fun _ _ => 1
    rawAntiderivB S_t W dTauB 1 1 1 ≠ 0 ∧ antiderivB S_t W dTauB 1 1 1 = 0 := by
  intro S_t W dTauB
  constructor
  · rw [rawAntiderivB_def, prefixSum_def]
    have hfilt : S_t.filter (fun s : ℝ => s ≤ 1) = {0, 1} := by
      ext s
      simp only [S_t, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro (rfl | rfl) <;> exact ⟨by simp, by norm_num⟩
    rw [hfilt]
    dsimp only [W, dTauB]
    simp [weightB_def]
    norm_num
  · rw [antiderivB_def, sub_self]

/-- Precomputed prefix-sum table `I^{C_▶}(t, sHat)` for the decelerating post-transition regime. -/
noncomputable def antiderivCPlay (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ t sHat : ℝ) : ℝ :=
  prefixSum S_t (weightCPlay W v₀ t) sHat

/-- Definitional unfolding of `antiderivCPlay`. -/
theorem antiderivCPlay_def (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ t sHat : ℝ) :
    antiderivCPlay S_t W v₀ t sHat = prefixSum S_t (weightCPlay W v₀ t) sHat :=
  rfl

/-- Precomputed prefix-sum table `I^{C_■}(t, sHat)` for the stopped post-transition regime. -/
noncomputable def antiderivCStop (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (t sHat : ℝ) : ℝ :=
  prefixSum S_t (weightCStop W t) sHat

/-- Definitional unfolding of `antiderivCStop`. -/
theorem antiderivCStop_def (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (t sHat : ℝ) :
    antiderivCStop S_t W t sHat = prefixSum S_t (weightCStop W t) sHat :=
  rfl

/-- Discrete `B`-region candidate evaluator `P^B(t, aNext) = |I^B(t, sValve)|`. -/
noncomputable def evalB (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sValve : ℝ) : ℝ :=
  |antiderivB S_t W dTauB t sNow sValve|

/-- Definitional unfolding of `evalB`. -/
theorem evalB_def (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sValve : ℝ) :
    evalB S_t W dTauB t sNow sValve = |antiderivB S_t W dTauB t sNow sValve| :=
  rfl

/-- Discrete `C_▶`-regime candidate evaluator over `[sLo, sHi]` using the precomputed table
`antiderivCPlay`. -/
noncomputable def evalCPlay (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ aNext t sLo sHi : ℝ) : ℝ :=
  (1 / √(-aNext)) * (antiderivCPlay S_t W v₀ t sHi - antiderivCPlay S_t W v₀ t sLo)

/-- Definitional unfolding of `evalCPlay`. -/
theorem evalCPlay_def (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ aNext t sLo sHi : ℝ) :
    evalCPlay S_t W v₀ aNext t sLo sHi =
      (1 / √(-aNext)) * (antiderivCPlay S_t W v₀ t sHi - antiderivCPlay S_t W v₀ t sLo) :=
  rfl

/-- Discrete `C_■`-regime candidate evaluator over `[sLo, sHi]` using the precomputed table
`antiderivCStop`. -/
noncomputable def evalCStop (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ t sLo sHi : ℝ) : ℝ :=
  (1 / v₀) * (antiderivCStop S_t W t sHi - antiderivCStop S_t W t sLo)

/-- Definitional unfolding of `evalCStop`. -/
theorem evalCStop_def (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ t sLo sHi : ℝ) :
    evalCStop S_t W v₀ t sLo sHi =
      (1 / v₀) * (antiderivCStop S_t W t sHi - antiderivCStop S_t W t sLo) :=
  rfl

/-- Unified discrete `C`-region candidate evaluator over `[sValve, sPlan]`, handling pure `C_▶`
(`sStop ≤ sValve`), pure `C_■` (`sPlan ≤ sStop`), and intervals crossing the stopping boundary
`sStop = v₀ * t + v₀ ^ 2 / (2 * aNext)` by splitting at `sStop`. -/
noncomputable def evalCSplit
    (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ aNext t sValve sPlan : ℝ) : ℝ :=
  if v₀ * t + v₀ ^ 2 / (2 * aNext) ≤ sValve then
    evalCPlay S_t W v₀ aNext t sValve sPlan
  else if sPlan ≤ v₀ * t + v₀ ^ 2 / (2 * aNext) then
    evalCStop S_t W v₀ t sValve sPlan
  else
    evalCStop S_t W v₀ t sValve (v₀ * t + v₀ ^ 2 / (2 * aNext)) +
      evalCPlay S_t W v₀ aNext t (v₀ * t + v₀ ^ 2 / (2 * aNext)) sPlan

/-- Definitional unfolding of `evalCSplit`. -/
theorem evalCSplit_def (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ aNext t sValve sPlan : ℝ) :
    evalCSplit S_t W v₀ aNext t sValve sPlan =
      if v₀ * t + v₀ ^ 2 / (2 * aNext) ≤ sValve then
        evalCPlay S_t W v₀ aNext t sValve sPlan
      else if sPlan ≤ v₀ * t + v₀ ^ 2 / (2 * aNext) then
        evalCStop S_t W v₀ t sValve sPlan
      else
        evalCStop S_t W v₀ t sValve (v₀ * t + v₀ ^ 2 / (2 * aNext)) +
          evalCPlay S_t W v₀ aNext t (v₀ * t + v₀ ^ 2 / (2 * aNext)) sPlan :=
  rfl

/-- Total discrete candidate cost accumulated over time grid `T_hat` for a candidate target
deceleration `aNext`. -/
noncomputable def evalCandidateTotal
    (T_hat : Finset ℝ) (S_of_t : ℝ → Finset ℝ) (W dTauB : ℝ → ℝ → ℝ)
    (tNow tPlan κ v₀ aPrev aNext : ℝ) : ℝ :=
  ∑ t ∈ T_hat,
    (evalB (S_of_t t) W dTauB t
        (familyTiming v₀ tNow κ aPrev aNext t tNow)
        (familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext)) +
      evalCSplit (S_of_t t) W v₀ aNext t
        (familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext))
        (familyTiming v₀ tNow κ aPrev aNext t tPlan))

/-- Definitional unfolding of `evalCandidateTotal`. -/
theorem evalCandidateTotal_def
    (T_hat : Finset ℝ) (S_of_t : ℝ → Finset ℝ) (W dTauB : ℝ → ℝ → ℝ)
    (tNow tPlan κ v₀ aPrev aNext : ℝ) :
    evalCandidateTotal T_hat S_of_t W dTauB tNow tPlan κ v₀ aPrev aNext =
      ∑ t ∈ T_hat,
        (evalB (S_of_t t) W dTauB t
            (familyTiming v₀ tNow κ aPrev aNext t tNow)
            (familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext)) +
          evalCSplit (S_of_t t) W v₀ aNext t
            (familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext))
            (familyTiming v₀ tNow κ aPrev aNext t tPlan)) :=
  rfl

/-- Discrete equivalence on region `B`: for nonnegative weights `weightB W dTauB t` on `S_t`,
evaluating `evalB` via precomputed prefix sums equals summing `weightB W dTauB t s` over all
grid points `s ∈ S_t` strictly between `min sNow sValve` and `max sNow sValve`. -/
theorem evalB_eq_sum_Ioc
    (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sValve : ℝ)
    (hNonneg : ∀ s ∈ S_t, 0 ≤ weightB W dTauB t s) :
    evalB S_t W dTauB t sNow sValve =
      ∑ s ∈ S_t.filter (fun s => min sNow sValve < s ∧ s ≤ max sNow sValve),
        weightB W dTauB t s := by
  rw [evalB_def, antiderivB_def]
  exact abs_prefixSum_sub_eq_sum_Ioc S_t (weightB W dTauB t) hNonneg sNow sValve

/-- Discrete equivalence on region `B` for nonpositive weights (`κSigned < 0` stronger-braking
transitions): evaluating `evalB` via precomputed prefix sums equals summing `|weightB W dTauB t s|`
over all grid points `s ∈ S_t` strictly between `min sNow sValve` and `max sNow sValve`. -/
theorem evalB_eq_sum_Ioc_of_nonpos
    (S_t : Finset ℝ) (W dTauB : ℝ → ℝ → ℝ) (t sNow sValve : ℝ)
    (hNonpos : ∀ s ∈ S_t, weightB W dTauB t s ≤ 0) :
    evalB S_t W dTauB t sNow sValve =
      ∑ s ∈ S_t.filter (fun s => min sNow sValve < s ∧ s ≤ max sNow sValve),
        |weightB W dTauB t s| := by
  rw [evalB_def, antiderivB_def]
  have hneg : prefixSum S_t (weightB W dTauB t) sValve -
      prefixSum S_t (weightB W dTauB t) sNow =
      -(prefixSum S_t (fun s => -weightB W dTauB t s) sValve -
        prefixSum S_t (fun s => -weightB W dTauB t s) sNow) := by
    simp only [prefixSum_def, Finset.sum_neg_distrib]; ring
  rw [hneg, abs_neg,
    abs_prefixSum_sub_eq_sum_Ioc S_t (fun s => -weightB W dTauB t s)
      (fun s hs => neg_nonneg.mpr (hNonpos s hs)) sNow sValve]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [abs_of_nonpos (hNonpos s (Finset.mem_filter.mp hs).1)]

/-- Discrete equivalence on regime `C_▶`: when `[sLo, sHi]` lies above the stopping threshold
`v₀ * t + v₀ ^ 2 / (2 * aNext)`, `evalCPlay` equals the discrete weighted sum of
`W t s * derivTauC v₀ aNext t s` over `s ∈ S_t` with `sLo < s ≤ sHi`. -/
theorem evalCPlay_eq_sum_Ioc
    (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) {v₀ aNext t sLo sHi : ℝ}
    (hs : sLo ≤ sHi) (hPlay : v₀ * t + v₀ ^ 2 / (2 * aNext) ≤ sLo) :
    evalCPlay S_t W v₀ aNext t sLo sHi =
      ∑ s ∈ S_t.filter (fun s => sLo < s ∧ s ≤ sHi),
        W t s * derivTauC v₀ aNext t s := by
  rw [evalCPlay_def, antiderivCPlay_def, antiderivCPlay_def,
    prefixSum_sub_eq_sum_Ioc S_t (weightCPlay W v₀ t) hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hsMem => ?_
  have hsLo : sLo < s := (Finset.mem_filter.mp hsMem).2.1
  have hStopLt : v₀ * t + v₀ ^ 2 / (2 * aNext) < s := lt_of_le_of_lt hPlay hsLo
  rw [weightCPlay_def, derivTauC_def]
  split_ifs
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Discrete equivalence on regime `C_■`: when `[sLo, sHi]` lies at or below the stopping
threshold `v₀ * t + v₀ ^ 2 / (2 * aNext)`, `evalCStop` equals the discrete weighted sum of
`W t s * derivTauC v₀ aNext t s` over `s ∈ S_t` with `sLo < s ≤ sHi`. -/
theorem evalCStop_eq_sum_Ioc
    (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) {v₀ aNext t sLo sHi : ℝ}
    (hs : sLo ≤ sHi) (hStop : sHi ≤ v₀ * t + v₀ ^ 2 / (2 * aNext)) :
    evalCStop S_t W v₀ t sLo sHi =
      ∑ s ∈ S_t.filter (fun s => sLo < s ∧ s ≤ sHi),
        W t s * derivTauC v₀ aNext t s := by
  rw [evalCStop_def, antiderivCStop_def, antiderivCStop_def,
    prefixSum_sub_eq_sum_Ioc S_t (weightCStop W t) hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hsMem => ?_
  have hsHi : s ≤ sHi := (Finset.mem_filter.mp hsMem).2.2
  have hLeStop : s ≤ v₀ * t + v₀ ^ 2 / (2 * aNext) := le_trans hsHi hStop
  rw [weightCStop_def, derivTauC_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hLeStop)
  · ring

/-- Unified discrete equivalence on region `C`: for any `sValve ≤ sPlan`, `evalCSplit` equals
`∑ s ∈ S_t.filter (fun s => sValve < s ∧ s ≤ sPlan), W t s * derivTauC v₀ aNext t s` across all
regimes (`C_▶`, `C_■`, and intervals crossing `v₀ * t + v₀ ^ 2 / (2 * aNext)`). -/
theorem evalCSplit_eq_sum_Ioc
    (S_t : Finset ℝ) (W : ℝ → ℝ → ℝ) (v₀ aNext t : ℝ) {sValve sPlan : ℝ}
    (hs : sValve ≤ sPlan) :
    evalCSplit S_t W v₀ aNext t sValve sPlan =
      ∑ s ∈ S_t.filter (fun s => sValve < s ∧ s ≤ sPlan),
        W t s * derivTauC v₀ aNext t s := by
  rw [evalCSplit_def]
  split_ifs with h1 h2
  · exact evalCPlay_eq_sum_Ioc S_t W hs h1
  · exact evalCStop_eq_sum_Ioc S_t W hs h2
  · set sStop := v₀ * t + v₀ ^ 2 / (2 * aNext)
    have hLt1 : sValve < sStop := lt_of_not_ge h1
    have hLt2 : sStop < sPlan := lt_of_not_ge h2
    rw [evalCStop_eq_sum_Ioc S_t W hLt1.le le_rfl,
      evalCPlay_eq_sum_Ioc S_t W hLt2.le le_rfl]
    have hDisj : Disjoint
        (S_t.filter (fun s => sValve < s ∧ s ≤ sStop))
        (S_t.filter (fun s => sStop < s ∧ s ≤ sPlan)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hle : s ≤ sStop := (Finset.mem_filter.mp hs1).2.2
      have hlt : sStop < s := (Finset.mem_filter.mp hs2).2.1
      linarith
    have hUnion :
        S_t.filter (fun s => sValve < s ∧ s ≤ sStop) ∪
            S_t.filter (fun s => sStop < s ∧ s ≤ sPlan) =
          S_t.filter (fun s => sValve < s ∧ s ≤ sPlan) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hsMem, hA, hB⟩ | ⟨hsMem, hA, hB⟩)
        · exact ⟨hsMem, hA, le_trans hB hLt2.le⟩
        · exact ⟨hsMem, lt_trans hLt1 hA, hB⟩
      · rintro ⟨hsMem, hA, hB⟩
        rcases le_or_gt s sStop with hC | hC
        · exact Or.inl ⟨hsMem, hA, hC⟩
        · exact Or.inr ⟨hsMem, hC, hB⟩
    rw [← Finset.sum_union hDisj, hUnion]

/-- Total discrete equivalence across the prediction grid `T_hat`: under physical ordering
hypotheses (`0 ≤ v₀`, `0 < κ`, `aNext < 0`, `valveTransitionTime tNow κ aPrev aNext ≤ tPlan`, and
nonnegative `B`-weights), `evalCandidateTotal` equals the sum over `t ∈ T_hat` of the discrete
`B`-region and `C`-region weighted sums. -/
theorem evalCandidateTotal_eq_sum
    (T_hat : Finset ℝ) (S_of_t : ℝ → Finset ℝ) (W dTauB : ℝ → ℝ → ℝ)
    {tNow tPlan κ v₀ aPrev aNext : ℝ}
    (hv : 0 ≤ v₀) (hκ : 0 < κ) (haNext : aNext < 0)
    (htValve : valveTransitionTime tNow κ aPrev aNext ≤ tPlan)
    (hNonneg : ∀ t ∈ T_hat, ∀ s ∈ S_of_t t, 0 ≤ weightB W dTauB t s) :
    evalCandidateTotal T_hat S_of_t W dTauB tNow tPlan κ v₀ aPrev aNext =
      ∑ t ∈ T_hat,
        ((∑ s ∈ (S_of_t t).filter (fun s =>
            min (familyTiming v₀ tNow κ aPrev aNext t tNow)
              (familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext)) < s ∧
            s ≤ max (familyTiming v₀ tNow κ aPrev aNext t tNow)
              (familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext))),
          weightB W dTauB t s) +
        (∑ s ∈ (S_of_t t).filter (fun s =>
            familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext) < s ∧
            s ≤ familyTiming v₀ tNow κ aPrev aNext t tPlan),
          W t s * derivTauC v₀ aNext t s)) := by
  rw [evalCandidateTotal_def]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hsLe :
      familyTiming v₀ tNow κ aPrev aNext t (valveTransitionTime tNow κ aPrev aNext) ≤
        familyTiming v₀ tNow κ aPrev aNext t tPlan := by
    rw [familyTiming_eq_sigmaC hκ le_rfl, familyTiming_eq_sigmaC hκ htValve, sigmaC_def, sigmaC_def]
    exact stoppingTiming_mono_tFail hv haNext htValve t
  rw [evalB_eq_sum_Ioc (S_of_t t) W dTauB t _ _ (hNonneg t ht),
    evalCSplit_eq_sum_Ioc (S_of_t t) W v₀ aNext t hsLe]

/-- Existence of a global minimizer on any nonempty finite candidate set `A_hat : Finset ℝ` for
`evalCandidateTotal`. -/
theorem exists_minOn_accelGrid
    (T_hat : Finset ℝ) (S_of_t : ℝ → Finset ℝ) (W dTauB : ℝ → ℝ → ℝ)
    (tNow tPlan κ v₀ aPrev : ℝ) {A_hat : Finset ℝ} (hA : A_hat.Nonempty) :
    ∃ aStar ∈ (A_hat : Set ℝ),
      IsMinOn (evalCandidateTotal T_hat S_of_t W dTauB tNow tPlan κ v₀ aPrev)
        (A_hat : Set ℝ) aStar := by
  obtain ⟨aStar, haStar, hMin⟩ :=
    Finset.exists_min_image A_hat (evalCandidateTotal T_hat S_of_t W dTauB tNow tPlan κ v₀ aPrev) hA
  exact ⟨aStar, Finset.mem_coe.mpr haStar,
    isMinOn_iff.mpr fun aNext haNext => hMin aNext (Finset.mem_coe.mp haNext)⟩

/-! ### Section VI: Algorithmic Complexity and Speedup -/

/-- Worst-case operation count `nA * nT * nTFail` of the direct exhaustive solver. -/
def directSolverOps (nA nT nTFail : ℕ) : ℕ :=
  nA * nT * nTFail

/-- Definitional unfolding of `directSolverOps`. -/
theorem directSolverOps_def (nA nT nTFail : ℕ) :
    directSolverOps nA nT nTFail = nA * nT * nTFail :=
  rfl

/-- Precomputation operation count `3 * (nT * nS)` for building the three antiderivative tables
`I^B`, `I^{C_▶}`, and `I^{C_■}`. -/
def proposedPrecomputeOps (nT nS : ℕ) : ℕ :=
  3 * (nT * nS)

/-- Definitional unfolding of `proposedPrecomputeOps`. -/
theorem proposedPrecomputeOps_def (nT nS : ℕ) :
    proposedPrecomputeOps nT nS = 3 * (nT * nS) :=
  rfl

/-- Candidate-evaluation operation count `nA * nT` of the proposed solver using table lookups. -/
def proposedEvalOps (nA nT : ℕ) : ℕ :=
  nA * nT

/-- Definitional unfolding of `proposedEvalOps`. -/
theorem proposedEvalOps_def (nA nT : ℕ) :
    proposedEvalOps nA nT = nA * nT :=
  rfl

/-- Total operation count `proposedPrecomputeOps nT nS + proposedEvalOps nA nT` of the proposed
solver. -/
def proposedTotalOps (nA nT nS : ℕ) : ℕ :=
  proposedPrecomputeOps nT nS + proposedEvalOps nA nT

/-- Definitional unfolding of `proposedTotalOps`. -/
theorem proposedTotalOps_def (nA nT nS : ℕ) :
    proposedTotalOps nA nT nS = proposedPrecomputeOps nT nS + proposedEvalOps nA nT :=
  rfl

/-- Auxiliary space requirement `3 * (nT * nS)` cells for storing the three precomputed
antiderivative tables. -/
def proposedSpaceCells (nT nS : ℕ) : ℕ :=
  3 * (nT * nS)

/-- Definitional unfolding of `proposedSpaceCells`. -/
theorem proposedSpaceCells_def (nT nS : ℕ) :
    proposedSpaceCells nT nS = 3 * (nT * nS) :=
  rfl

/-- Monotonicity of `directSolverOps` in the failure-time grid cardinality `nTFail`. -/
theorem directSolverOps_le_of_tFail_le {nA nT nTFail₁ nTFail₂ : ℕ}
    (h : nTFail₁ ≤ nTFail₂) :
    directSolverOps nA nT nTFail₁ ≤ directSolverOps nA nT nTFail₂ := by
  rw [directSolverOps_def, directSolverOps_def]
  exact Nat.mul_le_mul_left _ h

/-- Asymptotic time complexity `O(nA * nT * nS)` of the direct solver on `ℕ × ℕ × ℕ` along
`Filter.atTop` whenever the failure-time grid size `nTFail` is eventually bounded by `nS`. -/
theorem directSolverOps_isBigO (nTFail : ℕ × ℕ × ℕ → ℕ)
    (h : ∀ᶠ p : ℕ × ℕ × ℕ in atTop, nTFail p ≤ p.2.2) :
    (fun p : ℕ × ℕ × ℕ => (directSolverOps p.1 p.2.1 (nTFail p) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ => (p.1 * p.2.1 * p.2.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [h] with p hp
  have hle : directSolverOps p.1 p.2.1 (nTFail p) ≤ p.1 * p.2.1 * p.2.2 := by
    simpa [directSolverOps_def] using directSolverOps_le_of_tFail_le (nA := p.1) (nT := p.2.1) hp
  have hleR : (directSolverOps p.1 p.2.1 (nTFail p) : ℝ) ≤ (p.1 * p.2.1 * p.2.2 : ℝ) := by
    exact_mod_cast hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  exact hleR

/-- Asymptotic time complexity `O(nS * nT + nA * nT)` of the proposed precomputation-plus-lookup
solver on `ℕ × ℕ × ℕ` along `Filter.atTop`. -/
theorem proposedTotalOps_isBigO :
    (fun p : ℕ × ℕ × ℕ => (proposedTotalOps p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ × ℕ => (p.2.2 * p.2.1 + p.1 * p.2.1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [proposedTotalOps_def, proposedPrecomputeOps_def, proposedEvalOps_def]
  push_cast
  nlinarith

/-- Asymptotic auxiliary space complexity `O(nS * nT)` of the proposed solver on `ℕ × ℕ` along
`Filter.atTop`. -/
theorem proposedSpaceCells_isBigO :
    (fun p : ℕ × ℕ => (proposedSpaceCells p.1 p.2 : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ => (p.2 * p.1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [proposedSpaceCells_def]
  push_cast
  linarith

/-- Non-strict operation-count dominance `proposedTotalOps nA nT nS ≤ directSolverOps nA nT nS`
for all `4 ≤ nA` and `4 ≤ nS` (with equality at `nA = nS = 4`). -/
theorem proposedTotalOps_le_directSolverOps {nA nT nS : ℕ} (ha : 4 ≤ nA) (hs : 4 ≤ nS) :
    proposedTotalOps nA nT nS ≤ directSolverOps nA nT nS := by
  rw [proposedTotalOps_def, proposedPrecomputeOps_def, proposedEvalOps_def, directSolverOps_def]
  have hbase : 3 * nS + nA ≤ nA * nS := by nlinarith
  have hmul : nT * (3 * nS + nA) ≤ nT * (nA * nS) := Nat.mul_le_mul_left nT hbase
  calc
    3 * (nT * nS) + nA * nT = nT * (3 * nS + nA) := by ring
    _ ≤ nT * (nA * nS) := hmul
    _ = nA * nT * nS := by ring

/-- Strict operation-count improvement `proposedTotalOps nA nT nS < directSolverOps nA nT nS`
whenever `0 < nT`, `4 ≤ nA`, `4 ≤ nS`, and `(nA, nS) ≠ (4, 4)` (`4 < nA ∨ 4 < nS`). -/
theorem proposedTotalOps_lt_directSolverOps {nA nT nS : ℕ}
    (ht : 0 < nT) (ha : 4 ≤ nA) (hs : 4 ≤ nS) (hne : 4 < nA ∨ 4 < nS) :
    proposedTotalOps nA nT nS < directSolverOps nA nT nS := by
  rw [proposedTotalOps_def, proposedPrecomputeOps_def, proposedEvalOps_def, directSolverOps_def]
  have hbase : 3 * nS + nA < nA * nS := by
    rcases hne with haGt | hsGt <;> nlinarith
  have hmul : nT * (3 * nS + nA) < nT * (nA * nS) := Nat.mul_lt_mul_of_pos_left hbase ht
  calc
    3 * (nT * nS) + nA * nT = nT * (3 * nS + nA) := by ring
    _ < nT * (nA * nS) := hmul
    _ = nA * nT * nS := by ring

/-- Quantitative speedup bound: for all `nA, nT, nS : ℕ`,
`proposedTotalOps nA nT nS * min nA nS ≤ 4 * directSolverOps nA nT nS`. -/
theorem proposedTotalOps_speedup_factor (nA nT nS : ℕ) :
    proposedTotalOps nA nT nS * min nA nS ≤ 4 * directSolverOps nA nT nS := by
  rw [proposedTotalOps_def, proposedPrecomputeOps_def, proposedEvalOps_def, directSolverOps_def]
  have hmA : min nA nS ≤ nA := min_le_left nA nS
  have hmS : min nA nS ≤ nS := min_le_right nA nS
  have h1 : 3 * (nT * nS) * min nA nS ≤ 3 * (nT * nS) * nA := Nat.mul_le_mul_left _ hmA
  have h2 : nA * nT * min nA nS ≤ nA * nT * nS := Nat.mul_le_mul_left _ hmS
  calc
    (3 * (nT * nS) + nA * nT) * min nA nS
        = 3 * (nT * nS) * min nA nS + nA * nT * min nA nS := Nat.add_mul _ _ _
    _ ≤ 3 * (nT * nS) * nA + nA * nT * nS := Nat.add_le_add h1 h2
    _ = 4 * (nA * nT * nS) := by ring

/-- Benchmark non-vacuity check on the reference scenario (`v₀ = 15 m/s`, `aPrev = -2.2 m/s²`,
`aMin = -9 m/s²`, `aMax = -1 m/s²`, `κ = 100 m/s³`, `tNow = 0 s`, `dtHat = 0.1 s`, `tPlan = 0.25 s`,
`nT = 101`, `nS = 200`, `nA = 81`): verifies grid cardinalities, the `4.5 cm = 0.045 m` first-step
positional bound, discrete equivalence on `C`, global minimizer existence on `accelGrid`, strict
operation-count reduction (`68781 < 1636200`), and the speedup factor bound. -/
theorem benchmark_discretization_and_complexity :
    let T_hat := timeGrid 0 0.1 101
    let S_hat := spaceGrid 0.5 200
    let A_hat := accelGrid (-9) 0.1 81
    let W : ℝ → ℝ → ℝ := fun t s => t + s
    let dTauB : ℝ → ℝ → ℝ := fun _ _ => 1
    T_hat.card = 101 ∧
      S_hat.card = 200 ∧
      A_hat.card = 81 ∧
      (∀ t ∈ Icc (0 : ℝ) (0 + 0.1), ∀ a ∈ Icc (-9 : ℝ) 0,
        0 ≤ (15 : ℝ) * t - ((15 : ℝ) * t + a * (t - 0) ^ 2 / 2) ∧
          (15 : ℝ) * t - ((15 : ℝ) * t + a * (t - 0) ^ 2 / 2) ≤ 0.045) ∧
      (∃ aStar ∈ (A_hat : Set ℝ),
        IsMinOn (evalCandidateTotal T_hat (fun t => activeSpaceGrid S_hat 0 (15 * t))
          W dTauB 0 0.25 100 15 (-2.2)) (A_hat : Set ℝ) aStar) ∧
      proposedTotalOps 81 101 200 < directSolverOps 81 101 200 ∧
      proposedTotalOps 81 101 200 * min 81 200 ≤ 4 * directSolverOps 81 101 200 := by
  intro T_hat S_hat A_hat W dTauB
  refine ⟨card_timeGrid_eq (by norm_num) 101, card_spaceGrid_eq (by norm_num) 200,
    card_accelGrid_eq (by norm_num) 81, ?_, ?_, ?_, ?_⟩
  · intro t ht a ha
    have h := firstStepPosDiff_le (v₀ := 15) ht ha
    norm_num at h ⊢
    exact h
  · exact exists_minOn_accelGrid T_hat (fun t => activeSpaceGrid S_hat 0 (15 * t))
      W dTauB 0 0.25 100 15 (-2.2) (accelGrid_nonempty (-9) 0.1 (by norm_num))
  · exact proposedTotalOps_lt_directSolverOps (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  · exact proposedTotalOps_speedup_factor 81 101 200

end Papers.arxiv_2405_08401
