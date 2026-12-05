module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Umar B. Niazi, Jung-Hoon Cho, Munther A.
   Dahleh, Roy Dong, Cathy Wu, "Eco-driving Incentive Mechanisms for Mitigating Emissions in
   Urban Transportation", arXiv:2410.07952 (v1), https://arxiv.org/abs/2410.07952. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07952.SecondBest
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Simulation Models and Joint Non-Vacuity Witnesses

This module formalizes the concrete network simulation models of Section 6 of Niazi, Cho,
Dahleh, Dong, and Wu (2025), *Eco-driving Incentive
Mechanisms for Mitigating Emissions in Urban Transportation* (`arXiv:2410.07952v1`), and verifies
joint non-vacuity of the main mechanism existence, equivalence, compliance, and optimality
theorems on concrete multi-driver network instances.

## Main declarations

- `Papers.arxiv_2410_07952.simEmission`, `Papers.arxiv_2410_07952.simTravelTime`:
  Section 6 exponential emissions and quadratic travel-time functions.
- `Papers.arxiv_2410_07952.simHasPositiveProfiles`,
  `Papers.arxiv_2410_07952.simContinuousOn_emission`,
  `Papers.arxiv_2410_07952.simContinuousOn_travelTime`,
  `Papers.arxiv_2410_07952.simHasConvexDiffMarginals`,
  `Papers.arxiv_2410_07952.simIsEmissionNonincreasing`,
  `Papers.arxiv_2410_07952.simPartialActionDeriv_nominalCost_continuousOn`,
  `Papers.arxiv_2410_07952.simPartialActionDeriv_travelTime_continuousOn`,
  `Papers.arxiv_2410_07952.sim_all_edgNashEquilibrium_ge_of_secondBest`: structural regularity
  and universal Nash equilibrium compliance of the Section 6 parametric family.
- `Papers.arxiv_2410_07952.twoDriverSim_joint_nonvacuity`,
  `Papers.arxiv_2410_07952.tenDriverSim_joint_nonvacuity`: concrete 2-driver and 10-driver
  directed platoon witnesses jointly inhabiting Nash equilibrium existence, first-best optimality,
  repaired single-level equivalence, second-best optimality, incentive compatibility, strict
  positive rate dominance, and universal Nash equilibrium compliance.

## Source correspondence

- `main.tex` (`arXiv:2410.07952v1`):
  - Section 6.1 (`\label{eq:em-fun}`, network parameters L698–720):
    `simEmission`, `simTravelTime`, regularity lemmas,
    `sim_all_edgNashEquilibrium_ge_of_secondBest`, `twoDriverSim_joint_nonvacuity`,
    `tenDriverSim_joint_nonvacuity`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2410_07952

/-! ### Section 6 Parametric Simulation Model -/

section SimulationFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Neighborhood weighted sum $\sum_{j \ne i} w_{ij} a_j$ matching $j \in \mathcal{N}_i$
(when `w i j = 0` for drivers outside $\mathcal{N}_i$). -/
@[expose] def neighborWeightedAction (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w i j * a j

/-- Definitional equality for `neighborWeightedAction`. -/
theorem neighborWeightedAction_def (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) :
    neighborWeightedAction w i a = ∑ j ∈ Finset.univ.erase i, w i j * a j :=
  rfl

/-- Total influence weight $\sum_{j \ne i} w_{ij}$ on driver `i`'s neighbors. -/
@[expose] def neighborWeightSum (w : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w i j

/-- Definitional equality for `neighborWeightSum`. -/
theorem neighborWeightSum_def (w : ι → ι → ℝ) (i : ι) :
    neighborWeightSum w i = ∑ j ∈ Finset.univ.erase i, w i j :=
  rfl

/-- Section 6 exponential emission function
$x_i(a) = \bar x_i \alpha_i^{a_i + \sum_{j \in \mathcal{N}_i} w_{ij} a_j}$. -/
@[expose] noncomputable def simEmission (xBar α : ι → ℝ) (w : ι → ι → ℝ) (i : ι)
    (a : ι → ℝ) : ℝ :=
  xBar i * (α i) ^ (a i + neighborWeightedAction w i a)

/-- Definitional equality for `simEmission`. -/
theorem simEmission_def (xBar α : ι → ℝ) (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) :
    simEmission xBar α w i a = xBar i * (α i) ^ (a i + neighborWeightedAction w i a) :=
  rfl

/-- Pointwise evaluation formula for `simEmission`. -/
@[simp, grind =]
theorem simEmission_apply (xBar α : ι → ℝ) (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) :
    simEmission xBar α w i a =
      xBar i * (α i) ^ (a i + ∑ j ∈ Finset.univ.erase i, w i j * a j) :=
  rfl

/-- Section 6 quadratic travel-time function
$y_i(a) = \beta_i (a_i - \frac{\sum_{j \in \mathcal{N}_i} w_{ij} a_j}
{\sum_{j \in \mathcal{N}_i} w_{ij}})^2 + \gamma_i \sum_{j \in \mathcal{N}_i} w_{ij} a_j +
\underline{y}_i$. -/
@[expose] noncomputable def simTravelTime (β γ yUnder : ι → ℝ) (w : ι → ι → ℝ) (i : ι)
    (a : ι → ℝ) : ℝ :=
  β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i) ^ 2 +
    γ i * neighborWeightedAction w i a + yUnder i

/-- Definitional equality for `simTravelTime`. -/
theorem simTravelTime_def (β γ yUnder : ι → ℝ) (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) :
    simTravelTime β γ yUnder w i a =
      β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i) ^ 2 +
        γ i * neighborWeightedAction w i a + yUnder i :=
  rfl

/-- Pointwise evaluation formula for `simTravelTime`. -/
@[simp, grind =]
theorem simTravelTime_apply (β γ yUnder : ι → ℝ) (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) :
    simTravelTime β γ yUnder w i a =
      β i *
          (a i - (∑ j ∈ Finset.univ.erase i, w i j * a j) /
            ∑ j ∈ Finset.univ.erase i, w i j) ^ 2 +
        γ i * (∑ j ∈ Finset.univ.erase i, w i j * a j) + yUnder i :=
  rfl

end SimulationFamily

/-! ### Structural Regularity and Compliance of the Section 6 Parametric Family -/

section SimulationRegularity

private lemma neighborWeightedAction_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (i : ι) (a : ι → ℝ) (z : ℝ) :
    neighborWeightedAction w i (Function.update a i z) = neighborWeightedAction w i a := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [Function.update_of_ne hne]

private lemma neighborWeightedAction_eq_zero_of_weightSum_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) {i : ι}
    (hsum : neighborWeightSum w i = 0) (a : ι → ℝ) :
    neighborWeightedAction w i a = 0 := by
  have h0 : ∀ j ∈ Finset.univ.erase i, w i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw i j).mp hsum
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [h0 j hj, zero_mul]

private lemma continuousOn_neighborWeightedAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (i : ι) :
    ContinuousOn (neighborWeightedAction w i) (actionSpace ι) := by
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  exact continuousOn_const.mul (continuous_apply j).continuousOn

/-- Positivity of Section 6 emissions and travel times on `actionSpace ι` under `0 < xBar i`,
`0 < α i`, `0 ≤ β i`, `0 ≤ γ i`, `0 ≤ w i j`, and `0 < yUnder i`. -/
theorem simHasPositiveProfiles {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xBar α β γ yUnder : ι → ℝ} {w : ι → ι → ℝ}
    (hxBar : ∀ i, 0 < xBar i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 ≤ β i) (hγ : ∀ i, 0 ≤ γ i)
    (hyUnder : ∀ i, 0 < yUnder i) (hw : ∀ i j, 0 ≤ w i j) :
    HasPositiveProfiles (simEmission xBar α w) (simTravelTime β γ yUnder w) := by
  intro i a ha
  have hmem := mem_actionSpace_iff.mp ha
  refine ⟨?_, ?_⟩
  · change 0 < xBar i * (α i) ^ (a i + neighborWeightedAction w i a)
    exact mul_pos (hxBar i) (Real.rpow_pos_of_pos (hα i) _)
  · have hnw : 0 ≤ neighborWeightedAction w i a :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw i j) (hmem j).1
    have hsq : 0 ≤ β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i) ^ 2 :=
      mul_nonneg (hβ i) (sq_nonneg _)
    have hgam : 0 ≤ γ i * neighborWeightedAction w i a := mul_nonneg (hγ i) hnw
    change 0 <
      β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i) ^ 2 +
        γ i * neighborWeightedAction w i a + yUnder i
    linarith [hyUnder i]

/-- Joint continuity of `simEmission` on `actionSpace ι` for `0 < α i`. -/
theorem simContinuousOn_emission {ι : Type*} [Fintype ι] [DecidableEq ι] {xBar α : ι → ℝ}
    {w : ι → ι → ℝ} (hα : ∀ i, 0 < α i) (i : ι) :
    ContinuousOn (simEmission xBar α w i) (actionSpace ι) := by
  have hexp : ContinuousOn (fun a : ι → ℝ ↦ a i + neighborWeightedAction w i a) (actionSpace ι) :=
    (continuous_apply i).continuousOn.add (continuousOn_neighborWeightedAction w i)
  have hrpow : ContinuousOn
      (fun a : ι → ℝ ↦ (α i) ^ (a i + neighborWeightedAction w i a)) (actionSpace ι) :=
    continuousOn_const.rpow hexp fun _ _ ↦ Or.inl (hα i).ne'
  have hmul : ContinuousOn
      (fun a : ι → ℝ ↦ xBar i * (α i) ^ (a i + neighborWeightedAction w i a)) (actionSpace ι) :=
    continuousOn_const.mul hrpow
  exact hmul.congr fun a _ ↦ rfl

/-- Joint continuity of `simTravelTime` on `actionSpace ι` under nonnegative weights `0 ≤ w i j`. -/
theorem simContinuousOn_travelTime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ yUnder : ι → ℝ) {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (i : ι) :
    ContinuousOn (simTravelTime β γ yUnder w i) (actionSpace ι) := by
  by_cases hsum : neighborWeightSum w i = 0
  · have hform : ContinuousOn (fun a : ι → ℝ ↦ β i * (a i) ^ 2 + yUnder i) (actionSpace ι) :=
      (continuousOn_const.mul ((continuous_apply i).continuousOn.pow 2)).add continuousOn_const
    refine hform.congr fun a _ ↦ ?_
    have hnw0 := neighborWeightedAction_eq_zero_of_weightSum_eq_zero hw hsum a
    rw [simTravelTime_def, hsum, hnw0]
    simp
  · have hnw := continuousOn_neighborWeightedAction w i
    have hdiff : ContinuousOn
        (fun a ↦ a i - neighborWeightedAction w i a / neighborWeightSum w i)
        (actionSpace ι) :=
      (continuous_apply i).continuousOn.sub (hnw.div_const _)
    have hquad : ContinuousOn
        (fun a ↦
          β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i) ^ 2)
        (actionSpace ι) :=
      continuousOn_const.mul (hdiff.pow 2)
    have htot : ContinuousOn
        (fun a ↦
          β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i) ^ 2 +
            γ i * neighborWeightedAction w i a + yUnder i)
        (actionSpace ι) :=
      (hquad.add (continuousOn_const.mul hnw)).add continuousOn_const
    exact htot.congr fun a _ ↦ rfl

/-- Coordinatewise convexity and differentiability of Section 6 emissions and travel times for
`0 ≤ xBar i`, `0 < α i`, `0 ≤ β i`, and `0 ≤ w i j`. -/
theorem simHasConvexDiffMarginals {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xBar α β γ yUnder : ι → ℝ} {w : ι → ι → ℝ}
    (hxBar : ∀ i, 0 ≤ xBar i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 ≤ β i)
    (hw : ∀ i j, 0 ≤ w i j) :
    HasConvexDiffMarginals (simEmission xBar α w) (simTravelTime β γ yUnder w) := by
  intro i a _
  let c : ℝ := neighborWeightedAction w i a
  let d : ℝ := if neighborWeightSum w i = 0 then 0
    else neighborWeightedAction w i a / neighborWeightSum w i
  have hd_eq : neighborWeightedAction w i a / neighborWeightSum w i = d := by
    by_cases hsum : neighborWeightSum w i = 0
    · simp [d, hsum, neighborWeightedAction_eq_zero_of_weightSum_eq_zero hw hsum a]
    · simp [d, hsum]
  have hx_eq :
      (fun z ↦ simEmission xBar α w i (Function.update a i z)) =
        fun z ↦ xBar i * ((α i) ^ c * (α i) ^ z) := by
    ext z
    simp only [simEmission_def, neighborWeightedAction_update, Function.update_self]
    rw [add_comm z c, Real.rpow_add (hα i)]
  have hxconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun z ↦ simEmission xBar α w i (Function.update a i z)) := by
    rw [hx_eq]
    have hpow := (convexOn_rpow_left (hα i)).subset (Set.subset_univ (Set.Icc (0 : ℝ) 1))
      (convex_Icc 0 1)
    have hk : 0 ≤ xBar i * (α i) ^ c :=
      mul_nonneg (hxBar i) (Real.rpow_pos_of_pos (hα i) c).le
    have hsmul := hpow.smul hk
    refine hsmul.congr fun z _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  have hxdiff : DifferentiableOn ℝ
      (fun z ↦ simEmission xBar α w i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 z := (hasDerivAt_id z).add_const c
    have h2 : HasDerivAt (fun t : ℝ ↦ xBar i * (α i) ^ (t + c))
        (xBar i * (Real.log (α i) * 1 * (α i) ^ (z + c))) z :=
      (h1.const_rpow (hα i)).const_mul (xBar i)
    have hd : DifferentiableWithinAt ℝ
        (fun t : ℝ ↦ xBar i * (α i) ^ (t + c)) (Set.Icc (0 : ℝ) 1) z :=
      h2.differentiableAt.differentiableWithinAt
    refine hd.congr (fun t _ ↦ ?_) ?_
    · rw [simEmission_def, Function.update_self, neighborWeightedAction_update]
    · rw [simEmission_def, Function.update_self, neighborWeightedAction_update]
  have hy_fn :
      (fun z ↦ simTravelTime β γ yUnder w i (Function.update a i z)) =
        fun z ↦ β i * (z - d) ^ 2 + γ i * c + yUnder i := by
    ext z
    rw [simTravelTime_def, Function.update_self, neighborWeightedAction_update, hd_eq]
  have hyconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun z ↦ simTravelTime β γ yUnder w i (Function.update a i z)) := by
    rw [hy_fn]
    refine ⟨convex_Icc 0 1, fun s _ t _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq :
        ((p * s + q * t) - d) ^ 2 ≤ p * (s - d) ^ 2 + q * (t - d) ^ 2 := by
      have hconv_sq := (Even.convexOn_pow (𝕜 := ℝ) even_two).2 (Set.mem_univ (s - d))
        (Set.mem_univ (t - d)) hp hq hpq
      simp only [smul_eq_mul] at hconv_sq
      have hlin : p * (s - d) + q * (t - d) = (p * s + q * t) - d := by
        calc
          p * (s - d) + q * (t - d) = (p * s + q * t) - (p + q) * d := by ring
          _ = (p * s + q * t) - 1 * d := by rw [hpq]
          _ = (p * s + q * t) - d := by ring
      rwa [hlin] at hconv_sq
    have hmul := mul_le_mul_of_nonneg_left hsq (hβ i)
    have hsum :
        p * (β i * (s - d) ^ 2 + γ i * c + yUnder i) +
          q * (β i * (t - d) ^ 2 + γ i * c + yUnder i) =
        β i * (p * (s - d) ^ 2 + q * (t - d) ^ 2) + (p + q) * (γ i * c + yUnder i) := by
      ring
    rw [hsum, hpq, one_mul]
    linarith
  have hydiff : DifferentiableOn ℝ
      (fun z ↦ simTravelTime β γ yUnder w i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) := by
    rw [hy_fn]
    intro z _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - d) 1 z := (hasDerivAt_id z).sub_const d
    have h2 : HasDerivAt (fun t : ℝ ↦ β i * (t - d) ^ 2 + γ i * c + yUnder i)
        (β i * ((2 : ℝ) * (z - d) ^ (2 - 1) * 1)) z :=
      (((h1.pow 2).const_mul (β i)).add_const (γ i * c)).add_const (yUnder i)
    exact h2.differentiableAt.differentiableWithinAt
  exact ⟨hxconv, hxdiff, hyconv, hydiff⟩

/-- Monotonicity (`IsEmissionNonincreasing`) of `simEmission` when `0 ≤ xBar i` and
`0 < α i ≤ 1`. -/
theorem simIsEmissionNonincreasing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xBar α : ι → ℝ} {w : ι → ι → ℝ}
    (hxBar : ∀ i, 0 ≤ xBar i) (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1) :
    IsEmissionNonincreasing (simEmission xBar α w) := by
  intro i a _ z₁ _ z₂ _ hle
  dsimp only
  rw [simEmission_def, simEmission_def, Function.update_self, Function.update_self,
    neighborWeightedAction_update, neighborWeightedAction_update]
  refine mul_le_mul_of_nonneg_left ?_ (hxBar i)
  exact Real.rpow_le_rpow_of_exponent_ge (hα0 i) (hα1 i) (add_le_add hle le_rfl)

/-- Closed-form coordinate partial derivative of `simEmission` on `actionSpace ι`. -/
theorem simPartialActionDeriv_emission {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xBar α : ι → ℝ} {w : ι → ι → ℝ} (hα : ∀ i, 0 < α i)
    {i : ι} {a : ι → ℝ} (ha : a ∈ actionSpace ι) :
    partialActionDeriv (simEmission xBar α w i) i a =
      Real.log (α i) * simEmission xBar α w i a := by
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  let c : ℝ := neighborWeightedAction w i a
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 (a i) := (hasDerivAt_id (a i)).add_const c
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ xBar i * (α i) ^ (t + c))
      (Real.log (α i) * (xBar i * (α i) ^ (a i + c))) (Set.Icc (0 : ℝ) 1) (a i) := by
    have hr := ((h1.const_rpow (hα i)).const_mul (xBar i)).hasDerivWithinAt
      (s := Set.Icc (0 : ℝ) 1)
    convert hr using 1
    ring
  have h3 : HasDerivWithinAt (fun z ↦ simEmission xBar α w i (Function.update a i z))
      (Real.log (α i) * simEmission xBar α w i a) (Set.Icc (0 : ℝ) 1) (a i) := by
    refine h2.congr (fun z _ ↦ ?_) ?_
    · rw [simEmission_def, Function.update_self, neighborWeightedAction_update]
    · rw [simEmission_def, Function.update_self, neighborWeightedAction_update]
  rw [partialActionDeriv_def]
  exact h3.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a i) hai)

/-- Closed-form coordinate partial derivative of `simTravelTime` on `actionSpace ι` under
nonnegative weights `0 ≤ w i j` (taking the well-defined value `2 * β i * a i` when
`neighborWeightSum w i = 0`). -/
theorem simPartialActionDeriv_travelTime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ yUnder : ι → ℝ) {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {i : ι} {a : ι → ℝ} (ha : a ∈ actionSpace ι) :
    partialActionDeriv (simTravelTime β γ yUnder w i) i a =
      2 * β i * (a i - if neighborWeightSum w i = 0 then 0
        else neighborWeightedAction w i a / neighborWeightSum w i) := by
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  let c : ℝ := neighborWeightedAction w i a
  let d : ℝ := if neighborWeightSum w i = 0 then 0
    else neighborWeightedAction w i a / neighborWeightSum w i
  have hd_eq : neighborWeightedAction w i a / neighborWeightSum w i = d := by
    by_cases hsum : neighborWeightSum w i = 0
    · simp [d, hsum, neighborWeightedAction_eq_zero_of_weightSum_eq_zero hw hsum a]
    · simp [d, hsum]
  have h1 : HasDerivAt (fun t : ℝ ↦ t - d) 1 (a i) := (hasDerivAt_id (a i)).sub_const d
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ β i * (t - d) ^ 2 + γ i * c + yUnder i)
      (2 * β i * (a i - d)) (Set.Icc (0 : ℝ) 1) (a i) := by
    have hp := ((((h1.pow 2).const_mul (β i)).add_const (γ i * c)).add_const (yUnder i))
      |>.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    convert hp using 1
    norm_num
    ring
  have h3 : HasDerivWithinAt
      (fun z ↦ simTravelTime β γ yUnder w i (Function.update a i z))
      (2 * β i * (a i - d)) (Set.Icc (0 : ℝ) 1) (a i) := by
    refine h2.congr (fun z _ ↦ ?_) ?_
    · rw [simTravelTime_def, Function.update_self, neighborWeightedAction_update, hd_eq]
    · rw [simTravelTime_def, Function.update_self, neighborWeightedAction_update, hd_eq]
  rw [partialActionDeriv_def]
  exact h3.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a i) hai)

/-- Joint continuity of `a ↦ partialActionDeriv (simTravelTime ...) i a` on `actionSpace ι` under
nonnegative weights `0 ≤ w i j`. -/
theorem simPartialActionDeriv_travelTime_continuousOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ yUnder : ι → ℝ) {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (i : ι) :
    ContinuousOn (fun a ↦ partialActionDeriv (simTravelTime β γ yUnder w i) i a)
      (actionSpace ι) := by
  by_cases hsum : neighborWeightSum w i = 0
  · have hform : ContinuousOn (fun a : ι → ℝ ↦ 2 * β i * (a i - 0)) (actionSpace ι) :=
      continuousOn_const.mul ((continuous_apply i).continuousOn.sub continuousOn_const)
    refine hform.congr fun a ha ↦ ?_
    rw [simPartialActionDeriv_travelTime β γ yUnder hw ha]
    simp only [hsum, ↓reduceIte]
  · have hnw := continuousOn_neighborWeightedAction w i
    have hform : ContinuousOn
        (fun a ↦ 2 * β i * (a i - neighborWeightedAction w i a / neighborWeightSum w i))
        (actionSpace ι) :=
      continuousOn_const.mul ((continuous_apply i).continuousOn.sub (hnw.div_const _))
    refine hform.congr fun a ha ↦ ?_
    rw [simPartialActionDeriv_travelTime β γ yUnder hw ha]
    simp only [hsum, ↓reduceIte]

/-- Joint continuity of `a ↦ partialActionDeriv (nominalCost ...) i a (θ i)` for the Section 6
family on `actionSpace ι` under nonnegative weights `0 ≤ w i j`. -/
theorem simPartialActionDeriv_nominalCost_continuousOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xBar α β γ yUnder : ι → ℝ} {w : ι → ι → ℝ} (hxBar : ∀ i, 0 ≤ xBar i)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i j, 0 ≤ w i j) (θ : ι → ℝ) (i : ι) :
    ContinuousOn
      (fun a ↦ partialActionDeriv
        (fun a' ↦ nominalCost (simEmission xBar α w) (simTravelTime β γ yUnder w) i a' (θ i))
        i a)
      (actionSpace ι) := by
  have hcd := simHasConvexDiffMarginals (yUnder := yUnder) (γ := γ) hxBar hα hβ hw
  have hx : ContinuousOn
      (fun a ↦ θ i * (Real.log (α i) * simEmission xBar α w i a)) (actionSpace ι) :=
    continuousOn_const.mul (continuousOn_const.mul (simContinuousOn_emission hα i))
  have hy : ContinuousOn
      (fun a ↦ (1 - θ i) * partialActionDeriv (simTravelTime β γ yUnder w i) i a)
      (actionSpace ι) :=
    continuousOn_const.mul (simPartialActionDeriv_travelTime_continuousOn β γ yUnder hw i)
  refine (hx.fun_add hy).congr fun a ha ↦ ?_
  rw [partialActionDeriv_nominalCost hcd ha (θ i), simPartialActionDeriv_emission hα ha]

/-- Universal Nash equilibrium compliance on the Section 6 model when `0 < θ i` for all `i`:
every Nash equilibrium `aStar` of the game induced by `secondBestRate y aRec` satisfies
`aRec i ≤ aStar i` for every driver `i`. -/
theorem sim_all_edgNashEquilibrium_ge_of_secondBest {ι : Type*} [Fintype ι] [DecidableEq ι]
    {xBar α β γ yUnder : ι → ℝ} {w : ι → ι → ℝ}
    (hxBar : ∀ i, 0 < xBar i) (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hβ : ∀ i, 0 ≤ β i) (hw : ∀ i j, 0 ≤ w i j)
    {θ aRec : ι → ℝ} (hθ : θ ∈ typeSpace ι) (hθ_pos : ∀ i, 0 < θ i)
    (haRec : aRec ∈ actionSpace ι) {aStar : ι → ℝ}
    (haStar : aStar ∈ edgEquilibriumSet (simEmission xBar α w) (simTravelTime β γ yUnder w) θ
      (secondBestRate (simTravelTime β γ yUnder w) aRec)) :
    ∀ i, aRec i ≤ aStar i := by
  let x := simEmission xBar α w
  let y := simTravelTime β γ yUnder w
  have hcd := simHasConvexDiffMarginals (yUnder := yUnder) (γ := γ)
    (fun i ↦ (hxBar i).le) hα0 hβ hw
  have hkkt := (isEDGNashEquilibrium_iff_kkt hcd hθ).mp haStar
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ aRec j - aStar j)
    ⟨i₀, Finset.mem_univ i₀⟩
  have hdiff_pos : 0 < aRec i - aStar i :=
    lt_of_lt_of_le (sub_pos.mpr hi₀) (hmax i₀ (Finset.mem_univ i₀))
  have haStar_lt1 : aStar i < 1 :=
    lt_of_lt_of_le (sub_pos.mp hdiff_pos) ((mem_actionSpace_iff.mp haRec) i).2
  have hu_le :
      secondBestRate y aRec i ≤
        partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aStar := by
    rcases eq_or_lt_of_le ((mem_actionSpace_iff.mp hkkt.1) i).1 with h0 | hpos
    · exact (hkkt.2 i).1 h0.symm
    · exact le_of_eq ((hkkt.2 i).2.1 hpos haStar_lt1)
  rw [partialActionDeriv_nominalCost hcd hkkt.1 (θ i), simPartialActionDeriv_emission hα0 hkkt.1]
    at hu_le
  have hlog_neg : Real.log (α i) < 0 := Real.log_neg (hα0 i) (hα1 i)
  have hx_pos : 0 < x i aStar := mul_pos (hxBar i) (Real.rpow_pos_of_pos (hα0 i) _)
  have hx_term_neg : θ i * (Real.log (α i) * x i aStar) < 0 :=
    mul_neg_of_pos_of_neg (hθ_pos i) (mul_neg_of_neg_of_pos hlog_neg hx_pos)
  have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
  have h1θ : 0 ≤ 1 - θ i := sub_nonneg.mpr hθi.2
  have hu_nonneg : 0 ≤ secondBestRate y aRec i := secondBestRate_nonneg y aRec i
  have hy_star_pos : 0 < (1 - θ i) * partialActionDeriv (y i) i aStar := by linarith
  have hdy_star_pos : 0 < partialActionDeriv (y i) i aStar :=
    pos_of_mul_pos_right hy_star_pos h1θ
  have hdy_le : partialActionDeriv (y i) i aRec < partialActionDeriv (y i) i aStar := by
    have h1 : partialActionDeriv (y i) i aRec ≤ secondBestRate y aRec i := le_max_right 0 _
    have h2 : (1 - θ i) * partialActionDeriv (y i) i aStar ≤
        1 * partialActionDeriv (y i) i aStar :=
      mul_le_mul_of_nonneg_right (sub_le_self 1 hθi.1) hdy_star_pos.le
    linarith
  dsimp [y] at hdy_le hdy_star_pos
  rw [simPartialActionDeriv_travelTime β γ yUnder hw haRec] at hdy_le
  rw [simPartialActionDeriv_travelTime β γ yUnder hw hkkt.1] at hdy_le
  rw [simPartialActionDeriv_travelTime β γ yUnder hw hkkt.1] at hdy_star_pos
  have hβ_pos : 0 < β i := by
    by_contra hβ0
    have hβ_eq : β i = 0 := le_antisymm (le_of_not_gt hβ0) (hβ i)
    simp [hβ_eq] at hdy_star_pos
  have hgap_lt :
      (aRec i - if neighborWeightSum w i = 0 then 0
        else neighborWeightedAction w i aRec / neighborWeightSum w i) <
      (aStar i - if neighborWeightSum w i = 0 then 0
        else neighborWeightedAction w i aStar / neighborWeightSum w i) := by
    have h2β : 0 < 2 * β i := by linarith
    exact lt_of_mul_lt_mul_left hdy_le h2β.le
  by_cases hsum : neighborWeightSum w i = 0
  · simp [hsum] at hgap_lt
    linarith
  · simp only [hsum, ↓reduceIte] at hgap_lt
    have hW_pos : 0 < neighborWeightSum w i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hw i j) (Ne.symm hsum)
    have hmul_lt := mul_lt_mul_of_pos_left hgap_lt hW_pos
    have hrew : ∀ b : ι → ℝ,
        neighborWeightSum w i * (b i - neighborWeightedAction w i b / neighborWeightSum w i) =
          ∑ j ∈ Finset.univ.erase i, w i j * (b i - b j) := by
      intro b
      rw [mul_sub, mul_div_cancel₀ _ hsum, neighborWeightSum_def, neighborWeightedAction_def,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew aRec, hrew aStar] at hmul_lt
    have hsum_le :
        ∑ j ∈ Finset.univ.erase i, w i j * (aStar i - aStar j) ≤
          ∑ j ∈ Finset.univ.erase i, w i j * (aRec i - aRec j) := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i j)
      have hj := hmax j (Finset.mem_univ j)
      linarith
    linarith

end SimulationRegularity

/-! ### Intended-Domain Joint Non-Vacuity Witnesses (`Fin 2` and `Fin 10`) -/

section NonVacuityWitnesses

/-- Directed platoon weight matrix `w i j = 1` when driver `j < i` is positioned ahead of `i`
and `0` otherwise (`\label{sec:model}` interaction structure). -/
@[expose] def platoonWeight (n : ℕ) (i j : Fin n) : ℝ :=
  if j < i then 1 else 0

private theorem platoonWeight_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ platoonWeight n i j := by
  by_cases h : j < i <;> simp [platoonWeight, h]

private theorem platoonWeightSum_zero (n : ℕ) [NeZero n] :
    neighborWeightSum (platoonWeight n) 0 = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [platoonWeight]

private theorem platoonWeightSum_pos {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    0 < neighborWeightSum (platoonWeight n) i := by
  have h0_mem : (0 : Fin n) ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ 0⟩
  have h0_pos : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  calc
    (0 : ℝ) < platoonWeight n i 0 := by simp [platoonWeight, h0_pos]
    _ ≤ ∑ j ∈ Finset.univ.erase i, platoonWeight n i j :=
      Finset.single_le_sum (fun j _ ↦ platoonWeight_nonneg n i j) h0_mem

private theorem platoonWeightSum_eq_cast {n : ℕ} (i : Fin n) :
    neighborWeightSum (platoonWeight n) i = (i.val : ℝ) := by
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ j < i) ⊆ Finset.univ.erase i := by
    intro j hj
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ j⟩
  calc
    neighborWeightSum (platoonWeight n) i
        = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), (1 : ℝ) := by
          rw [neighborWeightSum_def, ← Finset.sum_subset hfilter]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hlt : j < i := (Finset.mem_filter.mp hj).2
            simp [platoonWeight, hlt]
          · intro j _ hj_not
            have hnlt : ¬j < i := fun hlt ↦
              hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            simp [platoonWeight, hnlt]
    _ = ((Finset.univ.filter (fun j : Fin n ↦ j < i)).card : ℝ) := by simp
    _ = (i.val : ℝ) := by
          congr 1
          have hbij : Finset.univ.filter (fun j : Fin n ↦ j < i) =
              (Finset.range i.val).attachFin fun m hm ↦
                lt_trans (Finset.mem_range.mp hm) i.isLt := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]
            exact Fin.lt_def
          rw [hbij, Finset.card_attachFin, Finset.card_range]

/-- Joint non-vacuity proposition for the `n`-driver Section 6 directed platoon parameter regime. -/
@[expose] def PlatoonSimJointNonvacuityProp (n : ℕ) [NeZero n] : Prop :=
  let xBar : Fin n → ℝ := fun _ ↦ 4
  let α : Fin n → ℝ := fun _ ↦ 9 / 10
  let β : Fin n → ℝ := fun _ ↦ 3
  let γ : Fin n → ℝ := fun _ ↦ 10
  let yUnder : Fin n → ℝ := fun _ ↦ 1
  let w : Fin n → Fin n → ℝ := platoonWeight n
  let x := simEmission xBar α w
  let y := simTravelTime β γ yUnder w
  let θ : Fin n → ℝ := fun _ ↦ 1 / 5
  let b : ℝ := 1 / 2
  HasPositiveProfiles x y ∧
    HasConvexDiffMarginals x y ∧
    IsEmissionNonincreasing x ∧
    (∃ aNE, IsEDGNashEquilibrium x y θ 0 aNE) ∧
    (∃ aFB uFB, IsFirstBestOptimal x y θ b aFB uFB) ∧
    (∀ aStar,
      (∃ uStar, IsFirstBestOptimal x y θ b aStar uStar) ↔
        aStar ∈ firstBestEquivFeasibleSet x y θ b ∧
          IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) aStar) ∧
    (∃ aSB, IsSecondBestOptimal x y b aSB ∧
      IsIncentiveCompatible x y (fun _ ↦ aSB) (fun _ ↦ secondBestRate y aSB) ∧
      (∀ i, 0 < aSB i ∧ aSB i < 1) ∧
      0 < firstBestEquivRate x y θ aSB 0 ∧
      firstBestEquivRate x y θ aSB 0 < secondBestRate y aSB 0 ∧
      (∀ i, firstBestEquivRate x y θ aSB i ≤ secondBestRate y aSB i) ∧
      ∀ aStar ∈ edgEquilibriumSet x y θ (secondBestRate y aSB), ∀ i, aSB i ≤ aStar i)

private theorem platoon_sim_joint_nonvacuity (n : ℕ) [NeZero n] (hn : n ≤ 10) :
    PlatoonSimJointNonvacuityProp n := by
  unfold PlatoonSimJointNonvacuityProp
  intro xBar α β γ yUnder w x y θ b
  have hxBar : ∀ i : Fin n, 0 < xBar i := fun _ ↦ by norm_num
  have hα0 : ∀ i : Fin n, 0 < α i := fun _ ↦ by norm_num
  have hα1 : ∀ i : Fin n, α i ≤ 1 := fun _ ↦ by norm_num
  have hα_lt1 : ∀ i : Fin n, α i < 1 := fun _ ↦ by norm_num
  have hβ : ∀ i : Fin n, 0 ≤ β i := fun _ ↦ by norm_num
  have hγ : ∀ i : Fin n, 0 ≤ γ i := fun _ ↦ by norm_num
  have hyUnder : ∀ i : Fin n, 0 < yUnder i := fun _ ↦ by norm_num
  have hw := platoonWeight_nonneg n
  have hpos : HasPositiveProfiles x y :=
    simHasPositiveProfiles hxBar hα0 hβ hγ hyUnder hw
  have hcd := simHasConvexDiffMarginals (yUnder := yUnder) (γ := γ)
    (fun i ↦ (hxBar i).le) hα0 hβ hw
  have hdec := simIsEmissionNonincreasing (w := w) (fun i ↦ (hxBar i).le) hα0 hα1
  have hx_cont : ∀ i, ContinuousOn (x i) (actionSpace (Fin n)) :=
    fun i ↦ simContinuousOn_emission hα0 i
  have hy_cont : ∀ i, ContinuousOn (y i) (actionSpace (Fin n)) :=
    fun i ↦ simContinuousOn_travelTime β γ yUnder hw i
  have hθ : θ ∈ typeSpace (Fin n) := mem_typeSpace_iff.mpr fun _ ↦ by constructor <;> norm_num
  have hne := exists_isEDGNashEquilibrium hcd hx_cont hy_cont hθ 0
  have hc_cont : ∀ i, ContinuousOn
      (fun a ↦ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a)
      (actionSpace (Fin n)) :=
    simPartialActionDeriv_nominalCost_continuousOn (fun i ↦ (hxBar i).le) hα0 hβ hw θ
  have hfb := exists_isFirstBestOptimal hcd hx_cont hy_cont hθ hc_cont (by norm_num : (0 : ℝ) ≤ b)
  let avg : Fin n → (Fin n → ℝ) → ℝ := fun i a ↦
    if neighborWeightSum w i = 0 then 0
    else neighborWeightedAction w i a / neighborWeightSum w i
  have havg_bounds : ∀ i : Fin n, ∀ a ∈ actionSpace (Fin n),
      0 ≤ avg i a ∧ avg i a ≤ 1 := by
    intro i a ha
    dsimp [avg]
    split_ifs with hsum
    · exact ⟨le_rfl, zero_le_one⟩
    · have hW_pos : 0 < neighborWeightSum w i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hw i j) (Ne.symm hsum)
      refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hw i j) ((mem_actionSpace_iff.mp ha) j).1) hW_pos.le, ?_⟩
      rw [div_le_one hW_pos, neighborWeightedAction_def, neighborWeightSum_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 := ((mem_actionSpace_iff.mp ha) j).2
      nlinarith [hw i j]
  have havg_eq_sum : ∀ {i : Fin n} (hi : i ≠ 0) (a : Fin n → ℝ),
      avg i a = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), a j) / (i.val : ℝ) := by
    intro i hi a
    have hW : neighborWeightSum w i = (i.val : ℝ) := platoonWeightSum_eq_cast i
    have hW_ne : neighborWeightSum w i ≠ 0 := by
      rw [hW]
      exact Nat.cast_ne_zero.mpr (Fin.val_ne_of_ne hi)
    dsimp [avg]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hW_ne), hW]
    congr 1
    have hfilter : Finset.univ.filter (fun j : Fin n ↦ j < i) ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
    rw [neighborWeightedAction_def, ← Finset.sum_subset (f := fun j ↦ w i j * a j) hfilter]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < i := (Finset.mem_filter.mp hj).2
      simp [w, platoonWeight, hlt]
    · intro j _ hj_not
      have hnlt : ¬j < i := fun hlt ↦
        hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      simp [w, platoonWeight, hnlt]
  have hdy : ∀ i : Fin n, ∀ a ∈ actionSpace (Fin n),
      partialActionDeriv (y i) i a = 6 * (a i - avg i a) := by
    intro i a ha
    rw [simPartialActionDeriv_travelTime β γ yUnder hw ha]
    dsimp [avg, β]
    ring
  have hdc : ∀ i : Fin n, ∀ a ∈ actionSpace (Fin n),
      partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a =
        (1 / 5) * (Real.log (9 / 10) * x i a) + (4 / 5) * (6 * (a i - avg i a)) := by
    intro i a ha
    rw [partialActionDeriv_nominalCost hcd ha (θ i), simPartialActionDeriv_emission hα0 ha,
      hdy i a ha]
    simp only [θ]
    ring
  have hlog_neg : Real.log (9 / 10) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_ge : -(1 / 9 : ℝ) ≤ Real.log (9 / 10) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
    have h2 : Real.log (10 / 9) = -Real.log (9 / 10) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hx_bounds : ∀ i : Fin n, ∀ a ∈ actionSpace (Fin n), 0 < x i a ∧ x i a ≤ 4 := by
    intro i a ha
    refine ⟨mul_pos (hxBar i) (Real.rpow_pos_of_pos (hα0 i) _), ?_⟩
    have hexp_nonneg : 0 ≤ a i + ∑ j ∈ Finset.univ.erase i, w i j * a j :=
      add_nonneg ((mem_actionSpace_iff.mp ha) i).1
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw i j) ((mem_actionSpace_iff.mp ha) j).1)
    have hrpow_le : (9 / 10 : ℝ) ^ (a i + ∑ j ∈ Finset.univ.erase i, w i j * a j) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hexp_nonneg
    dsimp [x, simEmission, xBar, α]
    linarith
  have hpos_opt : ∀ a u, IsFirstBestOptimal x y θ b a u → ∀ i : Fin n, 0 < a i := by
    intro a u hopt i
    have haA := hopt.1.1.mem_actionSpace
    have hai := (mem_actionSpace_iff.mp haA) i
    by_contra hle0
    have ha0 : a i = 0 := le_antisymm (le_of_not_gt hle0) hai.1
    have hkkt := (isEDGNashEquilibrium_iff_kkt hcd hθ).mp hopt.1.1
    have hu_le := (hkkt.2 i).1 ha0
    have hu_nonneg : 0 ≤ u i := (mem_incentiveSpace_iff.mp hopt.1.2.1) i
    rw [hdc i a haA, ha0] at hu_le
    have havg0 := (havg_bounds i a haA).1
    have hxpos := (hx_bounds i a haA).1
    nlinarith [mul_neg_of_neg_of_pos hlog_neg hxpos]
  have hnonneg_min : ∀ a ∈ firstBestEquivFeasibleSet x y θ b,
      IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) a →
      ∀ i : Fin n, a i < 1 →
        0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a := by
    intro a ha hmin i hlt1
    have haA := (mem_firstBestEquivFeasibleSet_iff.mp ha).1
    by_contra hneg
    push Not at hneg
    have hcont_i : ContinuousWithinAt
        (fun z ↦ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i
          (Function.update a i z))
        (Set.Icc (0 : ℝ) 1) (a i) := by
      refine (hc_cont i (Function.update a i (a i)) (by simpa using haA)).comp ?_
        (fun z hz ↦ update_mem_actionSpace haA hz)
      refine Continuous.continuousWithinAt ?_
      exact continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji
          have hid : (fun z : ℝ ↦ Function.update a j z j) = id :=
            funext fun z ↦ Function.update_self j z a
          rw [hid]
          exact continuous_id
        · simp [hji, continuous_const]
    have hev_neg : ∀ᶠ z in 𝓝[Set.Icc (0 : ℝ) 1] (a i),
        partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i
          (Function.update a i z) < 0 :=
      hcont_i.eventually (gt_mem_nhds (by simpa using hneg))
    have hnhds_ne : (𝓝[Set.Ioo (a i) 1] (a i)).NeBot := left_nhdsWithin_Ioo_neBot hlt1
    have hev_ioo : ∀ᶠ z in 𝓝[Set.Ioo (a i) 1] (a i),
        partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i
          (Function.update a i z) < 0 :=
      hev_neg.filter_mono (nhdsWithin_mono (a i) fun z hz ↦
        Set.mem_Icc.mpr ⟨((mem_actionSpace_iff.mp haA) i).1.trans (Set.mem_Ioo.mp hz).1.le,
          (Set.mem_Ioo.mp hz).2.le⟩)
    have hex_z : ∃ z,
        partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i (Function.update a i z) < 0 ∧
          z ∈ Set.Ioo (a i) 1 :=
      (hev_ioo.and self_mem_nhdsWithin).exists
    rcases hex_z with ⟨z, hz_ioo, hz_neg⟩
    let a' : Fin n → ℝ := Function.update a i z
    have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨((mem_actionSpace_iff.mp haA) i).1.trans hz_neg.1.le, hz_neg.2.le⟩
    have ha'A : a' ∈ actionSpace (Fin n) := update_mem_actionSpace haA hz_icc
    have hlt_i : a i < a' i := by simpa [a'] using hz_neg.1
    have havg_ge : ∀ k : Fin n, avg k a ≤ avg k a' := by
      intro k
      dsimp [avg]
      split_ifs with hsum
      · exact le_rfl
      · have hW_pos : 0 < neighborWeightSum w k :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hw k j) (Ne.symm hsum)
        refine div_le_div_of_nonneg_right ?_ hW_pos.le
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k j)
        by_cases hji : j = i
        · subst hji; exact hlt_i.le
        · simp [a', hji]
    have herase_le1 : ∀ k : Fin n,
        ∑ j ∈ Finset.univ.erase k, w k j * a j ≤ ∑ j ∈ Finset.univ.erase k, w k j * a' j := by
      intro k
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k j)
      by_cases hji : j = i
      · subst hji; exact hlt_i.le
      · simp [a', hji]
    have hx_le : ∀ k : Fin n, x k a' ≤ x k a := by
      intro k
      dsimp [x, simEmission, xBar, α]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      have hk_ge : a k ≤ a' k := by
        by_cases hki : k = i
        · subst hki; exact hlt_i.le
        · simp [a', hki]
      have herk := herase_le1 k
      linarith
    have hxi_lt : x i a' < x i a := by
      dsimp [x, simEmission, xBar, α]
      refine mul_lt_mul_of_pos_left ?_ (by norm_num)
      refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
      have heri := herase_le1 i
      linarith
    have hrate_le : ∀ k : Fin n,
        firstBestEquivRate x y θ a' k ≤ firstBestEquivRate x y θ a k := by
      intro k
      by_cases hki : k = i
      · subst hki
        rw [firstBestEquivRate_def, max_eq_left (by simpa [a'] using hz_ioo.le)]
        exact firstBestEquivRate_nonneg x y θ a k
      · rw [firstBestEquivRate_def, firstBestEquivRate_def]
        refine max_le_max_left 0 ?_
        rw [hdc k a' ha'A, hdc k a haA]
        have ha'k : a' k = a k := Function.update_of_ne hki z a
        rw [ha'k]
        by_cases hik : i < k
        · have hk0 : k ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hik)
          have hk_pos_r : (0 : ℝ) < (k.val : ℝ) :=
            Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hk0)
          have hk_le9 : (k.val : ℝ) ≤ 9 := by
            have : k.val ≤ 9 := Nat.le_of_lt_succ (lt_of_lt_of_le k.isLt hn)
            exact_mod_cast this
          have havg_rel : avg k a' = avg k a + (z - a i) / (k.val : ℝ) := by
            rw [havg_eq_sum hk0 a', havg_eq_sum hk0 a]
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ j < k) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩
            have hsum_eq :
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), a' j =
                  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), a j) + (z - a i) := by
              rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
              have ha'i : a' i = z := Function.update_self i z a
              have her :
                  ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j < k)).erase i, a' j =
                    ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j < k)).erase i, a j :=
                Finset.sum_congr rfl fun j hj ↦
                  Function.update_of_ne (Finset.mem_erase.mp hj).1 z a
              rw [ha'i, her]
              ring
            rw [hsum_eq, add_div]
          have hi_er : i ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩
          have her_eq :
              ∑ j ∈ Finset.univ.erase k, w k j * a' j =
                (∑ j ∈ Finset.univ.erase k, w k j * a j) + (z - a i) := by
            rw [← Finset.add_sum_erase _ _ hi_er, ← Finset.add_sum_erase _ _ hi_er]
            have hwki : w k i = 1 := by simp [w, platoonWeight, hik]
            have ha'i : a' i = z := Function.update_self i z a
            have her :
                ∑ j ∈ (Finset.univ.erase k).erase i, w k j * a' j =
                  ∑ j ∈ (Finset.univ.erase k).erase i, w k j * a j :=
              Finset.sum_congr rfl fun j hj ↦ by
                dsimp only [a']
                rw [Function.update_of_ne (Finset.mem_erase.mp hj).1 z a]
            rw [hwki, ha'i, her]
            ring
          have hx_rel : x k a' = x k a * (9 / 10 : ℝ) ^ (z - a i) := by
            dsimp [x, simEmission, xBar, α]
            rw [ha'k, her_eq]
            have hexp :
                a k + ((∑ j ∈ Finset.univ.erase k, w k j * a j) + (z - a i)) =
                  (a k + ∑ j ∈ Finset.univ.erase k, w k j * a j) + (z - a i) := by ring
            rw [hexp, Real.rpow_add (by norm_num)]
            ring
          have hrpow_ge :
              1 + Real.log (9 / 10) * (z - a i) ≤ (9 / 10 : ℝ) ^ (z - a i) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
            linarith [Real.add_one_le_exp (Real.log (9 / 10) * (z - a i))]
          have hδ_pos : 0 < z - a i := sub_pos.mpr hz_neg.1
          have h1_sub : 1 - (9 / 10 : ℝ) ^ (z - a i) ≤ (1 / 9 : ℝ) * (z - a i) := by
            nlinarith
          have hx_diff : x k a - x k a' ≤ (4 / 9 : ℝ) * (z - a i) := by
            rw [hx_rel]
            have hxk_b := hx_bounds k a haA
            nlinarith
          have hem_inc :
              (1 / 5 : ℝ) * (Real.log (9 / 10) * x k a' - Real.log (9 / 10) * x k a) ≤
                (4 / 405 : ℝ) * (z - a i) := by
            have hrew_em :
                (1 / 5 : ℝ) * (Real.log (9 / 10) * x k a' - Real.log (9 / 10) * x k a) =
                  (1 / 5 : ℝ) * (-Real.log (9 / 10)) * (x k a - x k a') := by ring
            rw [hrew_em]
            have hx_ge_0 : 0 ≤ x k a - x k a' := sub_nonneg.mpr (hx_le k)
            nlinarith
          have hdiv_ge : (z - a i) / 9 ≤ (z - a i) / (k.val : ℝ) :=
            div_le_div_of_nonneg_left hδ_pos.le hk_pos_r hk_le9
          rw [havg_rel]
          linarith
        · have hwki : w k i = 0 := by simp [w, platoonWeight, hik]
          have her_eq :
              ∑ j ∈ Finset.univ.erase k, w k j * a' j =
                ∑ j ∈ Finset.univ.erase k, w k j * a j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hji : j = i
            · subst hji; simp [hwki]
            · dsimp only [a']; rw [Function.update_of_ne hji z a]
          have hxk_eq : x k a' = x k a := by
            dsimp [x, simEmission, xBar, α]
            rw [ha'k, her_eq]
          have havg_eq : avg k a' = avg k a := by
            dsimp [avg]
            have hnw_eq : neighborWeightedAction w k a' = neighborWeightedAction w k a := by
              rw [neighborWeightedAction_def, neighborWeightedAction_def]
              exact her_eq
            rw [hnw_eq]
          rw [hxk_eq, havg_eq]
    have ha'_feas : a' ∈ firstBestEquivFeasibleSet x y θ b := by
      refine mem_firstBestEquivFeasibleSet_iff.mpr ⟨ha'A, ?_⟩
      exact (Finset.sum_le_sum fun k _ ↦ hrate_le k).trans
        (mem_firstBestEquivFeasibleSet_iff.mp ha).2
    have htot_lt : totalEmissions x a' < totalEmissions x a :=
      Finset.sum_lt_sum (fun k _ ↦ hx_le k) ⟨i, Finset.mem_univ i, hxi_lt⟩
    exact lt_irrefl _ (lt_of_lt_of_le htot_lt (hmin ha'_feas))
  have hex_min : ∃ aMin ∈ firstBestEquivFeasibleSet x y θ b,
      IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) aMin := by
    obtain ⟨aOpt, uOpt, hopt_Opt⟩ := hfb
    have hne_eq : (firstBestEquivFeasibleSet x y θ b).Nonempty :=
      ⟨aOpt, mem_firstBestEquivFeasibleSet_of_mem_firstBestFeasibleSet hcd hθ hopt_Opt.1
        (hpos_opt aOpt uOpt hopt_Opt)⟩
    have hA_comp : IsCompact (actionSpace (Fin n)) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsum_cont : ContinuousOn (fun a ↦ ∑ i : Fin n, firstBestEquivRate x y θ a i)
        (actionSpace (Fin n)) :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.sup (hc_cont i)
    have hfeq_eq : firstBestEquivFeasibleSet x y θ b =
        actionSpace (Fin n) ∩ {a | ∑ i : Fin n, firstBestEquivRate x y θ a i ≤ b} := by
      ext a; simp [mem_firstBestEquivFeasibleSet_iff]
    have hfeq_comp : IsCompact (firstBestEquivFeasibleSet x y θ b) := by
      rw [hfeq_eq]
      exact hA_comp.of_isClosed_subset
        (hsum_cont.preimage_isClosed_of_isClosed hA_comp.isClosed isClosed_Iic)
        fun _ ha ↦ ha.1
    exact hfeq_comp.exists_isMinOn hne_eq
      ((continuousOn_finsetSum _ fun i _ ↦ hx_cont i).mono fun _ ha ↦ ha.1)
  have hiff_fb : ∀ aStar,
      (∃ uStar, IsFirstBestOptimal x y θ b aStar uStar) ↔
        aStar ∈ firstBestEquivFeasibleSet x y θ b ∧
          IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) aStar :=
    fun _ ↦ isFirstBestOptimal_iff_equiv_of_regular hcd hθ hfb hpos_opt hex_min hnonneg_min
  let aDiag : Fin n → ℝ := fun _ ↦ 1 / 24
  have haDiagA : aDiag ∈ actionSpace (Fin n) :=
    mem_actionSpace_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have haDiag_sb : aDiag ∈ secondBestFeasibleSet y b := by
    refine mem_secondBestFeasibleSet_iff.mpr ⟨haDiagA, ?_⟩
    have hrate : ∀ i : Fin n, secondBestRate y aDiag i = if i = 0 then 1 / 4 else 0 := by
      intro i
      rw [secondBestRate_def, hdy i aDiag haDiagA]
      by_cases hi0 : i = 0
      · subst hi0
        have hsum0 : neighborWeightSum w 0 = 0 := platoonWeightSum_zero n
        simp [avg, hsum0, aDiag]
        norm_num
      · rw [havg_eq_sum hi0 aDiag]
        have hcard : (Finset.univ.filter (fun j : Fin n ↦ j < i)).card = i.val := by
          have hbij : Finset.univ.filter (fun j : Fin n ↦ j < i) =
              (Finset.range i.val).attachFin fun m hm ↦
                lt_trans (Finset.mem_range.mp hm) i.isLt := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]
            exact Fin.lt_def
          rw [hbij, Finset.card_attachFin, Finset.card_range]
        have hi_ne : (i.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.val_ne_of_ne hi0)
        simp [aDiag, hcard, hi_ne, hi0]
    simp only [hrate, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b]
    norm_num
  have hyd_cont : ∀ i, ContinuousOn (fun a ↦ partialActionDeriv (y i) i a) (actionSpace (Fin n)) :=
    fun i ↦ simPartialActionDeriv_travelTime_continuousOn β γ yUnder hw i
  obtain ⟨aSB, haSB⟩ := exists_isSecondBestOptimal hx_cont hyd_cont ⟨aDiag, haDiag_sb⟩
  have hsb_upper : ∀ a ∈ secondBestFeasibleSet y b, ∀ i : Fin n,
      a i ≤ ((i.val : ℝ) + 1) / 12 := by
    intro a ha i
    obtain ⟨haA, hbud⟩ := mem_secondBestFeasibleSet_iff.mp ha
    have hrate_le_b : ∀ k : Fin n, secondBestRate y a k ≤ 1 / 2 := by
      intro k
      calc
        secondBestRate y a k ≤ ∑ j : Fin n, secondBestRate y a j :=
          Finset.single_le_sum (fun j _ ↦ secondBestRate_nonneg y a j) (Finset.mem_univ k)
        _ ≤ 1 / 2 := hbud
    have hdiff_le : ∀ k : Fin n, a k - avg k a ≤ 1 / 12 := by
      intro k
      have hk := hrate_le_b k
      rw [secondBestRate_def, hdy k a haA] at hk
      have hk' : 6 * (a k - avg k a) ≤ 1 / 2 := le_trans (le_max_right 0 _) hk
      linarith
    have hrec : ∀ (m : ℕ) (i : Fin n), i.val = m → a i ≤ ((m : ℝ) + 1) / 12 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i him
        by_cases hi0 : i = 0
        · subst hi0
          have hm0 : m = 0 := him.symm
          subst hm0
          have hd0 := hdiff_le 0
          have hsum0 : neighborWeightSum w 0 = 0 := platoonWeightSum_zero n
          simp [avg, hsum0] at hd0
          linarith
        · have hm_pos : 0 < m := him ▸ Fin.pos_iff_ne_zero.mpr hi0
          have havg_le : avg i a ≤ (m : ℝ) / 12 := by
            simp only [havg_eq_sum hi0 a, him]
            rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
            have hcard : (Finset.univ.filter (fun j : Fin n ↦ j < i)).card = m := by
              have hbij : Finset.univ.filter (fun j : Fin n ↦ j < i) =
                  (Finset.range m).attachFin fun r hr ↦
                    lt_trans (Finset.mem_range.mp hr) (him ▸ i.isLt) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                  Finset.mem_range, ← him]
                exact Fin.lt_def
              rw [hbij, Finset.card_attachFin, Finset.card_range]
            calc
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), a j
                  ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), ((m : ℝ) / 12) := by
                    refine Finset.sum_le_sum fun j hj ↦ ?_
                    have hlt : j.val < m := him ▸ (Finset.mem_filter.mp hj).2
                    have hle_ih := ih j.val hlt j rfl
                    have hcast : (j.val : ℝ) + 1 ≤ (m : ℝ) := by
                      exact_mod_cast Nat.succ_le_of_lt hlt
                    linarith
              _ = (m : ℝ) * ((m : ℝ) / 12) := by simp [hcard]
              _ = (m : ℝ) / 12 * (m : ℝ) := mul_comm _ _
          have hdi := hdiff_le i
          linarith
    exact hrec i.val i rfl
  have haSB_lt1 : ∀ i : Fin n, aSB i < 1 := by
    intro i
    have hle := hsb_upper aSB haSB.1 i
    have hlt12 : (i.val : ℝ) + 1 < 12 := by
      have : i.val + 1 ≤ 10 := Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt hn)
      have : ((i.val + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast this
      push_cast at this
      linarith
    linarith
  have haSB_0_gt : (1 / 54 : ℝ) < aSB 0 := by
    by_contra hle54
    push Not at hle54
    let Spos : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k ≠ 0 ∧ avg k aSB < aSB k
    by_cases hS_empty : Spos = ∅
    · have hle_avg : ∀ k : Fin n, k ≠ 0 → aSB k ≤ avg k aSB := by
        intro k hk0
        by_contra hlt
        push Not at hlt
        have hmem : k ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hlt⟩
        rw [hS_empty] at hmem
        exact Finset.notMem_empty k hmem
      have hk_le_0 : ∀ k : Fin n, aSB k ≤ aSB 0 := by
        have hrec0 : ∀ (m : ℕ) (k : Fin n), k.val = m → aSB k ≤ aSB 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro k hkm
            by_cases hk0 : k = 0
            · subst hk0; exact le_rfl
            · have hm_pos : 0 < m := hkm ▸ Fin.pos_iff_ne_zero.mpr hk0
              have havg_le : avg k aSB ≤ aSB 0 := by
                simp only [havg_eq_sum hk0 aSB, hkm]
                rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
                have hcard : (Finset.univ.filter (fun j : Fin n ↦ j < k)).card = m := by
                  have hbij : Finset.univ.filter (fun j : Fin n ↦ j < k) =
                      (Finset.range m).attachFin fun r hr ↦
                        lt_trans (Finset.mem_range.mp hr) (hkm ▸ k.isLt) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                      Finset.mem_range, ← hkm]
                    exact Fin.lt_def
                  rw [hbij, Finset.card_attachFin, Finset.card_range]
                calc
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), aSB j
                      ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), aSB 0 :=
                        Finset.sum_le_sum fun j hj ↦
                          ih j.val (hkm ▸ (Finset.mem_filter.mp hj).2) j rfl
                  _ = aSB 0 * (m : ℝ) := by simp [hcard, mul_comm]
              exact (hle_avg k hk0).trans havg_le
        exact fun k ↦ hrec0 k.val k rfl
      let a' : Fin n → ℝ := Function.update aSB 0 (1 / 36)
      have ha'A : a' ∈ actionSpace (Fin n) :=
        update_mem_actionSpace haSB.1.1 ⟨by norm_num, by norm_num⟩
      have havg_ge : ∀ k : Fin n, avg k aSB ≤ avg k a' := by
        intro k
        dsimp [avg]
        split_ifs with hsum
        · exact le_rfl
        · have hW_pos : 0 < neighborWeightSum w k :=
            lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hw k j) (Ne.symm hsum)
          refine div_le_div_of_nonneg_right ?_ hW_pos.le
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k j)
          by_cases hj0 : j = 0
          · subst hj0; simp [a']; linarith
          · simp [a', hj0]
      have ha'_feas : a' ∈ secondBestFeasibleSet y b := by
        refine mem_secondBestFeasibleSet_iff.mpr ⟨ha'A, ?_⟩
        have hrate : ∀ k : Fin n, secondBestRate y a' k = if k = 0 then 1 / 6 else 0 := by
          intro k
          rw [secondBestRate_def, hdy k a' ha'A]
          by_cases hk0 : k = 0
          · subst hk0
            have hsum0 : neighborWeightSum w 0 = 0 := platoonWeightSum_zero n
            simp [avg, hsum0, a']
            norm_num
          · have ha'k : a' k = aSB k := Function.update_of_ne hk0 (1 / 36) aSB
            have hle_k : a' k ≤ avg k a' := by
              rw [ha'k]
              exact (hle_avg k hk0).trans (havg_ge k)
            simp only [hk0, ↓reduceIte]
            exact max_eq_left (by linarith)
        simp only [hrate, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b]
        norm_num
      have herase_le2 : ∀ k : Fin n,
          ∑ j ∈ Finset.univ.erase k, w k j * aSB j ≤ ∑ j ∈ Finset.univ.erase k, w k j * a' j := by
        intro k
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k j)
        by_cases hj0 : j = 0
        · subst hj0; simp [a']; linarith
        · simp [a', hj0]
      have hx_le : ∀ k : Fin n, x k a' ≤ x k aSB := by
        intro k
        dsimp [x, simEmission, xBar, α]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
        have hk_ge : aSB k ≤ a' k := by
          by_cases hk0 : k = 0
          · subst hk0; simp [a']; linarith
          · simp [a', hk0]
        have herk := herase_le2 k
        linarith
      have hx0_lt : x 0 a' < x 0 aSB := by
        dsimp [x, simEmission, xBar, α]
        refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
        have her0 : ∀ b : Fin n → ℝ, ∑ j ∈ Finset.univ.erase (0 : Fin n), w 0 j * b j = 0 :=
          fun b ↦ Finset.sum_eq_zero fun j _ ↦ by simp [w, platoonWeight]
        rw [her0 a', her0 aSB]
        simp only [a', Function.update_self]
        linarith
      have htot_lt : totalEmissions x a' < totalEmissions x aSB :=
        Finset.sum_lt_sum (fun k _ ↦ hx_le k) ⟨0, Finset.mem_univ 0, hx0_lt⟩
      exact lt_irrefl _ (lt_of_lt_of_le htot_lt (haSB.2 ha'_feas))
    · have hS_ne : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let m : Fin n := Spos.max' hS_ne
      have hm_mem : m ∈ Spos := Finset.max'_mem Spos hS_ne
      obtain ⟨_, hm0, hm_gt⟩ := Finset.mem_filter.mp hm_mem
      have hm_pos : 0 < m.val := Fin.pos_iff_ne_zero.mpr hm0
      have hm_le9 : (m.val : ℝ) ≤ 9 := by
        have : m.val ≤ 9 := Nat.le_of_lt_succ (lt_of_lt_of_le m.isLt hn)
        exact_mod_cast this
      let ε : ℝ := min (1 / 36) ((aSB m - avg m aSB) / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos (sub_pos.mpr hm_gt))
      have hε_le1 : ε ≤ 1 / 36 := min_le_left _ _
      have hε_le2 : ε ≤ (aSB m - avg m aSB) / 2 := min_le_right _ _
      let a' : Fin n → ℝ := Function.update (Function.update aSB m (aSB m - ε)) 0 (aSB 0 + ε)
      have ha'0 : a' 0 = aSB 0 + ε := Function.update_self 0 _ _
      have ha'm : a' m = aSB m - ε := by
        simp only [a', Function.update_of_ne hm0, Function.update_self]
      have ha'_other : ∀ k : Fin n, k ≠ 0 → k ≠ m → a' k = aSB k := by
        intro k hk0 hkm
        simp only [a', Function.update_of_ne hk0, Function.update_of_ne hkm]
      have ha'A : a' ∈ actionSpace (Fin n) := by
        refine mem_actionSpace_iff.mpr fun k ↦ ?_
        by_cases hk0 : k = 0
        · subst hk0; rw [ha'0]
          exact ⟨by linarith [((mem_actionSpace_iff.mp haSB.1.1) 0).1], by linarith⟩
        · by_cases hkm : k = m
          · subst hkm; rw [ha'm]
            have havg_nn := (havg_bounds m aSB haSB.1.1).1
            exact ⟨by linarith, by linarith [((mem_actionSpace_iff.mp haSB.1.1) m).2]⟩
          · rw [ha'_other k hk0 hkm]
            exact (mem_actionSpace_iff.mp haSB.1.1) k
      have havg_rel : ∀ k : Fin n, k ≠ 0 →
          avg k a' =
            avg k aSB + (if k ≤ m then ε / (k.val : ℝ) else 0) := by
        intro k hk0
        rw [havg_eq_sum hk0 a', havg_eq_sum hk0 aSB]
        have hk_ne : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.val_ne_of_ne hk0)
        have h0_mem : (0 : Fin n) ∈ Finset.univ.filter (fun j : Fin n ↦ j < k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.pos_iff_ne_zero.mpr hk0⟩
        by_cases hkm : k ≤ m
        · simp only [hkm, ↓reduceIte]
          have hsum_eq :
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), a' j =
                (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), aSB j) + ε := by
            rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem, ha'0]
            have herase :
                ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j < k)).erase 0, a' j =
                  ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j < k)).erase 0, aSB j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj_lt : j < k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
              have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
              have hjm : j ≠ m := ne_of_lt (lt_of_lt_of_le hj_lt hkm)
              exact ha'_other j hj0 hjm
            rw [herase]
            ring
          rw [hsum_eq, add_div]
        · simp only [hkm, ↓reduceIte, add_zero]
          have hmk : m < k := lt_of_not_ge hkm
          have hm_in : m ∈ (Finset.univ.filter (fun j : Fin n ↦ j < k)).erase 0 :=
            Finset.mem_erase.mpr ⟨hm0, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk⟩⟩
          have hsum_eq :
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), a' j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), aSB j := by
            rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem,
              ← Finset.add_sum_erase _ _ hm_in, ← Finset.add_sum_erase _ _ hm_in, ha'0, ha'm]
            have herase :
                ∑ j ∈ ((Finset.univ.filter (fun j : Fin n ↦ j < k)).erase 0).erase m, a' j =
                  ∑ j ∈ ((Finset.univ.filter (fun j : Fin n ↦ j < k)).erase 0).erase m, aSB j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
              have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
              exact ha'_other j hj0 hjm
            rw [herase]
            ring
          rw [hsum_eq]
      have ha'_feas : a' ∈ secondBestFeasibleSet y b := by
        refine mem_secondBestFeasibleSet_iff.mpr ⟨ha'A, ?_⟩
        have hterm : ∀ k : Fin n,
            secondBestRate y a' k ≤
              secondBestRate y aSB k +
                (if k = 0 then 6 * ε else if k = m then -(6 * ε) else 0) := by
          intro k
          rw [secondBestRate_def, secondBestRate_def, hdy k a' ha'A, hdy k aSB haSB.1.1]
          by_cases hk0 : k = 0
          · subst hk0
            have hsum0 : neighborWeightSum w 0 = 0 := platoonWeightSum_zero n
            simp only [avg, hsum0, ↓reduceIte, sub_zero, ha'0]
            have hnn : 0 ≤ 6 * aSB 0 := by linarith [((mem_actionSpace_iff.mp haSB.1.1) 0).1]
            rw [max_eq_right (by linarith), max_eq_right hnn]
            linarith
          · simp only [hk0, ↓reduceIte]
            by_cases hkm : k = m
            · subst hkm
              simp only [↓reduceIte, ha'm]
              rw [havg_rel m hm0]
              simp only [le_rfl, ↓reduceIte]
              have hm_pos_r : (0 : ℝ) < (m.val : ℝ) := Nat.cast_pos.mpr hm_pos
              have hdiv_pos : 0 < ε / (m.val : ℝ) := div_pos hε_pos hm_pos_r
              have hdiv_le : ε / (m.val : ℝ) ≤ ε :=
                div_le_self hε_pos.le (by exact_mod_cast Nat.succ_le_of_lt hm_pos)
              rw [max_eq_right (by linarith)]
              linarith [le_max_right (0 : ℝ) (6 * (aSB m - avg m aSB))]
            · simp only [hkm, ↓reduceIte, add_zero]
              rw [ha'_other k hk0 hkm, havg_rel k hk0]
              split_ifs with hle
              · have hk_pos_r : (0 : ℝ) < (k.val : ℝ) :=
                  Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hk0)
                have hdiv_nn : 0 ≤ ε / (k.val : ℝ) := div_nonneg hε_pos.le hk_pos_r.le
                exact max_le_max_left 0 (by linarith)
              · rw [add_zero]
        have hsum_delta :
            ∑ k : Fin n, (if k = 0 then 6 * ε else if k = m then -(6 * ε) else 0) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩)]
          simp only [↓reduceIte, hm0]
          have hrest :
              ∑ k ∈ (Finset.univ.erase (0 : Fin n)).erase m,
                (if k = 0 then 6 * ε else if k = m then -(6 * ε) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            simp [hk0, hkm]
          rw [hrest]
          ring
        calc
          ∑ k : Fin n, secondBestRate y a' k
              ≤ ∑ k : Fin n, (secondBestRate y aSB k +
                  (if k = 0 then 6 * ε else if k = m then -(6 * ε) else 0)) :=
                Finset.sum_le_sum fun k _ ↦ hterm k
          _ = (∑ k : Fin n, secondBestRate y aSB k) + 0 := by
                rw [Finset.sum_add_distrib, hsum_delta]
          _ ≤ b := by linarith [haSB.1.2]
      have hnw0 : ∀ b, neighborWeightedAction w 0 b = 0 :=
        fun b ↦ Finset.sum_eq_zero fun j _ ↦ by simp [w, platoonWeight]
      have hnw_eq : ∀ {k : Fin n} (hk0 : k ≠ 0) (b : Fin n → ℝ),
          neighborWeightedAction w k b = avg k b * (k.val : ℝ) := by
        intro k hk0 b
        have hW : neighborWeightSum w k = (k.val : ℝ) := platoonWeightSum_eq_cast k
        have hW_ne : neighborWeightSum w k ≠ 0 := by
          rw [hW]; exact Nat.cast_ne_zero.mpr (Fin.val_ne_of_ne hk0)
        dsimp [avg]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW_ne, hW,
          div_mul_cancel₀ _ (by rw [← hW]; exact hW_ne)]
      have hx_le : ∀ k : Fin n, x k a' ≤ x k aSB := by
        intro k
        simp only [x, simEmission_def, xBar, α]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
        by_cases hk0 : k = 0
        · subst hk0
          simp only [hnw0, add_zero, ha'0]
          linarith
        · by_cases hkm : k = m
          · subst hkm
            have havgm := havg_rel m hm0
            simp only [le_rfl, ↓reduceIte] at havgm
            rw [ha'm, hnw_eq hm0 a', hnw_eq hm0 aSB, havgm]
            have hm_pos_r : (0 : ℝ) < (m.val : ℝ) := Nat.cast_pos.mpr hm_pos
            have h10_ge : (1 : ℝ) ≤ 10 / (m.val : ℝ) := (one_le_div hm_pos_r).mpr (by linarith)
            have hmul : (avg m aSB + ε / (m.val : ℝ)) * (m.val : ℝ) =
                avg m aSB * (m.val : ℝ) + ε := by
              rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hm_pos_r)]
            rw [hmul]
            nlinarith
          · have havgk := havg_rel k hk0
            rw [ha'_other k hk0 hkm, hnw_eq hk0 a', hnw_eq hk0 aSB, havgk]
            split_ifs with hle
            · have hk_pos_r : (0 : ℝ) < (k.val : ℝ) :=
                Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hk0)
              have hdiv_nn : 0 ≤ ε / (k.val : ℝ) := div_nonneg hε_pos.le hk_pos_r.le
              nlinarith
            · linarith
      have hx0_lt : x 0 a' < x 0 aSB := by
        simp only [x, simEmission_def, xBar, α]
        refine mul_lt_mul_of_pos_left ?_ (by norm_num)
        refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
        simp only [hnw0, add_zero, ha'0]
        linarith
      have htot_lt : totalEmissions x a' < totalEmissions x aSB :=
        Finset.sum_lt_sum (fun k _ ↦ hx_le k) ⟨0, Finset.mem_univ 0, hx0_lt⟩
      exact lt_irrefl _ (lt_of_lt_of_le htot_lt (haSB.2 ha'_feas))
  have haSB_pos : ∀ i : Fin n, 0 < aSB i := by
    intro i
    rcases i with ⟨m, hm⟩
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let i : Fin n := ⟨m, hm⟩
      by_cases hi0 : i = 0
      · have hm0_eq : m = 0 := congrArg Fin.val hi0
        subst hm0_eq
        exact lt_trans (by norm_num) haSB_0_gt
      · have hm_pos : 0 < m := Fin.pos_iff_ne_zero.mpr hi0
        have havg_pos : 0 < avg i aSB := by
          rw [havg_eq_sum hi0 aSB]
          refine div_pos (Finset.sum_pos (fun j hj ↦ ih j.val (Finset.mem_filter.mp hj).2 j.isLt)
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hm_pos⟩⟩) (Nat.cast_pos.mpr hm_pos)
        by_contra hle0
        have hai0 : aSB i = 0 :=
          le_antisymm (le_of_not_gt hle0) ((mem_actionSpace_iff.mp haSB.1.1) i).1
        let δ : ℝ := min (1 / 2) (avg i aSB)
        have hδ_pos : 0 < δ := lt_min (by norm_num) havg_pos
        have hδ_le_avg : δ ≤ avg i aSB := min_le_right _ _
        let a' : Fin n → ℝ := Function.update aSB i δ
        have ha'A : a' ∈ actionSpace (Fin n) :=
          update_mem_actionSpace haSB.1.1 ⟨hδ_pos.le, (min_le_left _ _).trans (by norm_num)⟩
        have hcoord_ge : ∀ j : Fin n, aSB j ≤ a' j := by
          intro j
          by_cases hji : j = i
          · rw [hji]; simp [a', hai0, hδ_pos.le]
          · simp [a', hji]
        have hnw_ge : ∀ k : Fin n,
            neighborWeightedAction w k aSB ≤ neighborWeightedAction w k a' := by
          intro k
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord_ge j) (hw k j)
        have havg_ge : ∀ k : Fin n, avg k aSB ≤ avg k a' := by
          intro k
          dsimp [avg]
          split_ifs with hsum
          · exact le_rfl
          · have hW_pos : 0 < neighborWeightSum w k :=
              lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hw k j) (Ne.symm hsum)
            exact div_le_div_of_nonneg_right (hnw_ge k) hW_pos.le
        have ha'_feas : a' ∈ secondBestFeasibleSet y b := by
          refine mem_secondBestFeasibleSet_iff.mpr ⟨ha'A, ?_⟩
          have hrate_le : ∀ k : Fin n, secondBestRate y a' k ≤ secondBestRate y aSB k := by
            intro k
            rw [secondBestRate_def, secondBestRate_def, hdy k a' ha'A, hdy k aSB haSB.1.1]
            by_cases hki : k = i
            · rw [hki]
              have havg_eq : avg i a' = avg i aSB := by
                rw [havg_eq_sum hi0 a', havg_eq_sum hi0 aSB]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
                exact Function.update_of_ne hne δ aSB
              have ha'i : a' i = δ := Function.update_self i δ aSB
              rw [ha'i, havg_eq, max_eq_left (by linarith)]
              exact le_max_left 0 _
            · have ha'k : a' k = aSB k := Function.update_of_ne hki δ aSB
              rw [ha'k]
              exact max_le_max_left 0 (by linarith [havg_ge k])
          exact (Finset.sum_le_sum fun k _ ↦ hrate_le k).trans haSB.1.2
        have hx_le : ∀ k : Fin n, x k a' ≤ x k aSB := by
          intro k
          simp only [x, simEmission_def, xBar, α]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          have hk_ge := hcoord_ge k
          have hnw_k := hnw_ge k
          nlinarith [hγ k]
        have hxi_lt : x i a' < x i aSB := by
          simp only [x, simEmission_def, xBar, α]
          refine mul_lt_mul_of_pos_left ?_ (by norm_num)
          refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
          have ha'i : a' i = δ := Function.update_self i δ aSB
          have hnw_i := hnw_ge i
          rw [ha'i, hai0]
          nlinarith [hγ i]
        have htot_lt : totalEmissions x a' < totalEmissions x aSB :=
          Finset.sum_lt_sum (fun k _ ↦ hx_le k) ⟨i, Finset.mem_univ i, hxi_lt⟩
        exact lt_irrefl _ (lt_of_lt_of_le htot_lt (haSB.2 ha'_feas))
  have hic := isIncentiveCompatible_of_secondBestOptimal hcd hdec haSB
  have hle : ∀ i, firstBestEquivRate x y θ aSB i ≤ secondBestRate y aSB i :=
    fun i ↦ firstBestEquivRate_le_secondBestRate hcd hdec hθ haSB.1.1 i
  have h0_pos : 0 < firstBestEquivRate x y θ aSB 0 := by
    rw [firstBestEquivRate_def, hdc 0 aSB haSB.1.1]
    have hsum0 : neighborWeightSum w 0 = 0 := platoonWeightSum_zero n
    simp only [avg, hsum0, ↓reduceIte, sub_zero]
    have hx0_le : x 0 aSB ≤ 4 := (hx_bounds 0 aSB haSB.1.1).2
    have hprod : -(4 / 9 : ℝ) ≤ Real.log (9 / 10) * x 0 aSB := by
      have hpos0 := (hx_bounds 0 aSB haSB.1.1).1
      nlinarith
    exact lt_max_of_lt_right (by linarith)
  have h0_lt : firstBestEquivRate x y θ aSB 0 < secondBestRate y aSB 0 := by
    rw [firstBestEquivRate_def, secondBestRate_def, hdc 0 aSB haSB.1.1, hdy 0 aSB haSB.1.1]
    have hsum0 : neighborWeightSum w 0 = 0 := platoonWeightSum_zero n
    simp only [avg, hsum0, ↓reduceIte, sub_zero]
    have hx0_pos := (hx_bounds 0 aSB haSB.1.1).1
    have hprod_neg : Real.log (9 / 10) * x 0 aSB < 0 := mul_neg_of_neg_of_pos hlog_neg hx0_pos
    exact max_lt (by linarith [le_max_right (0 : ℝ) (6 * aSB 0)])
      (by linarith [le_max_right (0 : ℝ) (6 * aSB 0)])
  have hcomp : ∀ aStar ∈ edgEquilibriumSet x y θ (secondBestRate y aSB), ∀ i, aSB i ≤ aStar i :=
    fun aStar haStar i ↦
      sim_all_edgNashEquilibrium_ge_of_secondBest hxBar hα0 hα_lt1 hβ hw hθ
        (fun _ ↦ by norm_num) haSB.1.1 haStar i
  exact ⟨hpos, hcd, hdec, hne, hfb, hiff_fb,
    ⟨aSB, haSB, hic, fun i ↦ ⟨haSB_pos i, haSB_lt1 i⟩, h0_pos, h0_lt, hle, hcomp⟩⟩

/-- Concrete 2-driver Section 6 directed platoon instance (`xBar = 4`, `yUnder = 1`, `α = 9/10`,
`β = 3`, `γ = 10`, `θ = 1/5`, `w_{10} = 1`, budget `b = 1/2`) jointly inhabiting every main
theorem: Nash equilibrium existence, first-best optimality, repaired Theorem 1 single-level
equivalence, strictly interior second-best optimality, incentive compatibility, strictly positive
incentive rates `0 < firstBestEquivRate < secondBestRate`, and universal Nash equilibrium
compliance `∀ aStar ∈ edgEquilibriumSet ..., ∀ i, aSB i ≤ aStar i`. -/
theorem twoDriverSim_joint_nonvacuity : PlatoonSimJointNonvacuityProp 2 :=
  platoon_sim_joint_nonvacuity 2 (by norm_num)

/-- Concrete 10-driver Section 6 directed platoon instance (`xBar = 4`, `yUnder = 1`, `α = 9/10`,
`β = 3`, `γ = 10`, `θ = 1/5`, `w_{ij} = 1` for `j < i`, budget `b = 1/2`) jointly inhabiting
every main theorem, including repaired Theorem 1 single-level equivalence, strictly interior
second-best optimality, strictly positive incentive rates, and universal Nash equilibrium
compliance. -/
theorem tenDriverSim_joint_nonvacuity : PlatoonSimJointNonvacuityProp 10 :=
  platoon_sim_joint_nonvacuity 10 (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2410_07952
