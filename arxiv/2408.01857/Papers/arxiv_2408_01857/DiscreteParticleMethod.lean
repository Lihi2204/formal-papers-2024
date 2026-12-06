module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import PaperLib.MeasureTheory.OptimalTransport.DisplacementDifferentiability
public import TauCeti.Probability.Process.EmpiricalMeasure
public import Mathlib.Data.Int.Interval
import Papers.arxiv_2408_01857.OptimalTransportBackground

/-!
# Discrete Particle Linearized Optimal Transport Euler Method

This module formalizes Section 4 of Karris, Nikitopoulos, Kevrekidis, Lee, and Cloninger,
*Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle Systems*,
`arXiv:2408.01857` (2025-11-16):

1. **Discrete empirical OT finite-difference Euler step**:
   `empiricalParticlesMeasure`, `discreteOptimalPermMap` (with Kantorovich optimality via
   `optimalEmpiricalPerm`), `discreteFinDiffVF` (`eqn:discrete-findif-vf`), and
   `discreteEulerOneStep` (`eqn:wp-findif-euler-onestep`), proving
   `discreteEulerOneStep_eq_empiricalParticlesMeasure`.
2. **Small-step identity permutation theorem**:
   `optimalEmpiricalPerm_eq_one_of_dist_lt` and `small_step_identity_perm_of_continuous`,
   establishing that for well-separated continuous particle trajectories, sufficiently small step
   sizes force `optimalEmpiricalPerm` to be the identity permutation `1`, reducing
   `discreteFinDiffVF` to the particle-wise difference quotient.
3. **Diffusion simulator oracle**:
   `discreteDiffusionOracleStep` and `discreteDiffusionOracleMeasure`
   (`eqn:discrete-diffusion-simulator-oracle`).
4. **Centered-difference statistical averaging**:
   `centeredAvgForwardBackwardVF`, `centeredDiffVF`, `centeredDiffVF_eq_avg`, and
   `centeredParticleVF`.
5. **Discrete LOT macro-micro algorithm and source discrepancy checks**:
   `runMicroSteps`, `discreteLOTLoop`, `discreteLOTFinal`, `discreteLOTTime`,
   `discreteLOTFinal_microSteps`, together with `tangentPushforward_one_ne_of_dirac`,
   `tangentPushforward_one_ne_const`, and `algorithm_loop_Icc_card_ne`.

## Main declarations

* `Papers.arxiv_2408_01857.empiricalParticlesMeasure`,
  `Papers.arxiv_2408_01857.discreteOptimalPermMap`,
  `Papers.arxiv_2408_01857.discreteFinDiffVF`,
  `Papers.arxiv_2408_01857.discreteEulerOneStep`,
  `Papers.arxiv_2408_01857.discreteEulerOneStep_eq_empiricalParticlesMeasure`
* `Papers.arxiv_2408_01857.optimalEmpiricalPerm_eq_one_of_dist_lt`,
  `Papers.arxiv_2408_01857.small_step_identity_perm_of_continuous`
* `Papers.arxiv_2408_01857.discreteDiffusionOracleStep`,
  `Papers.arxiv_2408_01857.discreteDiffusionOracleMeasure`
* `Papers.arxiv_2408_01857.centeredAvgForwardBackwardVF`,
  `Papers.arxiv_2408_01857.centeredDiffVF_eq_avg`,
  `Papers.arxiv_2408_01857.centeredParticleVF`
* `Papers.arxiv_2408_01857.discreteLOTLoop`, `Papers.arxiv_2408_01857.discreteLOTFinal`,
  `Papers.arxiv_2408_01857.discreteLOTFinal_microSteps`,
  `Papers.arxiv_2408_01857.tangentPushforward_one_ne_of_dirac`,
  `Papers.arxiv_2408_01857.tangentPushforward_one_ne_const`,
  `Papers.arxiv_2408_01857.algorithm_loop_Icc_card_ne`,
  `Papers.arxiv_2408_01857.discreteLOTLoop_Icc_discrepancy`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L743–995`, §4):
  `eqn:discrete-findif-vf`, `eqn:wp-findif-euler-onestep`,
  `eqn:discrete-diffusion-simulator-oracle`, §4.1–§4.3, Table 1, and Figure 1.

## Formalization Notes

* `L956`, `L968` (§4.3 algorithm): omitted factor `H` in Step 2(c) and off-by-one loop range
  `0..N_T` vs `N_T` Euler steps; disproved and repaired cleanly
  (`README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2408_01857

section EmpiricalParticleEuler

/-- Empirical probability measure `μ^N := N⁻¹ ∑ᵢ δ_{xᵢ}` of an `N`-particle configuration in the
quadratic Wasserstein space `P₂(E)`. -/
@[nolint defsWithUnderscore]
def empiricalParticlesMeasure {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (x : Fin N → E) : TauCeti.WassersteinSpace 2 E :=
  MeasureTheory.empiricalMeasureToWassersteinSpace 2 x

/-- Definitional equation for `empiricalParticlesMeasure`. -/
theorem empiricalParticlesMeasure_def {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (x : Fin N → E) :
    empiricalParticlesMeasure x = MeasureTheory.empiricalMeasureToWassersteinSpace 2 x := by
  rfl

/-- Underlying `ProbabilityMeasure` of `empiricalParticlesMeasure x`. -/
@[simp]
theorem coe_empiricalParticlesMeasure {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (x : Fin N → E) :
    (empiricalParticlesMeasure x : ProbabilityMeasure E) =
      TauCeti.Probability.empiricalMeasureOfFintype x :=
  MeasureTheory.coe_empiricalMeasureToWassersteinSpace 2 x

/-- Underlying `Measure` of `empiricalParticlesMeasure x`. -/
theorem toMeasure_empiricalParticlesMeasure {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (x : Fin N → E) :
    ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E) =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) := by
  simp

/-- Canonical discrete optimal transport map `T_{μ_x}^{μ_y}` induced by
`MeasureTheory.optimalEmpiricalPerm x y`, mapping `x i ↦ y (optimalEmpiricalPerm x y i)` when `x`
is injective and acting as the identity outside `Set.range x`. -/
@[nolint defsWithUnderscore]
def discreteOptimalPermMap {N : ℕ} {E : Type*} [EDist E]
    (x y : Fin N → E) (z : E) : E :=
  have := Classical.propDecidable (∃ i : Fin N, x i = z)
  if h : ∃ i : Fin N, x i = z then
    y (MeasureTheory.optimalEmpiricalPerm x y (Classical.choose h))
  else z

/-- Definitional equation for `discreteOptimalPermMap`. -/
theorem discreteOptimalPermMap_def {N : ℕ} {E : Type*} [EDist E]
    (x y : Fin N → E) :
    discreteOptimalPermMap x y = fun z ↦
      have := Classical.propDecidable (∃ i : Fin N, x i = z)
      if h : ∃ i : Fin N, x i = z then
        y (MeasureTheory.optimalEmpiricalPerm x y (Classical.choose h))
      else z := by
  rfl

/-- When `x` is injective, `discreteOptimalPermMap x y` maps `x i` to
`y (MeasureTheory.optimalEmpiricalPerm x y i)`. -/
@[simp]
theorem discreteOptimalPermMap_apply {N : ℕ} {E : Type*} [EDist E]
    {x : Fin N → E} (hx : Function.Injective x) (y : Fin N → E) (i : Fin N) :
    discreteOptimalPermMap x y (x i) = y (MeasureTheory.optimalEmpiricalPerm x y i) := by
  classical
  have hex : ∃ j : Fin N, x j = x i := ⟨i, rfl⟩
  rw [discreteOptimalPermMap_def]
  dsimp only
  rw [dite_eq_left hex, hx (Classical.choose_spec hex)]

/-- Outside `Set.range x`, `discreteOptimalPermMap x y` fixes `z`. -/
@[simp]
theorem discreteOptimalPermMap_apply_of_notMem_range {N : ℕ} {E : Type*} [EDist E]
    (x y : Fin N → E) {z : E} (hz : z ∉ Set.range x) :
    discreteOptimalPermMap x y z = z := by
  classical
  have hno : ¬∃ i : Fin N, x i = z := fun ⟨i, hi⟩ ↦ hz ⟨i, hi⟩
  rw [discreteOptimalPermMap_def]
  dsimp only
  exact dite_eq_right hno

/-- `discreteOptimalPermMap x y` is Borel measurable whenever singletons are measurable. -/
theorem measurable_discreteOptimalPermMap {N : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [EDist E] (x y : Fin N → E) :
    Measurable (discreteOptimalPermMap x y) := by
  classical
  intro A hA
  have hpre : discreteOptimalPermMap x y ⁻¹' A =
      ((Set.range x)ᶜ ∩ A) ∪ {z ∈ Set.range x | discreteOptimalPermMap x y z ∈ A} := by
    ext z
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hz : z ∈ Set.range x
    · simp [hz]
    · simp [hz]
  rw [hpre]
  have hrange : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
  have hfin : Set.Finite {z ∈ Set.range x | discreteOptimalPermMap x y z ∈ A} :=
    (Set.finite_range x).subset fun _ h ↦ h.1
  exact (hrange.compl.inter hA).union hfin.measurableSet

/-- When `x` is injective, `discreteOptimalPermMap x y` pushes `empiricalParticlesMeasure x`
forward to `empiricalParticlesMeasure y`. -/
theorem discreteOptimalPermMap_hasLaw {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] {x : Fin N → E} (hx : Function.Injective x) (y : Fin N → E) :
    HasLaw (discreteOptimalPermMap x y)
      ((empiricalParticlesMeasure y : ProbabilityMeasure E) : Measure E)
      ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E) := by
  have hm : Measurable (discreteOptimalPermMap x y) := measurable_discreteOptimalPermMap x y
  refine ⟨hm.aemeasurable, ?_⟩
  rw [toMeasure_empiricalParticlesMeasure, toMeasure_empiricalParticlesMeasure]
  have hmap := TauCeti.Probability.map_empiricalMeasureOfFintype hm x
  have hcoe := congrArg (fun ν : ProbabilityMeasure E ↦ (ν : Measure E)) hmap
  rw [ProbabilityMeasure.toMeasure_map] at hcoe
  have hcomp : discreteOptimalPermMap x y ∘ x = y ∘ MeasureTheory.optimalEmpiricalPerm x y :=
    funext fun i ↦ discreteOptimalPermMap_apply hx y i
  rw [hcoe, hcomp]
  exact congrArg (fun ν : ProbabilityMeasure E ↦ (ν : Measure E))
    (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv
      (MeasureTheory.optimalEmpiricalPerm x y) y)

/-- When `x` is injective, `discreteOptimalPermMap x y` is a Kantorovich optimal transport map
from `empiricalParticlesMeasure x` to `empiricalParticlesMeasure y` for the quadratic cost
`‖x - y‖² / 2`. -/
theorem discreteOptimalPermMap_isKantorovichOptimal {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {x : Fin N → E} (hx : Function.Injective x) (y : Fin N → E) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E)
      ((empiricalParticlesMeasure y : ProbabilityMeasure E) : Measure E)
      (discreteOptimalPermMap x y) := by
  have hσ_eq : ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E) =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) :=
    toMeasure_empiricalParticlesMeasure x
  have hμ_eq : ((empiricalParticlesMeasure y : ProbabilityMeasure E) : Measure E) =
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E) :=
    toMeasure_empiricalParticlesMeasure y
  have hm : Measurable (discreteOptimalPermMap x y) := measurable_discreteOptimalPermMap x y
  have hlaw : HasLaw (discreteOptimalPermMap x y)
      ((empiricalParticlesMeasure y : ProbabilityMeasure E) : Measure E)
      ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E) :=
    discreteOptimalPermMap_hasLaw hx y
  let cHalf : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hcost_eq : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
      fun z ↦ (2 : ℝ≥0∞) * cHalf z := funext fun z ↦
    TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two z
  have h2_map : (2 : ℝ≥0∞) * TauCeti.transportMapCost cHalf
      ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E)
      (discreteOptimalPermMap x y) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        edist (x i) (y (MeasureTheory.optimalEmpiricalPerm x y i)) ^ 2 := by
    rw [TauCeti.transportMapCost_def, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    have heq : (fun z ↦ (2 : ℝ≥0∞) * cHalf (z, discreteOptimalPermMap x y z)) =
        fun z ↦ edist z (discreteOptimalPermMap x y z) ^ 2 := by
      funext z
      have hz := congrFun hcost_eq (z, discreteOptimalPermMap x y z)
      rw [ENNReal.rpow_two] at hz
      exact hz.symm
    simp_rw [heq]
    have hl := TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := x)
      (f := fun z ↦ edist z (discreteOptimalPermMap x y z) ^ 2)
      ((measurable_edist.comp (measurable_id.prodMk hm)).pow_const 2)
    rw [hσ_eq, hl, Fintype.card_fin]
    refine congrArg ((N : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [discreteOptimalPermMap_apply hx y i]
  have h2_cost : (2 : ℝ≥0∞) * TauCeti.transportCost cHalf
      ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E)
      ((empiricalParticlesMeasure y : ProbabilityMeasure E) : Measure E) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        edist (x i) (y (MeasureTheory.optimalEmpiricalPerm x y i)) ^ 2 := by
    rw [← TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]
    have hc2 : (fun z : E × E ↦ (2 : ℝ≥0∞) * cHalf z) =
        fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
      funext z
      rw [ENNReal.toReal_ofNat]
      exact (congrFun hcost_eq z).symm
    simp_rw [hc2]
    rw [← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ENNReal.rpow_two, hσ_eq, hμ_eq,
      MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq x y,
      ← MeasureTheory.optimalEmpiricalPerm_cost_eq x y]
  exact ⟨hlaw, (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1
    (h2_map.trans h2_cost.symm)⟩

/-- Exact squared `2`-Wasserstein distance between two uniform `N`-particle empirical measures
evaluated at `MeasureTheory.optimalEmpiricalPerm x y`. -/
theorem dist_empiricalParticlesMeasure_sq_eq {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (x y : Fin N → E) :
    dist (empiricalParticlesMeasure x) (empiricalParticlesMeasure y) ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y (MeasureTheory.optimalEmpiricalPerm x y i)‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hed : edist (empiricalParticlesMeasure x) (empiricalParticlesMeasure y) ^ 2 =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖x i - y (MeasureTheory.optimalEmpiricalPerm x y i)‖ ^ 2) := by
    rw [TauCeti.WassersteinSpace.edist_def, toMeasure_empiricalParticlesMeasure,
      toMeasure_empiricalParticlesMeasure,
      MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq x y,
      ← MeasureTheory.optimalEmpiricalPerm_cost_eq x y,
      ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine congrArg ((N : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [dist_edist, ← ENNReal.toReal_pow, hed, ENNReal.toReal_ofReal (by positivity)]

/-- Discrete Wasserstein-2 distance formula in terms of `discreteOptimalPermMap x y` when `x` is
injective. -/
theorem dist_empiricalParticlesMeasure_eq {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {x : Fin N → E} (hx : Function.Injective x)
    (y : Fin N → E) :
    dist (empiricalParticlesMeasure x) (empiricalParticlesMeasure y) =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - discreteOptimalPermMap x y (x i)‖ ^ 2) := by
  have hsq : dist (empiricalParticlesMeasure x) (empiricalParticlesMeasure y) ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - discreteOptimalPermMap x y (x i)‖ ^ 2 := by
    simpa [discreteOptimalPermMap_apply hx] using dist_empiricalParticlesMeasure_sq_eq x y
  rw [← hsq, Real.sqrt_sq dist_nonneg]

/-- Discrete optimal-transport finite-difference velocity field
`v^{h,N}(z) := h⁻¹ • (T_{μ_x}^{μ_y}(z) - z)` (`eqn:discrete-findif-vf`). -/
@[nolint defsWithUnderscore]
def discreteFinDiffVF {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (x y : Fin N → E) (z : E) : E :=
  h⁻¹ • (discreteOptimalPermMap x y z - z)

/-- Definitional equation for `discreteFinDiffVF`. -/
theorem discreteFinDiffVF_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (x y : Fin N → E) :
    discreteFinDiffVF h x y = fun z ↦ h⁻¹ • (discreteOptimalPermMap x y z - z) := by
  rfl

/-- Pointwise evaluation of `discreteFinDiffVF`. -/
@[simp]
theorem discreteFinDiffVF_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (x y : Fin N → E) (z : E) :
    discreteFinDiffVF h x y z = h⁻¹ • (discreteOptimalPermMap x y z - z) := by
  rfl

/-- When `x` is injective, `discreteFinDiffVF h x y` evaluates on particle `x i` to the optimal
permutation displacement quotient (`eqn:discrete-findif-vf`). -/
theorem discreteFinDiffVF_apply_particle {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ} {x : Fin N → E}
    (hx : Function.Injective x) (y : Fin N → E) (i : Fin N) :
    discreteFinDiffVF h x y (x i) = h⁻¹ • (y (MeasureTheory.optimalEmpiricalPerm x y i) - x i) := by
  rw [discreteFinDiffVF_apply, discreteOptimalPermMap_apply hx y i]

/-- Borel measurability of `discreteFinDiffVF h x y`. -/
theorem measurable_discreteFinDiffVF {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (h : ℝ) (x y : Fin N → E) :
    Measurable (discreteFinDiffVF h x y) := by
  rw [discreteFinDiffVF_def]
  exact ((measurable_discreteOptimalPermMap x y).sub measurable_id).const_smul h⁻¹

private lemma memLp_two_empirical {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] (x : Fin N → E) (f : E → E) :
    MemLp f 2 ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E) := by
  classical
  rw [toMeasure_empiricalParticlesMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  have hinv : ((N : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simp [MemLp]
  · intro i s hi ih
    rw [Finset.sum_insert hi]
    exact ((memLp_dirac eNorm_lt_top).smul_measure hinv).add_measure ih

/-- Every discrete OT finite-difference field belongs to `L²(μ_x)` without particle injectivity or
step-size nondegeneracy assumptions. -/
theorem discreteFinDiffVF_memLp {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : ℝ) (x y : Fin N → E) :
    MemLp (discreteFinDiffVF h x y) 2
      ((empiricalParticlesMeasure x : ProbabilityMeasure E) : Measure E) :=
  memLp_two_empirical x (discreteFinDiffVF h x y)

/-- One-step discrete optimal-transport Euler update `(id + H v^{h,N})_# μ_x` in `P₂(E)`
(`eqn:wp-findif-euler-onestep`). -/
@[nolint defsWithUnderscore]
def discreteEulerOneStep {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (h H : ℝ) (x y : Fin N → E) :
    TauCeti.WassersteinSpace 2 E :=
  MeasureTheory.tangentPushforward (empiricalParticlesMeasure x) (discreteFinDiffVF h x y) H

/-- Definitional equation for `discreteEulerOneStep`. -/
theorem discreteEulerOneStep_def {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (h H : ℝ) (x y : Fin N → E) :
    discreteEulerOneStep h H x y = MeasureTheory.tangentPushforward
      (empiricalParticlesMeasure x) (discreteFinDiffVF h x y) H := by
  rfl

/-- Exact pushforward identity for `discreteEulerOneStep` (`eqn:wp-findif-euler-onestep`):
`(id + H v^{h,N})_# μ_x` equals the empirical measure of the Euler-updated particles. -/
theorem discreteEulerOneStep_eq_empiricalParticlesMeasure {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (h H : ℝ) (x y : Fin N → E) :
    discreteEulerOneStep h H x y =
      empiricalParticlesMeasure (fun i ↦ x i + H • discreteFinDiffVF h x y (x i)) := by
  have hm : Measurable (fun z : E ↦ z + H • discreteFinDiffVF h x y z) :=
    measurable_id.add ((measurable_discreteFinDiffVF h x y).const_smul H)
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [discreteEulerOneStep_def,
    MeasureTheory.coe_tangentPushforward_of_memLp _ _ (discreteFinDiffVF_memLp h x y) H,
    toMeasure_empiricalParticlesMeasure, toMeasure_empiricalParticlesMeasure]
  have hmap := TauCeti.Probability.map_empiricalMeasureOfFintype hm x
  have hcoe := congrArg (fun ν : ProbabilityMeasure E ↦ (ν : Measure E)) hmap
  rw [ProbabilityMeasure.toMeasure_map] at hcoe
  exact hcoe

/-- When `x` is injective, `discreteEulerOneStep` equals the empirical measure of particles moved
along `y (optimalEmpiricalPerm x y i) - x i`. -/
theorem discreteEulerOneStep_eq_empiricalParticlesMeasure_of_injective {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (h H : ℝ) {x : Fin N → E} (hx : Function.Injective x)
    (y : Fin N → E) :
    discreteEulerOneStep h H x y = empiricalParticlesMeasure
      (fun i ↦ x i + H • (h⁻¹ • (y (MeasureTheory.optimalEmpiricalPerm x y i) - x i))) := by
  rw [discreteEulerOneStep_eq_empiricalParticlesMeasure]
  simp_rw [discreteFinDiffVF_apply_particle hx]

end EmpiricalParticleEuler

section SmallStepIdentityPerm

/-- Under `δ`-separation of `x` and `< δ / 2` displacement `y` from `x`, every non-identity
permutation `σ ≠ 1` has strictly larger squared Euclidean transport cost than the identity. -/
theorem sum_dist_sq_lt_of_dist_lt {N : ℕ} {E : Type*} [PseudoMetricSpace E]
    {x y : Fin N → E} {δ : ℝ} (hδ : 0 < δ)
    (hx_sep : ∀ i j : Fin N, i ≠ j → δ ≤ dist (x i) (x j))
    (hyx : ∀ i : Fin N, dist (y i) (x i) < δ / 2)
    {σ : Equiv.Perm (Fin N)} (hσ : σ ≠ 1) :
    ∑ i : Fin N, dist (x i) (y i) ^ 2 < ∑ i : Fin N, dist (x i) (y (σ i)) ^ 2 := by
  have hex : ∃ i : Fin N, σ i ≠ i := by
    by_contra hfix
    push Not at hfix
    exact hσ (Equiv.ext hfix)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpt : ∀ i : Fin N, σ i ≠ i → dist (x i) (y i) ^ 2 < dist (x i) (y (σ i)) ^ 2 := by
    intro i hne
    have hsep : δ ≤ dist (x i) (x (σ i)) := hx_sep i (σ i) hne.symm
    have htri : dist (x i) (x (σ i)) ≤ dist (x i) (y (σ i)) + dist (y (σ i)) (x (σ i)) :=
      dist_triangle _ _ _
    have h1 : dist (x i) (y i) < δ / 2 := by rw [dist_comm]; exact hyx i
    have h2 : δ / 2 < dist (x i) (y (σ i)) := by linarith [hyx (σ i)]
    exact sq_lt_sq' (by linarith [dist_nonneg (x := x i) (y := y i), h2]) (h1.trans h2)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hpt i₀ hi₀⟩
  by_cases hsi : σ i = i
  · rw [hsi]
  · exact (hpt i hsi).le

/-- **Small-step identity permutation lemma**: if particles `x` are `δ`-separated (`δ > 0`) and
each target `y i` lies within `δ / 2` of `x i`, then
`MeasureTheory.optimalEmpiricalPerm x y = 1`. -/
theorem optimalEmpiricalPerm_eq_one_of_dist_lt {N : ℕ} {E : Type*} [PseudoMetricSpace E]
    {x y : Fin N → E} {δ : ℝ} (hδ : 0 < δ)
    (hx_sep : ∀ i j : Fin N, i ≠ j → δ ≤ dist (x i) (x j))
    (hyx : ∀ i : Fin N, dist (y i) (x i) < δ / 2) :
    MeasureTheory.optimalEmpiricalPerm x y = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact Subsingleton.elim _ 1
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  by_contra hne
  let τ : Equiv.Perm (Fin N) := MeasureTheory.optimalEmpiricalPerm x y
  have hlt_real :
      ∑ i : Fin N, dist (x i) (y i) ^ 2 < ∑ i : Fin N, dist (x i) (y (τ i)) ^ 2 :=
    sum_dist_sq_lt_of_dist_lt hδ hx_sep hyx hne
  have hsum_eq : ∀ σ : Equiv.Perm (Fin N),
      ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2 =
        ENNReal.ofReal (∑ i : Fin N, dist (x i) (y (σ i)) ^ 2) := fun σ ↦ by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  have hlt_ennreal :
      ∑ i : Fin N, edist (x i) (y ((1 : Equiv.Perm (Fin N)) i)) ^ 2 <
        ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 := by
    rw [hsum_eq 1, hsum_eq τ]
    simp only [Equiv.Perm.one_apply]
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans_lt hlt_real)).2 hlt_real
  have hinv_pos : (0 : ℝ≥0∞) < (N : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top N)
  have hinv_top : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hNpos.ne')
  have hcost_lt :
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y ((1 : Equiv.Perm (Fin N)) i)) ^ 2 <
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 :=
    ENNReal.mul_lt_mul_right hinv_pos.ne' hinv_top hlt_ennreal
  have hmin_le :
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 ≤
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y ((1 : Equiv.Perm (Fin N)) i)) ^ 2 := by
    rw [MeasureTheory.optimalEmpiricalPerm_cost_eq x y]
    exact iInf_le _ 1
  exact not_lt_of_ge hmin_le hcost_lt

/-- Filter version of the small-`h` identity permutation result: for any pairwise distinct base
configuration `x₀` and family `y a → x₀` along a filter `l`, eventually `optimalEmpiricalPerm` is
`1` and `discreteFinDiffVF`/`discreteEulerOneStep` reduce to the particle-wise formulas. -/
theorem small_step_identity_perm_of_tendsto {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {α : Type*} {l : Filter α}
    {x₀ : Fin N → E} (hx₀ : Function.Injective x₀)
    {y : α → Fin N → E} (hStep : α → ℝ) (H : ℝ)
    (hy : ∀ i : Fin N, Tendsto (fun a ↦ y a i) l (𝓝 (x₀ i))) :
    ∀ᶠ a in l,
      MeasureTheory.optimalEmpiricalPerm x₀ (y a) = 1 ∧
      (∀ i : Fin N, discreteFinDiffVF (hStep a) x₀ (y a) (x₀ i) =
        (hStep a)⁻¹ • (y a i - x₀ i)) ∧
      discreteEulerOneStep (hStep a) H x₀ (y a) =
        empiricalParticlesMeasure (fun i ↦ x₀ i + H • ((hStep a)⁻¹ • (y a i - x₀ i))) := by
  classical
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hsep : ∃ δ > 0, ∀ i j : Fin N, i ≠ j → δ ≤ dist (x₀ i) (x₀ j) := by
    by_cases hne : pairs.Nonempty
    · refine ⟨pairs.inf' hne (fun p ↦ dist (x₀ p.1) (x₀ p.2)), ?_, ?_⟩
      · change 0 < pairs.inf' hne (fun p ↦ dist (x₀ p.1) (x₀ p.2))
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact dist_pos.2 fun heq ↦ (Finset.mem_filter.1 hp).2 (hx₀ heq)
      · intro i j hij
        have hij_mem : (i, j) ∈ pairs := by simp [pairs, hij]
        exact Finset.inf'_le (fun p ↦ dist (x₀ p.1) (x₀ p.2)) hij_mem
    · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      exfalso
      have hij_mem : (i, j) ∈ pairs := by simp [pairs, hij]
      exact hne ⟨(i, j), hij_mem⟩
  obtain ⟨δ, hδ, hx_sep⟩ := hsep
  have hev : ∀ i : Fin N, ∀ᶠ a in l, dist (y a i) (x₀ i) < δ / 2 := fun i ↦
    (hy i).eventually (Metric.ball_mem_nhds (x₀ i) (half_pos hδ))
  filter_upwards [eventually_all.2 hev] with a ha
  have hperm : MeasureTheory.optimalEmpiricalPerm x₀ (y a) = 1 :=
    optimalEmpiricalPerm_eq_one_of_dist_lt hδ hx_sep ha
  refine ⟨hperm, fun i ↦ ?_, ?_⟩
  · rw [discreteFinDiffVF_apply_particle hx₀, hperm, Equiv.Perm.one_apply]
  · rw [discreteEulerOneStep_eq_empiricalParticlesMeasure_of_injective _ _ hx₀, hperm]
    rfl

/-- **Small-step identity permutation for continuous particles**: if `x i` is continuous at `t` for
every `i`, the particles `x · t` are pairwise distinct, and an approximation `y h` satisfies
`dist (y h i) (x i (t + h)) → 0` along `l ≤ 𝓝 0`, then eventually `optimalEmpiricalPerm` is `1`
and `discreteFinDiffVF` and `discreteEulerOneStep` reduce to the particle-wise formulas. -/
theorem small_step_identity_perm_of_continuous {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {x : Fin N → ℝ → E} {t : ℝ} (H : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (hx_cont : ∀ i : Fin N, ContinuousAt (x i) t)
    (hx_inj : Function.Injective (fun i ↦ x i t))
    {y : ℝ → Fin N → E}
    (hy_approx : ∀ i : Fin N, Tendsto (fun h ↦ dist (y h i) (x i (t + h))) l (𝓝 0)) :
    ∀ᶠ h in l,
      MeasureTheory.optimalEmpiricalPerm (fun i ↦ x i t) (y h) = 1 ∧
      (∀ i : Fin N, discreteFinDiffVF h (fun i ↦ x i t) (y h) (x i t) =
        h⁻¹ • (y h i - x i t)) ∧
      discreteEulerOneStep h H (fun i ↦ x i t) (y h) =
        empiricalParticlesMeasure (fun i ↦ x i t + H • (h⁻¹ • (y h i - x i t))) := by
  have hy_tend : ∀ i : Fin N, Tendsto (fun h ↦ y h i) l (𝓝 (x i t)) := by
    intro i
    have hshift : Tendsto (fun h : ℝ ↦ t + h) l (𝓝 t) := by
      have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 (t + 0)) :=
        (continuous_const_add t).continuousAt
      simpa only [add_zero] using h0.mono_left hl
    have hxt : Tendsto (fun h ↦ dist (x i (t + h)) (x i t)) l (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 ((hx_cont i).tendsto.comp hshift)
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (hy_approx i).add hxt)
      (fun _ ↦ dist_nonneg) (fun h ↦ dist_triangle (y h i) (x i (t + h)) (x i t))
  exact small_step_identity_perm_of_tendsto hx_inj id H hy_tend

/-- Exact-trajectory specialization of `small_step_identity_perm_of_continuous` with
`y h i = x i (t + h)`. -/
theorem small_step_identity_perm_exact {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {x : Fin N → ℝ → E} {t : ℝ} (H : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (hx_cont : ∀ i : Fin N, ContinuousAt (x i) t)
    (hx_inj : Function.Injective (fun i ↦ x i t)) :
    ∀ᶠ h in l,
      MeasureTheory.optimalEmpiricalPerm (fun i ↦ x i t) (fun i ↦ x i (t + h)) = 1 ∧
      (∀ i : Fin N, discreteFinDiffVF h (fun i ↦ x i t) (fun i ↦ x i (t + h)) (x i t) =
        h⁻¹ • (x i (t + h) - x i t)) ∧
      discreteEulerOneStep h H (fun i ↦ x i t) (fun i ↦ x i (t + h)) =
        empiricalParticlesMeasure (fun i ↦ x i t + H • (h⁻¹ • (x i (t + h) - x i t))) :=
  small_step_identity_perm_of_continuous H hl hx_cont hx_inj
    (fun i ↦ by simpa only [dist_self] using tendsto_const_nhds)

end SmallStepIdentityPerm

section DiffusionOracle

/-- Particle-wise Euler–Maruyama diffusion oracle step `yᵢ ↦ yᵢ + √h Zᵢ`
(`eqn:discrete-diffusion-simulator-oracle`). -/
@[nolint defsWithUnderscore]
def discreteDiffusionOracleStep {N : ℕ} {E : Type*} [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) (i : Fin N) : E :=
  y i + Real.sqrt h • Z i

/-- Definitional equation for `discreteDiffusionOracleStep`. -/
theorem discreteDiffusionOracleStep_def {N : ℕ} {E : Type*} [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) :
    discreteDiffusionOracleStep h y Z = fun i ↦ y i + Real.sqrt h • Z i := by
  rfl

/-- Pointwise evaluation of `discreteDiffusionOracleStep`. -/
@[simp]
theorem discreteDiffusionOracleStep_apply {N : ℕ} {E : Type*} [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) (i : Fin N) :
    discreteDiffusionOracleStep h y Z i = y i + Real.sqrt h • Z i := by
  rfl

/-- Measure-valued Euler–Maruyama diffusion oracle `E_h(ν) = N⁻¹ ∑ᵢ δ_{yᵢ + √h Zᵢ}`
(`eqn:discrete-diffusion-simulator-oracle`). -/
@[nolint defsWithUnderscore]
def discreteDiffusionOracleMeasure {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E] [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) : TauCeti.WassersteinSpace 2 E :=
  empiricalParticlesMeasure (discreteDiffusionOracleStep h y Z)

/-- Definitional equation for `discreteDiffusionOracleMeasure`. -/
theorem discreteDiffusionOracleMeasure_def {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E] [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) :
    discreteDiffusionOracleMeasure h y Z =
      empiricalParticlesMeasure (discreteDiffusionOracleStep h y Z) := by
  rfl

/-- Underlying `ProbabilityMeasure` of `discreteDiffusionOracleMeasure`. -/
@[simp]
theorem coe_discreteDiffusionOracleMeasure {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E] [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) :
    (discreteDiffusionOracleMeasure h y Z : ProbabilityMeasure E) =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ y i + Real.sqrt h • Z i) :=
  coe_empiricalParticlesMeasure _

/-- Explicit normalized Dirac-sum expansion of `discreteDiffusionOracleMeasure`. -/
theorem toMeasure_discreteDiffusionOracleMeasure {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E] [Add E] [SMul ℝ E]
    (h : ℝ) (y Z : Fin N → E) :
    ((discreteDiffusionOracleMeasure h y Z : ProbabilityMeasure E) : Measure E) =
      ∑ i : Fin N, ((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (y i + Real.sqrt h • Z i) := by
  rw [coe_discreteDiffusionOracleMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]

/-- At step size `h = 0`, the diffusion oracle reduces to the initial empirical measure
`empiricalParticlesMeasure y`. -/
@[simp]
theorem discreteDiffusionOracleMeasure_zero {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] (y Z : Fin N → E) :
    discreteDiffusionOracleMeasure 0 y Z = empiricalParticlesMeasure y := by
  rw [discreteDiffusionOracleMeasure_def]
  congr 1
  ext i
  simp

/-- Lean-totalization guard for nonpositive step sizes: since `Real.sqrt h = 0` for `h ≤ 0`,
`discreteDiffusionOracleMeasure h y Z` reduces to `empiricalParticlesMeasure y`. -/
theorem discreteDiffusionOracleMeasure_of_nonpos {N : ℕ} [NeZero N] {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] {h : ℝ} (hh : h ≤ 0) (y Z : Fin N → E) :
    discreteDiffusionOracleMeasure h y Z = empiricalParticlesMeasure y := by
  rw [discreteDiffusionOracleMeasure_def]
  congr 1
  ext i
  simp [Real.sqrt_eq_zero_of_nonpos hh]

end DiffusionOracle

section CenteredDifferences

/-- Bidirectional forward-and-backward finite-difference average
`(2k)⁻¹ ∑_{j = -k, j ≠ 0}^k (jh)⁻¹ • (T j z - z)`. -/
@[nolint defsWithUnderscore]
def centeredAvgForwardBackwardVF {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (T : ℤ → E → E) (z : E) : E :=
  (1 / (2 * (k : ℝ))) •
    ∑ j ∈ Finset.Icc (-(k : ℤ)) k \ {0}, ((j : ℝ) * h)⁻¹ • (T j z - z)

/-- Definitional equation for `centeredAvgForwardBackwardVF`. -/
theorem centeredAvgForwardBackwardVF_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (T : ℤ → E → E) :
    centeredAvgForwardBackwardVF k h T = fun z ↦
      (1 / (2 * (k : ℝ))) •
        ∑ j ∈ Finset.Icc (-(k : ℤ)) k \ {0}, ((j : ℝ) * h)⁻¹ • (T j z - z) := by
  rfl

/-- Pointwise evaluation of `centeredAvgForwardBackwardVF`. -/
@[simp]
theorem centeredAvgForwardBackwardVF_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (T : ℤ → E → E) (z : E) :
    centeredAvgForwardBackwardVF k h T z =
      (1 / (2 * (k : ℝ))) •
        ∑ j ∈ Finset.Icc (-(k : ℤ)) k \ {0}, ((j : ℝ) * h)⁻¹ • (T j z - z) := by
  rfl

/-- Centered finite-difference average
`k⁻¹ ∑_{j=1}^k (2jh)⁻¹ • (T j z - T (-j) z)`. -/
@[nolint defsWithUnderscore]
def centeredDiffVF {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (T : ℤ → E → E) (z : E) : E :=
  (1 / (k : ℝ)) • ∑ j ∈ Finset.Icc (1 : ℤ) k, (2 * (j : ℝ) * h)⁻¹ • (T j z - T (-j) z)

/-- Definitional equation for `centeredDiffVF`. -/
theorem centeredDiffVF_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (T : ℤ → E → E) :
    centeredDiffVF k h T = fun z ↦
      (1 / (k : ℝ)) • ∑ j ∈ Finset.Icc (1 : ℤ) k, (2 * (j : ℝ) * h)⁻¹ • (T j z - T (-j) z) := by
  rfl

/-- Pointwise evaluation of `centeredDiffVF`. -/
@[simp]
theorem centeredDiffVF_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (T : ℤ → E → E) (z : E) :
    centeredDiffVF k h T z =
      (1 / (k : ℝ)) • ∑ j ∈ Finset.Icc (1 : ℤ) k, (2 * (j : ℝ) * h)⁻¹ • (T j z - T (-j) z) := by
  rfl

/-- Exact algebraic equivalence between the bidirectional forward-and-backward average and the
averaged centered finite difference (`L894–896`). -/
theorem centeredDiffVF_eq_avg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0) (T : ℤ → E → E) (z : E) :
    centeredAvgForwardBackwardVF k h T z = centeredDiffVF k h T z := by
  classical
  let sPos : Finset ℤ := Finset.Icc (1 : ℤ) k
  let sNeg : Finset ℤ := sPos.image Neg.neg
  have hsplit : Finset.Icc (-(k : ℤ)) k \ {0} = sPos ∪ sNeg := by
    ext j
    simp only [sPos, sNeg, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hj⟩
      by_cases hpos : 0 < j
      · exact Or.inl ⟨by omega, hhi⟩
      · refine Or.inr ⟨-j, ⟨by omega, by omega⟩, neg_neg j⟩
    · rintro (⟨hlo, hhi⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro j hjPos hjNeg
    simp only [sPos, sNeg, Finset.mem_Icc, Finset.mem_image] at hjPos hjNeg
    rcases hjNeg with ⟨m, ⟨hm1, _⟩, rfl⟩
    omega
  rw [centeredAvgForwardBackwardVF_apply, hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ neg_inj.1 hab), ← Finset.sum_add_distrib]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 / (2 * (k : ℝ))) = (1 / (k : ℝ)) * (1 / 2 : ℝ) := by field_simp [hk0]
  rw [h1, ← smul_smul, Finset.smul_sum, centeredDiffVF_apply]
  refine congrArg ((1 / (k : ℝ)) • ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hjh : (j : ℝ) * h ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 (by omega)) hh
  have hneg : (((-j : ℤ) : ℝ) * h)⁻¹ = -((j : ℝ) * h)⁻¹ := by
    push_cast
    rw [neg_mul, inv_neg]
  have hhalf : (1 / 2 : ℝ) * ((j : ℝ) * h)⁻¹ = (2 * (j : ℝ) * h)⁻¹ := by
    field_simp [hjh]
  rw [hneg, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul, hhalf]
  congr 1
  abel

/-- Centered-difference discrete OT velocity field `v_{t₀}^{h,N,k}` over a time-indexed family of
particle configurations `x : ℤ → Fin N → E`. -/
@[nolint defsWithUnderscore]
def centeredParticleVF {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (h : ℝ) (x : ℤ → Fin N → E) (z : E) : E :=
  centeredDiffVF k h (fun j ↦ discreteOptimalPermMap (x 0) (x j)) z

/-- Definitional equation for `centeredParticleVF`. -/
theorem centeredParticleVF_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (h : ℝ) (x : ℤ → Fin N → E) :
    centeredParticleVF k h x =
      centeredDiffVF k h (fun j ↦ discreteOptimalPermMap (x 0) (x j)) := by
  rfl

/-- Pointwise evaluation of `centeredParticleVF`. -/
@[simp]
theorem centeredParticleVF_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (h : ℝ) (x : ℤ → Fin N → E) (z : E) :
    centeredParticleVF k h x z = (1 / (k : ℝ)) • ∑ j ∈ Finset.Icc (1 : ℤ) k,
      (2 * (j : ℝ) * h)⁻¹ •
        (discreteOptimalPermMap (x 0) (x j) z - discreteOptimalPermMap (x 0) (x (-j)) z) := by
  rfl

/-- `centeredParticleVF` agrees with the bidirectional average of forward and backward OT finite
differences (`L894–896`). -/
theorem centeredParticleVF_eq_avg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0) (x : ℤ → Fin N → E) (z : E) :
    centeredParticleVF k h x z =
      centeredAvgForwardBackwardVF k h (fun j ↦ discreteOptimalPermMap (x 0) (x j)) z :=
  (centeredDiffVF_eq_avg hk hh _ z).symm

/-- Borel measurability of `centeredParticleVF k h x`. -/
theorem measurable_centeredParticleVF {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (k : ℕ) (h : ℝ) (x : ℤ → Fin N → E) :
    Measurable (centeredParticleVF k h x) := by
  rw [centeredParticleVF_def, centeredDiffVF_def]
  refine (Finset.measurable_sum (Finset.Icc (1 : ℤ) k) fun j _ ↦ ?_).const_smul _
  exact ((measurable_discreteOptimalPermMap (x 0) (x j)).sub
    (measurable_discreteOptimalPermMap (x 0) (x (-j)))).const_smul _

/-- `centeredParticleVF k h x` belongs to `L²` of the center empirical measure `μ_{t₀}^N`. -/
theorem centeredParticleVF_memLp {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (h : ℝ) (x : ℤ → Fin N → E) :
    MemLp (centeredParticleVF k h x) 2
      ((empiricalParticlesMeasure (x 0) : ProbabilityMeasure E) : Measure E) :=
  memLp_two_empirical (x 0) (centeredParticleVF k h x)

/-- Pushing the center empirical measure forward by `id + H • centeredParticleVF k h x` yields
the empirical measure of the updated particles. -/
theorem centeredParticleEulerStep_eq {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (k : ℕ) (h H : ℝ) (x : ℤ → Fin N → E) :
    MeasureTheory.tangentPushforward (empiricalParticlesMeasure (x 0))
        (centeredParticleVF k h x) H =
      empiricalParticlesMeasure (fun i ↦ x 0 i + H • centeredParticleVF k h x (x 0 i)) := by
  have hm : Measurable (fun z : E ↦ z + H • centeredParticleVF k h x z) :=
    measurable_id.add ((measurable_centeredParticleVF k h x).const_smul H)
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [MeasureTheory.coe_tangentPushforward_of_memLp _ _ (centeredParticleVF_memLp k h x) H,
    toMeasure_empiricalParticlesMeasure, toMeasure_empiricalParticlesMeasure]
  have hmap := TauCeti.Probability.map_empiricalMeasureOfFintype hm (x 0)
  have hcoe := congrArg (fun ν : ProbabilityMeasure E ↦ (ν : Measure E)) hmap
  rw [ProbabilityMeasure.toMeasure_map] at hcoe
  exact hcoe

end CenteredDifferences

section DetailedAlgorithm

/-- Iterates a micro-scale simulator `E_step` for `m` steps starting from configuration `x` and
global step index `m₀`. -/
@[nolint defsWithUnderscore]
def runMicroSteps {N : ℕ} {E : Type*} (E_step : ℕ → (Fin N → E) → (Fin N → E))
    (m₀ : ℕ) (x : Fin N → E) : ℕ → Fin N → E
  | 0 => x
  | j + 1 => E_step (m₀ + j) (runMicroSteps E_step m₀ x j)

/-- Zero micro-steps return the initial particle configuration. -/
@[simp]
theorem runMicroSteps_zero {N : ℕ} {E : Type*} (E_step : ℕ → (Fin N → E) → (Fin N → E))
    (m₀ : ℕ) (x : Fin N → E) :
    runMicroSteps E_step m₀ x 0 = x := by
  rfl

/-- Successor micro-step recurrence. -/
@[simp]
theorem runMicroSteps_succ {N : ℕ} {E : Type*} (E_step : ℕ → (Fin N → E) → (Fin N → E))
    (m₀ : ℕ) (x : Fin N → E) (j : ℕ) :
    runMicroSteps E_step m₀ x (j + 1) = E_step (m₀ + j) (runMicroSteps E_step m₀ x j) := by
  rfl

/-- Semigroup property for sequential micro-step runs. -/
theorem runMicroSteps_add {N : ℕ} {E : Type*} (E_step : ℕ → (Fin N → E) → (Fin N → E))
    (m₀ : ℕ) (x : Fin N → E) (a b : ℕ) :
    runMicroSteps E_step (m₀ + a) (runMicroSteps E_step m₀ x a) b =
      runMicroSteps E_step m₀ x (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [runMicroSteps_succ, ih, Nat.add_assoc, ← Nat.add_assoc a b 1, runMicroSteps_succ]

/-- Centered derivative window snapshots `μ_{(n)+jh}^N` (`j ∈ [-k, k]`) generated by `2k`
micro-steps starting at `(x_start, m_start)` in Step 2(a). -/
@[nolint defsWithUnderscore]
def discreteLOTWindowParticles {N : ℕ} {E : Type*}
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k m_start : ℕ) (x_start : Fin N → E)
    (j : ℤ) : Fin N → E :=
  runMicroSteps E_step m_start x_start (Int.toNat (k + j))

/-- At `j = 0`, `discreteLOTWindowParticles` gives the center particle configuration `x_{(n)}` after
`k` micro-steps. -/
@[simp]
theorem discreteLOTWindowParticles_zero {N : ℕ} {E : Type*}
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k m_start : ℕ) (x_start : Fin N → E) :
    discreteLOTWindowParticles E_step k m_start x_start 0 =
      runMicroSteps E_step m_start x_start k := by
  simp [discreteLOTWindowParticles]

/-- Centered velocity field `v_{(n)}^{h,N,k}` in Step 2(b) of the discrete LOT algorithm. -/
@[nolint defsWithUnderscore]
def discreteLOTCenteredVF {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k : ℕ) (h : ℝ)
    (m_start : ℕ) (x_start : Fin N → E) : E → E :=
  centeredParticleVF k h (discreteLOTWindowParticles E_step k m_start x_start)

/-- Particle configuration `x_{(n)+H}` immediately after the repaired Euler macro-step of length
`H` in Step 2(c). -/
@[nolint defsWithUnderscore]
def discreteLOTEulerParticles {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k : ℕ) (h H : ℝ)
    (m_start : ℕ) (x_start : Fin N → E) (i : Fin N) : E :=
  let xMid := discreteLOTWindowParticles E_step k m_start x_start 0
  xMid i + H • discreteLOTCenteredVF E_step k h m_start x_start (xMid i)

/-- One macro-iteration (Steps 2(a)–2(d)): `2k` window micro-steps, centered-difference Euler step
of size `H`, and `nR` burn-in micro-steps, tracking `(particles, microStepCount)`. -/
@[nolint defsWithUnderscore]
def discreteLOTMacroStep {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nR : ℕ) (h H : ℝ)
    (state : (Fin N → E) × ℕ) : (Fin N → E) × ℕ :=
  let xEuler := discreteLOTEulerParticles E_step k h H state.2 state.1
  (runMicroSteps E_step (state.2 + 2 * k) xEuler nR, state.2 + 2 * k + nR)

/-- `n`-step discrete LOT loop state after start-up (`nS` micro-steps) and `n` macro-iterations. -/
@[nolint defsWithUnderscore]
def discreteLOTLoop {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nR : ℕ) (h H : ℝ)
    (x₀ : Fin N → E) (nS : ℕ) : ℕ → (Fin N → E) × ℕ
  | 0 => (runMicroSteps E_step 0 x₀ nS, nS)
  | n + 1 => discreteLOTMacroStep E_step k nR h H (discreteLOTLoop E_step k nR h H x₀ nS n)

/-- Complete discrete LOT algorithm output `(x_final, totalMicroSteps)` after start-up (`nS`),
`N_T` Euler macro-steps with burn-in (`nR`), and final recovery (`nRFinal`, Step 3). -/
@[nolint defsWithUnderscore]
def discreteLOTFinal {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nS nR nRFinal N_T : ℕ) (h H : ℝ)
    (x₀ : Fin N → E) : (Fin N → E) × ℕ :=
  let afterLoop := discreteLOTLoop E_step k nR h H x₀ nS N_T
  (runMicroSteps E_step afterLoop.2 afterLoop.1 nRFinal, afterLoop.2 + nRFinal)

/-- Time index `t_n := S + n Δ + H_S` (`L983`) with `S = nS * h`, `H_S = k * h`, `H_R = nR * h`,
and `Δ = H_S + H + H_R`. -/
@[nolint defsWithUnderscore]
def discreteLOTTime (nS nR k n : ℕ) (h H : ℝ) : ℝ :=
  let hS : ℝ := (k : ℝ) * h
  let sTime : ℝ := (nS : ℝ) * h
  let hR : ℝ := (nR : ℝ) * h
  let delta : ℝ := hS + H + hR
  sTime + (n : ℝ) * delta + hS

/-- Expanded form of `discreteLOTTime`. -/
theorem discreteLOTTime_eq (nS nR k n : ℕ) (h H : ℝ) :
    discreteLOTTime nS nR k n h H =
      (nS : ℝ) * h + (n : ℝ) * ((k : ℝ) * h + H + (nR : ℝ) * h) + (k : ℝ) * h := by
  rfl

/-- Successor recurrence `t_n + H + H_R + H_S = t_{n+1}` along the macro-step timeline. -/
theorem discreteLOTTime_succ (nS nR k n : ℕ) (h H : ℝ) :
    discreteLOTTime nS nR k n h H + H + (nR : ℝ) * h + (k : ℝ) * h =
      discreteLOTTime nS nR k (n + 1) h H := by
  simp only [discreteLOTTime_eq, Nat.cast_add, Nat.cast_one]
  ring

/-- Total physical time `S + N_T Δ + R` reached after `N_T` macro-steps and final recovery
`R = nRFinal * h`. -/
theorem discreteLOTEndTime_eq (nS nR nRFinal k N_T : ℕ) (h H : ℝ) :
    (nS : ℝ) * h + (N_T : ℝ) * ((k : ℝ) * h + H + (nR : ℝ) * h) + (nRFinal : ℝ) * h =
      ((nS + N_T * (k + nR) + nRFinal : ℕ) : ℝ) * h + (N_T : ℝ) * H := by
  push_cast
  ring

/-- Total number of micro-scale simulator steps after `n` macro-iterations is
`nS + n * (2k + nR)`. -/
theorem discreteLOTLoop_microSteps {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nR : ℕ) (h H : ℝ)
    (x₀ : Fin N → E) (nS n : ℕ) :
    (discreteLOTLoop E_step k nR h H x₀ nS n).2 = nS + n * (2 * k + nR) := by
  induction n with
  | zero => simp [discreteLOTLoop]
  | succ n ih =>
      simp only [discreteLOTLoop, discreteLOTMacroStep, ih]
      ring

/-- Total micro-scale step count of the complete discrete LOT algorithm (`Step 1` + `N_T` loops +
`Step 3`): `nS + N_T * (2 * k + nR) + nRFinal`. -/
theorem discreteLOTFinal_microSteps {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nS nR nRFinal N_T : ℕ) (h H : ℝ)
    (x₀ : Fin N → E) :
    (discreteLOTFinal E_step k nS nR nRFinal N_T h H x₀).2 =
      nS + N_T * (2 * k + nR) + nRFinal := by
  simp only [discreteLOTFinal, discreteLOTLoop_microSteps]

/-- At each macro-step, the Euler update `discreteLOTEulerParticles` produces the exact tangent
pushforward `(id + H v_{(n)}^{h,N,k})_# μ_{(n)}^N` in `P₂(E)`. -/
theorem discreteLOT_eulerMeasure_eq {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (E_step : ℕ → (Fin N → E) → (Fin N → E))
    (k : ℕ) (h H : ℝ) (m_start : ℕ) (x_start : Fin N → E) :
    empiricalParticlesMeasure (discreteLOTEulerParticles E_step k h H m_start x_start) =
      MeasureTheory.tangentPushforward
        (empiricalParticlesMeasure (discreteLOTWindowParticles E_step k m_start x_start 0))
        (discreteLOTCenteredVF E_step k h m_start x_start) H :=
  (centeredParticleEulerStep_eq k h H
    (discreteLOTWindowParticles E_step k m_start x_start)).symm

/-- Connects the `n`-th iteration of `discreteLOTLoop` with the three measures in `Notation`
(`L983`): `μ_{(n)}^N` at `t_n`, `μ_{(n)+H}^N` via tangent pushforward at `t_n + H`, and
`μ_{(n)+H_R}^N` after `nR` burn-in micro-steps at `t_n + H + H_R`. -/
theorem discreteLOTLoop_step_measures {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (E_step : ℕ → (Fin N → E) → (Fin N → E))
    (k nR : ℕ) (h H : ℝ) (x₀ : Fin N → E) (nS n : ℕ) :
    let st := discreteLOTLoop E_step k nR h H x₀ nS n
    let μMid := empiricalParticlesMeasure (discreteLOTWindowParticles E_step k st.2 st.1 0)
    let vMid := discreteLOTCenteredVF E_step k h st.2 st.1
    let μEuler := empiricalParticlesMeasure (discreteLOTEulerParticles E_step k h H st.2 st.1)
    let μNext := empiricalParticlesMeasure (discreteLOTLoop E_step k nR h H x₀ nS (n + 1)).1
    μEuler = MeasureTheory.tangentPushforward μMid vMid H ∧
      μNext = empiricalParticlesMeasure
        (runMicroSteps E_step (st.2 + 2 * k)
          (discreteLOTEulerParticles E_step k h H st.2 st.1) nR) := by
  intro st μMid vMid μEuler μNext
  exact ⟨discreteLOT_eulerMeasure_eq E_step k h H st.2 st.1, rfl⟩

/-- When `H = nH * h` corresponds to `nH > k` micro-steps (equivalently `H > H_S`) and
`N_T ≥ 1`, the discrete LOT scheme takes strictly fewer micro-scale steps than a full micro-scale
simulation covering the same end time `S + N_T Δ + R`. -/
theorem discreteLOTFinal_microSteps_lt_naive {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nS nR nRFinal nH N_T : ℕ) (h : ℝ)
    (x₀ : Fin N → E) (hN : 1 ≤ N_T) (hkH : k < nH) :
    (discreteLOTFinal E_step k nS nR nRFinal N_T h ((nH : ℝ) * h) x₀).2 <
      nS + N_T * (k + nH + nR) + nRFinal := by
  rw [discreteLOTFinal_microSteps]
  have hstep : 2 * k + nR < k + nH + nR := by omega
  have hmul : N_T * (2 * k + nR) < N_T * (k + nH + nR) := Nat.mul_lt_mul_of_pos_left hstep hN
  omega

/-- **Source discrepancy 1 (`L968` missing step size `H`) — single-particle witness**: omitting
`H` in `(id + v)_# μ` alters the Euler pushforward whenever `H ≠ 1` and `v(x₀) ≠ 0`. -/
theorem tangentPushforward_one_ne_of_dirac {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (x₀ : E) (v : E → E) {H : ℝ} (hH : H ≠ 1) (hv : v x₀ ≠ 0) :
    MeasureTheory.tangentPushforward (empiricalParticlesMeasure (fun _ : Fin 1 ↦ x₀)) v 1 ≠
      MeasureTheory.tangentPushforward (empiricalParticlesMeasure (fun _ : Fin 1 ↦ x₀)) v H := by
  intro heq
  let μ := empiricalParticlesMeasure (fun _ : Fin 1 ↦ x₀)
  have hμ_dirac : ((μ : ProbabilityMeasure E) : Measure E) = Measure.dirac x₀ := by
    rw [toMeasure_empiricalParticlesMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_one]
    simp
  have hx_ae : ∀ᵐ x ∂Measure.dirac x₀, x = x₀ := by
    rw [ae_iff]
    simp
  have hv_ae : (fun _ : E ↦ v x₀) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] v := by
    rw [hμ_dirac]
    exact hx_ae.mono fun x hx ↦ by rw [hx]
  have hv_mem : MemLp v 2 ((μ : ProbabilityMeasure E) : Measure E) :=
    (memLp_const (v x₀)).ae_eq hv_ae
  have h_eq : ((MeasureTheory.tangentPushforward μ v 1 : ProbabilityMeasure E) : Measure E) =
      ((MeasureTheory.tangentPushforward μ v H : ProbabilityMeasure E) : Measure E) :=
    congrArg (fun ν : TauCeti.WassersteinSpace 2 E ↦
      ((ν : ProbabilityMeasure E) : Measure E)) heq
  rw [MeasureTheory.coe_tangentPushforward_of_memLp μ v hv_mem 1,
    MeasureTheory.coe_tangentPushforward_of_memLp μ v hv_mem H] at h_eq
  have hmap_const : ∀ r : ℝ,
      ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + r • v x) =
        Measure.dirac (x₀ + r • v x₀) := fun r ↦ by
    have hae : (fun x ↦ x + r • v x) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
        fun x ↦ x + r • v x₀ :=
      hv_ae.symm.mono fun x hx ↦ by simp [hx]
    rw [Measure.map_congr hae, hμ_dirac, Measure.map_dirac x₀]
  rw [hmap_const 1, hmap_const H] at h_eq
  have hpt : x₀ + (1 : ℝ) • v x₀ = x₀ + H • v x₀ := by
    by_contra hne
    have hdir := congrArg (fun m : Measure E ↦ m {x₀ + (1 : ℝ) • v x₀}) h_eq
    have h1 : Measure.dirac (x₀ + (1 : ℝ) • v x₀) {x₀ + (1 : ℝ) • v x₀} = 1 := by simp
    have h2 : Measure.dirac (x₀ + H • v x₀) {x₀ + (1 : ℝ) • v x₀} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (fun hmem ↦ hne (Set.mem_singleton_iff.1 hmem).symm)]
    rw [h1, h2] at hdir
    exact one_ne_zero hdir
  rw [one_smul] at hpt
  have hzero : (1 - H) • v x₀ = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact add_left_cancel hpt
  rcases smul_eq_zero.1 hzero with h1 | h2
  · exact hH (sub_eq_zero.1 h1).symm
  · exact hv h2

/-- **Source discrepancy 1 (`L968` missing step size `H`) — general measure with constant drift**:
for any `μ ∈ P₂(E)` and any nonzero constant vector field `v ≡ c ≠ 0`, omitting `H ≠ 1` gives
`(id + v)_# μ ≠ (id + H • v)_# μ`. -/
theorem tangentPushforward_one_ne_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : TauCeti.WassersteinSpace 2 E) {c : E} (hc : c ≠ 0)
    {H : ℝ} (hH : H ≠ 1) :
    MeasureTheory.tangentPushforward μ (fun _ ↦ c) 1 ≠
      MeasureTheory.tangentPushforward μ (fun _ ↦ c) H := by
  intro heq
  have hv_mem : MemLp (fun _ : E ↦ c) 2 ((μ : ProbabilityMeasure E) : Measure E) := memLp_const c
  have hid_int : Integrable (fun x : E ↦ x) ((μ : ProbabilityMeasure E) : Measure E) :=
    (μ.hasFiniteMoment.memLp_id).integrable (by norm_num)
  have hint : ∀ r : ℝ, ∫ y : E, y ∂((MeasureTheory.tangentPushforward μ (fun _ ↦ c) r :
      ProbabilityMeasure E) : Measure E) =
      (∫ x : E, x ∂((μ : ProbabilityMeasure E) : Measure E)) + r • c := fun r ↦ by
    have hφ : Measurable (fun x : E ↦ x + r • c) := measurable_id.add_const (r • c)
    have hid_aesm : AEStronglyMeasurable (fun y : E ↦ y)
        (((μ : ProbabilityMeasure E) : Measure E).map (fun x : E ↦ x + r • c)) :=
      continuous_id.aestronglyMeasurable
    rw [MeasureTheory.coe_tangentPushforward_of_memLp μ (fun _ ↦ c) hv_mem r,
      integral_map hφ.aemeasurable hid_aesm,
      integral_add hid_int (integrable_const (r • c)), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have heq_int : ∫ y : E, y ∂((MeasureTheory.tangentPushforward μ (fun _ ↦ c) 1 :
      ProbabilityMeasure E) : Measure E) =
      ∫ y : E, y ∂((MeasureTheory.tangentPushforward μ (fun _ ↦ c) H :
      ProbabilityMeasure E) : Measure E) := by
    rw [heq]
  rw [hint 1, hint H, one_smul] at heq_int
  have hzero : (1 - H) • c = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact add_left_cancel heq_int
  rcases smul_eq_zero.1 hzero with h1 | h2
  · exact hH (sub_eq_zero.1 h1).symm
  · exact hc h2

/-- **Source discrepancy 2 (`L956` off-by-one loop range)**: iterating `n = 0, ..., N_T`
(`Finset.Icc 0 N_T`) executes `N_T + 1` Euler macro-steps rather than the `N_T` Euler steps
defined in Table 1 (`L937`), adding one extra `(2k + nR)` block of micro-steps and one extra `Δ`
time increment. -/
theorem algorithm_loop_Icc_card_ne (N_T : ℕ) :
    (Finset.Icc 0 N_T).card = N_T + 1 ∧ (Finset.Icc 0 N_T).card ≠ N_T := by
  refine ⟨by simp, by simp⟩

/-- Off-by-one micro-step and timeline discrepancy between `N_T + 1` loop steps (`L956`) and
`N_T` Euler steps (`Table 1`). -/
theorem discreteLOTLoop_Icc_discrepancy {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (E_step : ℕ → (Fin N → E) → (Fin N → E)) (k nS nR N_T : ℕ) (h H : ℝ) (x₀ : Fin N → E)
    (hk : 0 < 2 * k + nR) (hΔ : (k : ℝ) * h + H + (nR : ℝ) * h ≠ 0) :
    (discreteLOTLoop E_step k nR h H x₀ nS (N_T + 1)).2 ≠
      (discreteLOTLoop E_step k nR h H x₀ nS N_T).2 ∧
    discreteLOTTime nS nR k (N_T + 1) h H ≠ discreteLOTTime nS nR k N_T h H := by
  refine ⟨?_, ?_⟩
  · rw [discreteLOTLoop_microSteps, discreteLOTLoop_microSteps]
    intro heq
    have hmul : (N_T + 1) * (2 * k + nR) = N_T * (2 * k + nR) := Nat.add_left_cancel heq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · intro heq
    have hdiff : discreteLOTTime nS nR k (N_T + 1) h H - discreteLOTTime nS nR k N_T h H = 0 :=
      sub_eq_zero.2 heq
    have hcalc : discreteLOTTime nS nR k (N_T + 1) h H - discreteLOTTime nS nR k N_T h H =
        (k : ℝ) * h + H + (nR : ℝ) * h := by
      simp only [discreteLOTTime_eq, Nat.cast_add, Nat.cast_one]
      ring
    exact hΔ (hcalc ▸ hdiff)

end DetailedAlgorithm

end Papers.arxiv_2408_01857
