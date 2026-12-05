module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Cagla Keceli, Alba V.
   Olivares-Nadal, "Thompson Sampling for Infinite-Horizon Discounted Decision Processes",
   arXiv:2405.08253 (v1), https://arxiv.org/abs/2405.08253. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_08253.MotivatingExamples
public import Papers.arxiv_2405_08253.PosteriorErrorBound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# Stochastic Rewards, Gaussian Relative Entropy, and Bounded-LLR Counterexample

Formalizes Example A.2 (Appendix A), the Gaussian KL verification for Assumption 2, the
unbounded-LLR counterexample for the proof of Lemma 5.2, and the Section 2.1 unnumbered Remark
counterexample from `arXiv:2405.08253v4`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.08253».ResidualRegretControl`,
  `Papers.«arxiv-2405.08253».residualRegretGaussianDist`,
  `Papers.«arxiv-2405.08253».toReal_klDiv_residualRegretGaussianDist_ctrl1`,
  `Papers.«arxiv-2405.08253».toReal_klDiv_residualRegretGaussianDist_ctrl2`,
  `Papers.«arxiv-2405.08253».appendixB_gaussian_kl_and_erratum`,
  `Papers.«arxiv-2405.08253».residualRegretGaussianDist_unbounded_support`: Gaussian reward
  distributions, exact KL divergences, and unbounded-support proof.
* `Papers.«arxiv-2405.08253».residualRegretCompactMDP`,
  `Papers.«arxiv-2405.08253».expectedResidualRegret_constCtrl1Policy`,
  `Papers.«arxiv-2405.08253».expectedResidualRegret_thompsonPolicy_residualRegretCompactMDP`,
  `Papers.«arxiv-2405.08253».expectedResidualRegret_thompsonPolicy_zero_lt`,
  `Papers.«arxiv-2405.08253».tendsto_expectedResidualRegret_thompsonPolicy_residualRegretCompactMDP`
  : mean-matching compact Bernoulli MDP realization, exact TS regret series, decay to `0`, and
  Example A.2 frozen-posterior refutation.
* `Papers.«arxiv-2405.08253».unboundedLlrMDP`,
  `Papers.«arxiv-2405.08253».exists_parametricMDP_assumption1_unbounded_llr`,
  `Papers.«arxiv-2405.08253».isBellmanOptimal_unboundedLlrMDP`: Lemma 5.2 appendix proof
  counterexample satisfying both `IsBellmanOptimal` and `IsUniformlyIdentifiable`.
* `Papers.«arxiv-2405.08253».exists_sigmaFinite_compact_infinite_lam_mdp`: Section 2.1 unnumbered
  Remark counterexample with compact `Rset ⊂ ℝ_+`, `SigmaFinite lam`, and `lam Set.univ = ⊤`.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Section 2.1 (unnumbered Remark on bounded expected rewards), Appendix A (Example A.2), and the
  appendix proofs/verifications of Lemma 5.2 and Assumption 2. See `README.md#formalization-notes`
  for detailed notes on all four counterexamples and repairs.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_08253

/-! ### Part 1: Control space and Gaussian specification (Example 3 and Appendix B) -/

/-- Binary control space `{ctrl1, ctrl2}` for the stochastic single-state MDP. -/
inductive ResidualRegretControl : Type
  | /-- Control `1`. -/ ctrl1
  | /-- Control `2`. -/ ctrl2
  deriving DecidableEq

private lemma discrete_borel_eq {α : Type*} [TopologicalSpace α] [DiscreteTopology α] :
    (⊤ : MeasurableSpace α) = borel α :=
  (eq_top_iff.mpr fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)).symm

/-- Fintype instance on `ResidualRegretControl`. -/
instance instFintypeResidualRegretControl : Fintype ResidualRegretControl :=
  ⟨{.ctrl1, .ctrl2}, by rintro (_ | _) <;> simp⟩
/-- Nonemptiness of `ResidualRegretControl`. -/
instance instNonemptyResidualRegretControl : Nonempty ResidualRegretControl := ⟨.ctrl1⟩
/-- Discrete topology on `ResidualRegretControl`. -/
instance instTopologicalSpaceResidualRegretControl : TopologicalSpace ResidualRegretControl := ⊥
/-- `ResidualRegretControl` has the discrete topology. -/
instance instDiscreteTopologyResidualRegretControl :
    DiscreteTopology ResidualRegretControl := ⟨rfl⟩
/-- Discrete measurable space on `ResidualRegretControl`. -/
instance instMeasurableSpaceResidualRegretControl : MeasurableSpace ResidualRegretControl := ⊤
/-- `ResidualRegretControl` has discrete measurable sets. -/
instance instDiscreteMeasurableSpaceResidualRegretControl :
    DiscreteMeasurableSpace ResidualRegretControl := ⟨fun _ ↦ trivial⟩
/-- Borel space instance on `ResidualRegretControl`. -/
instance instBorelSpaceResidualRegretControl : BorelSpace ResidualRegretControl :=
  ⟨discrete_borel_eq⟩

/-- Gaussian mean rewards `0.5, 0.4, 0.3, 0.8` indexed by `(TwoParam, ResidualRegretControl)`. -/
noncomputable def residualRegretGaussianMean : TwoParam → ResidualRegretControl → ℝ
  | .paramA, .ctrl1 => 1 / 2 | .paramA, .ctrl2 => 2 / 5
  | .paramB, .ctrl1 => 3 / 10 | .paramB, .ctrl2 => 4 / 5
/-- Definitional formula for `residualRegretGaussianMean`. -/
theorem residualRegretGaussianMean_def (γ : TwoParam) (u : ResidualRegretControl) :
    residualRegretGaussianMean γ u = match γ, u with
      | .paramA, .ctrl1 => 1 / 2 | .paramA, .ctrl2 => 2 / 5
      | .paramB, .ctrl1 => 3 / 10 | .paramB, .ctrl2 => 4 / 5 := by rfl
/-- Evaluation of `residualRegretGaussianMean` at `(paramA, ctrl1)`. -/
theorem residualRegretGaussianMean_paramA_ctrl1 :
    residualRegretGaussianMean .paramA .ctrl1 = 1 / 2 := by rfl
/-- Evaluation of `residualRegretGaussianMean` at `(paramA, ctrl2)`. -/
theorem residualRegretGaussianMean_paramA_ctrl2 :
    residualRegretGaussianMean .paramA .ctrl2 = 2 / 5 := by rfl
/-- Evaluation of `residualRegretGaussianMean` at `(paramB, ctrl1)`. -/
theorem residualRegretGaussianMean_paramB_ctrl1 :
    residualRegretGaussianMean .paramB .ctrl1 = 3 / 10 := by rfl
/-- Evaluation of `residualRegretGaussianMean` at `(paramB, ctrl2)`. -/
theorem residualRegretGaussianMean_paramB_ctrl2 :
    residualRegretGaussianMean .paramB .ctrl2 = 4 / 5 := by rfl

/-- Common reward variance `0.1 = 1 / 10` for the Gaussian reward specification. -/
noncomputable def residualRegretGaussianVar : ℝ≥0 := 1 / 10
/-- Definitional formula for `residualRegretGaussianVar`. -/
theorem residualRegretGaussianVar_def : residualRegretGaussianVar = 1 / 10 := by rfl
/-- The Gaussian reward variance `1 / 10` is strictly positive (`≠ 0`). -/
theorem residualRegretGaussianVar_ne_zero : residualRegretGaussianVar ≠ 0 := by
  rw [residualRegretGaussianVar_def]; norm_num

/-- Gaussian reward distribution `N(residualRegretGaussianMean γ u, 1 / 10)`. -/
noncomputable def residualRegretGaussianDist (γ : TwoParam) (u : ResidualRegretControl) :
    Measure ℝ :=
  gaussianReal (residualRegretGaussianMean γ u) residualRegretGaussianVar
/-- Definitional formula for `residualRegretGaussianDist`. -/
theorem residualRegretGaussianDist_def (γ : TwoParam) (u : ResidualRegretControl) :
    residualRegretGaussianDist γ u =
      gaussianReal (residualRegretGaussianMean γ u) residualRegretGaussianVar := by rfl

/-- Expected reward of `residualRegretGaussianDist γ u` equals `residualRegretGaussianMean`. -/
theorem integral_id_residualRegretGaussianDist (γ : TwoParam) (u : ResidualRegretControl) :
    ∫ r, r ∂residualRegretGaussianDist γ u = residualRegretGaussianMean γ u := by
  rw [residualRegretGaussianDist_def, integral_id_gaussianReal]

/-- Under parameter `paramB`, `ctrl2` (`0.8`) strictly outperforms `ctrl1` (`0.3`). -/
theorem integral_id_residualRegretGaussianDist_paramB_lt :
    ∫ r, r ∂residualRegretGaussianDist .paramB .ctrl1 <
      ∫ r, r ∂residualRegretGaussianDist .paramB .ctrl2 := by
  rw [integral_id_residualRegretGaussianDist, integral_id_residualRegretGaussianDist,
    residualRegretGaussianMean_paramB_ctrl1, residualRegretGaussianMean_paramB_ctrl2]; norm_num

/-- Under parameter `paramA`, `ctrl1` (`0.5`) strictly outperforms `ctrl2` (`0.4`). -/
theorem integral_id_residualRegretGaussianDist_paramA_lt :
    ∫ r, r ∂residualRegretGaussianDist .paramA .ctrl2 <
      ∫ r, r ∂residualRegretGaussianDist .paramA .ctrl1 := by
  rw [integral_id_residualRegretGaussianDist, integral_id_residualRegretGaussianDist,
    residualRegretGaussianMean_paramA_ctrl2, residualRegretGaussianMean_paramA_ctrl1]; norm_num

/-- Finiteness of the Gaussian KL divergence `klDiv (residualRegretGaussianDist γ u) ...`. -/
theorem klDiv_residualRegretGaussianDist_ne_top (γ θ : TwoParam) (u : ResidualRegretControl) :
    klDiv (residualRegretGaussianDist γ u) (residualRegretGaussianDist θ u) ≠ ∞ :=
  klDiv_gaussianReal_ne_top residualRegretGaussianVar_ne_zero residualRegretGaussianVar_ne_zero

/-- Exact Gaussian KL divergence `(0.8 = 4 / 5)` for control `2` (`N(0.8, 0.1) || N(0.4, 0.1)`),
reflecting the variance scaling `1 / (2 * 0.1) = 5`. -/
theorem toReal_klDiv_residualRegretGaussianDist_ctrl2 :
    (klDiv (residualRegretGaussianDist .paramB .ctrl2)
      (residualRegretGaussianDist .paramA .ctrl2)).toReal = 4 / 5 := by
  rw [residualRegretGaussianDist_def, residualRegretGaussianDist_def,
    toReal_klDiv_gaussianReal_same_var _ _ residualRegretGaussianVar_ne_zero,
    residualRegretGaussianVar_def, residualRegretGaussianMean_paramB_ctrl2,
    residualRegretGaussianMean_paramA_ctrl2]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; norm_num

/-- Exact Gaussian KL divergence `(0.2 = 1 / 5)` for control `1` (`N(0.3, 0.1) || N(0.5, 0.1)`),
reflecting the variance scaling `1 / (2 * 0.1) = 5`. -/
theorem toReal_klDiv_residualRegretGaussianDist_ctrl1 :
    (klDiv (residualRegretGaussianDist .paramB .ctrl1)
      (residualRegretGaussianDist .paramA .ctrl1)).toReal = 1 / 5 := by
  rw [residualRegretGaussianDist_def, residualRegretGaussianDist_def,
    toReal_klDiv_gaussianReal_same_var _ _ residualRegretGaussianVar_ne_zero,
    residualRegretGaussianVar_def, residualRegretGaussianMean_paramB_ctrl1,
    residualRegretGaussianMean_paramA_ctrl1]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; norm_num

/-- Lower bound `0.04 ≤ klDiv` across controls and strict inequalities `0.16 < klDiv_ctrl2` and
`0.04 < klDiv_ctrl1` against the unscaled values. -/
theorem appendixB_gaussian_kl_and_erratum (u : ResidualRegretControl) :
    ENNReal.ofReal (4 / 100) ≤
      klDiv (residualRegretGaussianDist .paramB u) (residualRegretGaussianDist .paramA u) ∧
    (4 / 100 : ℝ) ≤ (klDiv (residualRegretGaussianDist .paramB u)
      (residualRegretGaussianDist .paramA u)).toReal ∧
    (16 / 100 : ℝ) < (klDiv (residualRegretGaussianDist .paramB .ctrl2)
      (residualRegretGaussianDist .paramA .ctrl2)).toReal ∧
    (4 / 100 : ℝ) < (klDiv (residualRegretGaussianDist .paramB .ctrl1)
      (residualRegretGaussianDist .paramA .ctrl1)).toReal := by
  have h2 := toReal_klDiv_residualRegretGaussianDist_ctrl2
  have h1 := toReal_klDiv_residualRegretGaussianDist_ctrl1
  have hreal : (4 / 100 : ℝ) ≤ (klDiv (residualRegretGaussianDist .paramB u)
      (residualRegretGaussianDist .paramA u)).toReal := by cases u <;> linarith
  refine ⟨?_, hreal, by linarith, by linarith⟩
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq
    (ENNReal.ofReal_toReal (klDiv_residualRegretGaussianDist_ne_top .paramB .paramA u))

/-- Every Gaussian reward distribution in `residualRegretGaussianDist` assigns positive
probability to negative rewards and to arbitrarily large rewards outside compact `Rset`. -/
theorem residualRegretGaussianDist_unbounded_support (γ : TwoParam) (u : ResidualRegretControl)
    (B : ℝ) :
    0 < residualRegretGaussianDist γ u (Set.Iio 0) ∧
      0 < residualRegretGaussianDist γ u (Set.Ioi B) := by
  have hac : volume ≪ residualRegretGaussianDist γ u :=
    gaussianReal_absolutelyContinuous' _ residualRegretGaussianVar_ne_zero
  constructor <;> rw [pos_iff_ne_zero] <;> intro h0 <;> have hv := hac h0
  · rw [Real.volume_Iio] at hv; exact ENNReal.top_ne_zero hv
  · rw [Real.volume_Ioi] at hv; exact ENNReal.top_ne_zero hv

/-! ### Part 2: Compact Bernoulli MDP realization and frozen-posterior counterexample -/

private def residualRegretRset : Set ℝ := {(0 : ℝ), 1}
private def rrR0 : ↥residualRegretRset := ⟨0, by simp [residualRegretRset]⟩
private def rrR1 : ↥residualRegretRset := ⟨1, by simp [residualRegretRset]⟩
private lemma rrR0_ne_rrR1 : rrR0 ≠ rrR1 := by
  intro h; have hv := congrArg Subtype.val h; norm_num [rrR0, rrR1] at hv
private instance instFiniteResidualRegretRset : Finite ↥residualRegretRset :=
  ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
private instance instDiscreteTopologyResidualRegretRset :
    DiscreteTopology ↥residualRegretRset := Finite.instDiscreteTopology
private noncomputable def rrF (γ : TwoParam) (_ : Unit) (u : ResidualRegretControl)
    (r : ℝ) : ℝ :=
  if r = 0 then 1 - residualRegretGaussianMean γ u else residualRegretGaussianMean γ u
private lemma rrF_ge_one_fifth (γ : TwoParam) (x : Unit) (u : ResidualRegretControl)
    {r : ℝ} (hr : r ∈ residualRegretRset) : (1 / 5 : ℝ) ≤ rrF γ x u r := by
  rcases hr with rfl | rfl <;> cases γ <;> cases u <;>
    simp [rrF, residualRegretGaussianMean_def] <;> norm_num

/-- Compactly supported single-state Bernoulli `ParametricMDP` matching the Gaussian expected
rewards `0.5, 0.4, 0.3, 0.8` and satisfying `IsBellmanOptimal` and `IsUniformlyIdentifiable`. -/
noncomputable def residualRegretCompactMDP :
    ParametricMDP Unit ResidualRegretControl TwoParam where
  Rset := residualRegretRset
  Rset_nonneg := by rintro r (rfl | rfl) <;> norm_num
  isCompact_Rset := ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact
  lam := Measure.dirac rrR0 + Measure.dirac rrR1
  sigmaFinite_lam := inferInstance
  eta := Measure.dirac ()
  sigmaFinite_eta := inferInstance
  admissible := fun _ ↦ Set.univ
  isCompact_admissible := fun _ ↦ isCompact_univ
  admissible_nonempty := fun _ ↦ ⟨.ctrl1, trivial⟩
  admissible_iUnion_eq_univ := by ext u; simp
  measurableSet_admissiblePairs := by
    rw [show {p : Unit × ResidualRegretControl |
      p.2 ∈ (Set.univ : Set ResidualRegretControl)} = Set.univ from by simp]
    exact MeasurableSet.univ
  f := fun γ x u r ↦ rrF γ x u r
  f_measurable := fun _ ↦
    measurable_from_prod_countable_right fun _ ↦ continuous_of_discreteTopology.measurable
  f_continuous := fun _ _ _ ↦ continuous_of_discreteTopology
  f_nonneg := fun γ x u r ↦ by linarith [rrF_ge_one_fifth γ x u r.2]
  f_lintegral_eq_one := fun γ x u ↦ by
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    have hr0 : rrF γ x u (rrR0 : ℝ) = 1 - residualRegretGaussianMean γ u := by simp [rrF, rrR0]
    have hr1 : rrF γ x u (rrR1 : ℝ) = residualRegretGaussianMean γ u := by simp [rrF, rrR1]
    have hnn1 : 0 ≤ 1 - residualRegretGaussianMean γ u := by
      cases γ <;> cases u <;> simp [residualRegretGaussianMean_def] <;> norm_num
    have hnn2 : 0 ≤ residualRegretGaussianMean γ u := by
      cases γ <;> cases u <;> simp [residualRegretGaussianMean_def] <;> norm_num
    rw [hr0, hr1, ← ENNReal.ofReal_add hnn1 hnn2, sub_add_cancel, ENNReal.ofReal_one]
  q := fun _ _ _ _ ↦ 1
  q_measurable := fun _ ↦ measurable_const
  q_nonneg := fun _ _ _ _ ↦ zero_le_one
  q_lintegral_eq_one := fun _ _ _ ↦ by
    change ∫⁻ _, ENNReal.ofReal (1 : ℝ) ∂Measure.dirac () = 1; simp

@[simp] private lemma residualRegretCompactMDP_admissible (x : Unit) :
    residualRegretCompactMDP.admissible x = Set.univ := by rfl
private lemma residualRegretCompactMDP_f_eq (γ : TwoParam) (x : Unit) (u : ResidualRegretControl)
    (r : ↥residualRegretCompactMDP.Rset) :
    residualRegretCompactMDP.f γ x u r =
      if (r : ℝ) = 0 then 1 - residualRegretGaussianMean γ u
      else residualRegretGaussianMean γ u := by rfl
private lemma residualRegretCompactMDP_q_eq (γ : TwoParam) (x : Unit) (u : ResidualRegretControl)
    (y : Unit) : residualRegretCompactMDP.q γ x u y = 1 := by rfl

/-- Expected one-step reward of `residualRegretCompactMDP` agrees with
`residualRegretGaussianMean`. -/
@[simp] theorem expectedReward_residualRegretCompactMDP (γ : TwoParam) (x : Unit)
    (u : ResidualRegretControl) :
    residualRegretCompactMDP.expectedReward γ x u = residualRegretGaussianMean γ u := by
  rw [ParametricMDP.expectedReward_def]
  change ∫ r : ↥residualRegretRset, (r : ℝ) * rrF γ x u r
      ∂(Measure.dirac rrR0 + Measure.dirac rrR1) = _
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]
  simp [rrR0, rrR1, rrF]

/-- Optimal discounted value function for `residualRegretCompactMDP`. -/
noncomputable def residualRegretValue (β : ℝ) (θ : TwoParam) (_ : Unit) : ℝ :=
  match θ with | .paramA => (1 / 2) / (1 - β) | .paramB => (4 / 5) / (1 - β)
/-- Definitional formula for `residualRegretValue`. -/
theorem residualRegretValue_def (β : ℝ) (θ : TwoParam) (x : Unit) :
    residualRegretValue β θ x = match θ with
      | .paramA => (1 / 2) / (1 - β) | .paramB => (4 / 5) / (1 - β) := by rfl
/-- Evaluation of `residualRegretValue` at `paramA`. -/
theorem residualRegretValue_paramA (β : ℝ) (x : Unit) :
    residualRegretValue β .paramA x = (1 / 2) / (1 - β) := by rfl
/-- Evaluation of `residualRegretValue` at `paramB`. -/
theorem residualRegretValue_paramB (β : ℝ) (x : Unit) :
    residualRegretValue β .paramB x = (4 / 5) / (1 - β) := by rfl

/-- Stationary optimal policy for `residualRegretCompactMDP`. -/
def residualRegretOptPolicy : TwoParam → Unit → ResidualRegretControl
  | .paramA, _ => .ctrl1 | .paramB, _ => .ctrl2
/-- Definitional formula for `residualRegretOptPolicy`. -/
theorem residualRegretOptPolicy_def (θ : TwoParam) (x : Unit) :
    residualRegretOptPolicy θ x = match θ with | .paramA => .ctrl1 | .paramB => .ctrl2 := by
  cases θ <;> rfl
/-- Evaluation of `residualRegretOptPolicy` at `paramA`. -/
@[simp] theorem residualRegretOptPolicy_paramA (x : Unit) :
    residualRegretOptPolicy .paramA x = .ctrl1 := by rfl
/-- Evaluation of `residualRegretOptPolicy` at `paramB`. -/
@[simp] theorem residualRegretOptPolicy_paramB (x : Unit) :
    residualRegretOptPolicy .paramB x = .ctrl2 := by rfl

/-- Bellman optimality of `(residualRegretValue β, residualRegretOptPolicy)` on
`residualRegretCompactMDP` for any `0 ≤ β < 1`. -/
theorem isBellmanOptimal_residualRegretCompactMDP {β : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    residualRegretCompactMDP.IsBellmanOptimal β (residualRegretValue β)
      residualRegretOptPolicy := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  refine ⟨fun _ ↦ Measurable.of_discrete, fun γ ↦ ⟨1 / (1 - β), fun x ↦ ?_⟩,
    fun _ ↦ Measurable.of_discrete, fun _ _ ↦ by simp, fun γ x u _ ↦ ?_, fun γ x ↦ ?_⟩
  · cases γ <;> simp only [residualRegretValue_paramA, residualRegretValue_paramB] <;>
      rw [abs_of_nonneg (by positivity)] <;> exact div_le_div_of_nonneg_right (by norm_num) h1β.le
  · cases γ <;> rw [ParametricMDP.bellmanEval_def, expectedReward_residualRegretCompactMDP] <;>
      simp only [residualRegretValue_paramA, residualRegretValue_paramB, integral_const,
        probReal_univ, smul_eq_mul, one_mul] <;>
      cases u <;> simp only [residualRegretGaussianMean_def] <;>
      rw [← sub_nonneg] <;> field_simp [h1β.ne'] <;> linarith
  · cases γ <;> rw [ParametricMDP.bellmanEval_def, expectedReward_residualRegretCompactMDP] <;>
      simp only [residualRegretValue_paramA, residualRegretValue_paramB,
        residualRegretOptPolicy_paramA, residualRegretOptPolicy_paramB,
        residualRegretGaussianMean_def, integral_const, probReal_univ, smul_eq_mul, one_mul] <;>
      field_simp [h1β.ne'] <;> norm_num

private lemma residualRegretCompactMDP_jointKL_pos {θ γ : TwoParam} (hγ : γ ≠ θ)
    (x : Unit) (u : ResidualRegretControl) :
    0 < residualRegretCompactMDP.jointKL θ γ x u := by
  rw [pos_iff_ne_zero, ne_eq, residualRegretCompactMDP.jointKL_eq_zero_iff]
  intro heq
  let r1 : ↥residualRegretCompactMDP.Rset := ⟨1, rrR1.2⟩
  have hs := congrArg (fun m : Measure (↥residualRegretCompactMDP.Rset × Unit) ↦
    m ({r1} ×ˢ Set.univ)) heq
  rw [residualRegretCompactMDP.jointKernel_apply_prod,
    residualRegretCompactMDP.jointKernel_apply_prod, measure_univ, measure_univ, mul_one,
    mul_one, residualRegretCompactMDP.rewardKernel_apply',
    residualRegretCompactMDP.rewardKernel_apply'] at hs
  change ∫⁻ r in ({rrR1} : Set ↥residualRegretRset), ENNReal.ofReal (rrF θ x u r)
      ∂(Measure.dirac rrR0 + Measure.dirac rrR1) =
    ∫⁻ r in ({rrR1} : Set ↥residualRegretRset), ENNReal.ofReal (rrF γ x u r)
      ∂(Measure.dirac rrR0 + Measure.dirac rrR1) at hs
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac] at hs
  have hlam : (Measure.dirac rrR0 + Measure.dirac rrR1) {rrR1} = 1 := by
    simp [add_apply, rrR0_ne_rrR1.symm]
  rw [hlam, smul_eq_mul, smul_eq_mul, one_mul, one_mul] at hs
  have hreal := congrArg ENNReal.toReal hs
  have hnn (δ : TwoParam) : 0 ≤ rrF δ x u (rrR1 : ℝ) := by
    linarith [rrF_ge_one_fifth δ x u rrR1.2]
  rw [ENNReal.toReal_ofReal (hnn θ), ENNReal.toReal_ofReal (hnn γ)] at hreal
  simp only [rrF, rrR1, residualRegretGaussianMean_def] at hreal
  rcases θ with _ | _ <;> rcases γ with _ | _ <;>
    first | exact absurd rfl hγ | (cases u <;> norm_num at hreal)

/-- Uniform identifiability (`ParametricMDP.IsUniformlyIdentifiable`) holds on
`residualRegretCompactMDP` for both parameters. -/
theorem isUniformlyIdentifiable_residualRegretCompactMDP (θ : TwoParam) :
    residualRegretCompactMDP.IsUniformlyIdentifiable θ where
  f_inf_pos γ := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨⟨x, u, r⟩, rfl⟩; dsimp only; rw [residualRegretCompactMDP_f_eq]
    have hr : (r : ℝ) = 0 ∨ (r : ℝ) = 1 := r.2
    rcases hr with hr | hr <;> rw [hr] <;> cases γ <;> cases u <;>
      simp [residualRegretGaussianMean_def] <;> norm_num
  q_inf_pos γ := by
    refine lt_of_lt_of_le zero_lt_one (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨_, rfl⟩; dsimp only; rw [residualRegretCompactMDP_q_eq]
  kl_inf_pos γ hγ := by
    have hm_pos : 0 < min (residualRegretCompactMDP.jointKL θ γ () .ctrl1)
        (residualRegretCompactMDP.jointKL θ γ () .ctrl2) :=
      lt_min (residualRegretCompactMDP_jointKL_pos hγ () .ctrl1)
        (residualRegretCompactMDP_jointKL_pos hγ () .ctrl2)
    refine lt_of_lt_of_le hm_pos (le_iInf fun x ↦ le_iInf fun u ↦ ?_)
    cases x; cases u <;> [exact min_le_left _ _; exact min_le_right _ _]

/-- Corollary specializing `isUniformlyIdentifiable_residualRegretCompactMDP` to `paramB`. -/
theorem isUniformlyIdentifiable_residualRegretCompactMDP_paramB :
    residualRegretCompactMDP.IsUniformlyIdentifiable .paramB :=
  isUniformlyIdentifiable_residualRegretCompactMDP .paramB

private lemma tdError_residualRegretCompactMDP_paramB {β : ℝ} (hβ1 : β < 1)
    (x : Unit) (u : ResidualRegretControl) :
    residualRegretCompactMDP.tdError .paramB β (residualRegretValue β) x u =
      if u = .ctrl1 then -(1 / 2) else 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [tdError_def, ParametricMDP.bellmanEval_def, expectedReward_residualRegretCompactMDP]
  simp_rw [residualRegretValue_paramB]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  cases u <;> simp [residualRegretGaussianMean_def] <;> field_simp [h1β.ne'] <;> ring

private lemma ae_controlVar_stationaryPolicy {𝒳 𝒰 P : Type*}
    [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
    [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
    [DiscreteMeasurableSpace 𝒰]
    (M : ParametricMDP 𝒳 𝒰 P) (π : PosteriorRule M) (μ_det : P → 𝒳 → 𝒰)
    (h_meas : ∀ γ, Measurable (μ_det γ)) (h_adm : ∀ γ x, μ_det γ x ∈ M.admissible x)
    (θ : P) (x₀ : 𝒳) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π (stationaryPolicy M μ_det h_meas h_adm) θ x₀,
      controlVar t ω = μ_det (paramVar t ω) (stateVar t ω) := by
  classical
  let μ := stationaryPolicy M μ_det h_meas h_adm
  have hm_μ : Measurable (Function.uncurry μ_det) := measurable_from_prod_countable_right h_meas
  let E : Set (SampleSpace 𝒳 𝒰 P M.Rset) :=
    {ω | controlVar t ω = μ_det (paramVar t ω) (stateVar t ω)}
  have hS : MeasurableSet Eᶜ := (measurableSet_eq_fun (measurable_controlVar t)
    (hm_μ.comp ((measurable_paramVar t).prodMk (measurable_stateVar t)))).compl
  let A : Set (History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset × 𝒳) :=
    {p | p.2.2.1 = μ_det p.2.1 p.1.2}
  let g (h' : History 𝒳 𝒰 P M.Rset t) (z : P × 𝒰 × ↥M.Rset × 𝒳) : ℝ≥0∞ :=
    Aᶜ.indicator 1 (h', z)
  have hg : Measurable (Function.uncurry g) := measurable_const.indicator
    (measurableSet_eq_fun measurable_snd.snd.fst
      (hm_μ.comp (measurable_snd.fst.prodMk measurable_fst.snd))).compl
  refine ae_iff.mpr ?_; change (trajMeasure M π μ θ x₀) Eᶜ = 0
  rw [← lintegral_indicator_one hS]
  have hind (ω) : Eᶜ.indicator 1 ω = g (historyProj t ω)
      (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) := by
    have hiff : ω ∈ E ↔ (historyProj t ω,
        (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) ∈ A := by
      simp only [E, A, Set.mem_ofPred_eq, historyProj_eq_snd]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_notMem (not_not.mpr hω)]; symm
      exact Set.indicator_of_notMem (not_not.mpr (hiff.mp hω)) _
    · rw [Set.indicator_of_mem hω, Pi.one_apply]; symm
      exact Set.indicator_of_mem (mt hiff.mpr hω) _
  simp_rw [hind]; rw [lintegral_one_step_eq_lintegral_periodKernel M π μ θ x₀ t hg]
  have h0 (h') : ∫⁻ z, g h' z ∂periodKernel M π μ θ t h' = 0 := by
    have hgm : Measurable (g h') := hg.comp (measurable_prodMk_left (x := h'))
    rw [lintegral_periodKernel M π μ θ t h' hgm]
    have hγ (γ : P) : ∫⁻ u, ∫⁻ r, ∫⁻ x', g h' (γ, u, r, x')
        ∂M.transitionKernel θ (h'.2, u) ∂M.rewardKernel θ (h'.2, u)
        ∂μ.kernel t (h', γ) = 0 := by
      have hstep (u : 𝒰) : ∫⁻ r, ∫⁻ x', g h' (γ, u, r, x')
          ∂M.transitionKernel θ (h'.2, u) ∂M.rewardKernel θ (h'.2, u) =
          Aᶜ.indicator 1 (h', (γ, u, Classical.arbitrary ↥M.Rset, h'.2)) := by
        have hc : ∀ r x', g h' (γ, u, r, x') =
            Aᶜ.indicator (1 : History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset × 𝒳 → ℝ≥0∞)
              (h', (γ, u, Classical.arbitrary ↥M.Rset, h'.2)) := fun _ _ ↦ rfl
        simp_rw [hc, lintegral_const, measure_univ, mul_one]
      simp_rw [hstep]
      rw [stationaryPolicy_kernel_apply, lintegral_dirac' _ Measurable.of_discrete]
      exact Set.indicator_of_notMem (not_not.mpr rfl) _
    rw [funext hγ, lintegral_zero]
  simp_rw [h0, lintegral_zero]

private lemma expectedResidualRegret_residualRegretCompactMDP_eq
    (π : PosteriorRule residualRegretCompactMDP)
    (μ : RandomizedPolicy residualRegretCompactMDP) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (n : ℕ) :
    expectedResidualRegret residualRegretCompactMDP π μ .paramB β (residualRegretValue β) () n =
      ∑' k : ℕ, β ^ k * ((1 / 2) * (trajMeasure residualRegretCompactMDP π μ .paramB ()).real
        {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1}) := by
  have hopt := isBellmanOptimal_residualRegretCompactMDP hβ0 hβ1
  rw [expectedResidualRegret_eq_neg_tsum_tdError residualRegretCompactMDP π μ hβ0 hβ1 hopt
    .paramB () n, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  let S : Set (SampleSpace Unit ResidualRegretControl TwoParam residualRegretCompactMDP.Rset) :=
    {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1}
  have hS : MeasurableSet S :=
    (measurable_controlVar (k + n)) (measurableSet_singleton ResidualRegretControl.ctrl1)
  have hcongr : (fun ω ↦ -(residualRegretCompactMDP.tdError .paramB β (residualRegretValue β)
      (stateVar (k + n) ω) (controlVar (k + n) ω))) =
      fun ω ↦ (1 / 2 : ℝ) * S.indicator (1 : SampleSpace Unit ResidualRegretControl TwoParam
        residualRegretCompactMDP.Rset → ℝ) ω := by
    ext ω; rw [tdError_residualRegretCompactMDP_paramB hβ1]
    by_cases hc : controlVar (k + n) ω = .ctrl1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, Set.indicator_of_mem hc, Pi.one_apply]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim, Set.indicator_of_notMem hc]; norm_num
  rw [← mul_neg, ← integral_neg, hcongr, integral_const_mul, integral_indicator_one hS]

/-- Constant control-`1` policy on `residualRegretCompactMDP`. -/
noncomputable def constCtrl1Policy : RandomizedPolicy residualRegretCompactMDP :=
  stationaryPolicy residualRegretCompactMDP (fun _ _ ↦ .ctrl1)
    (fun _ ↦ measurable_const) (fun _ _ ↦ by simp)
/-- Definitional formula for `constCtrl1Policy`. -/
theorem constCtrl1Policy_def :
    constCtrl1Policy = stationaryPolicy residualRegretCompactMDP (fun _ _ ↦ .ctrl1)
      (fun _ ↦ measurable_const) (fun _ _ ↦ by simp) := by rfl

/-- Constant control-`1` policy incurs constant expected residual regret `(1 / 2) / (1 - β)` for
all periods `n`. -/
theorem expectedResidualRegret_constCtrl1Policy (π : PosteriorRule residualRegretCompactMDP)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    expectedResidualRegret residualRegretCompactMDP π constCtrl1Policy .paramB β
      (residualRegretValue β) () n = (1 / 2) / (1 - β) := by
  rw [expectedResidualRegret_residualRegretCompactMDP_eq π constCtrl1Policy hβ0 hβ1 n]
  have hprob (k : ℕ) : (trajMeasure residualRegretCompactMDP π constCtrl1Policy .paramB ()).real
      {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1} = 1 := by
    have hae := ae_controlVar_stationaryPolicy residualRegretCompactMDP π
      (fun _ _ ↦ .ctrl1) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp) .paramB () (k + n)
    rw [← constCtrl1Policy_def] at hae
    have hset : (trajMeasure residualRegretCompactMDP π constCtrl1Policy .paramB ())
        {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1} = 1 :=
      (prob_compl_eq_zero_iff ((measurable_controlVar (k + n))
        (measurableSet_singleton ResidualRegretControl.ctrl1))).mp (ae_iff.mp hae)
    rw [measureReal_def, hset, ENNReal.toReal_one]
  simp_rw [hprob, mul_one, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring

/-- Universal upper bound `≤ (1 / 2) / (1 - β)` on expected residual regret in
`residualRegretCompactMDP` for any posterior rule `π` and any admissible randomized policy `μ`. -/
theorem expectedResidualRegret_residualRegretCompactMDP_le_half_div
    (π : PosteriorRule residualRegretCompactMDP) (μ : RandomizedPolicy residualRegretCompactMDP)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    expectedResidualRegret residualRegretCompactMDP π μ .paramB β (residualRegretValue β) () n ≤
      (1 / 2) / (1 - β) := by
  rw [expectedResidualRegret_residualRegretCompactMDP_eq π μ hβ0 hβ1 n]
  have hle (k : ℕ) : β ^ k * ((1 / 2) * (trajMeasure residualRegretCompactMDP π μ .paramB ()).real
      {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1}) ≤ β ^ k * (1 / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 k)
    have hp : (trajMeasure residualRegretCompactMDP π μ .paramB ()).real
        {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  have hsum1 : Summable (fun k : ℕ ↦ β ^ k * ((1 / 2) *
      (trajMeasure residualRegretCompactMDP π μ .paramB ()).real
        {ω | controlVar (k + n) ω = ResidualRegretControl.ctrl1})) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hβ0 k)
      (mul_nonneg (by norm_num) measureReal_nonneg)) hle
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right (1 / 2))
  refine (hsum1.tsum_le_tsum hle ((summable_geometric_of_lt_one hβ0 hβ1).mul_right
    (1 / 2))).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring

/-- Exact discounted series representation of expected residual regret for Thompson sampling on
`residualRegretCompactMDP`:
`ℛ_{()}^{τ,B}(n) = ∑' k, β ^ k * ((1 / 2) * 𝔼_{()}^{τ,B}[π_{k+n}(A)])`. -/
theorem expectedResidualRegret_thompsonPolicy_residualRegretCompactMDP
    (π : PosteriorRule residualRegretCompactMDP) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    let hopt := isBellmanOptimal_residualRegretCompactMDP hβ0 hβ1
    let τ := thompsonPolicy residualRegretCompactMDP hopt
    expectedResidualRegret residualRegretCompactMDP π τ .paramB β (residualRegretValue β) () n =
      ∑' k : ℕ, β ^ k * ((1 / 2) *
        expectedPosterior residualRegretCompactMDP π τ .paramB () (k + n) .paramA) := by
  intro hopt τ
  rw [expectedResidualRegret_residualRegretCompactMDP_eq π τ hβ0 hβ1 n]
  refine tsum_congr fun k ↦ ?_; congr 2; rw [expectedPosterior_eq_prob_paramVar_eq]
  have hae := ae_controlVar_stationaryPolicy residualRegretCompactMDP π residualRegretOptPolicy
    hopt.μ_measurable hopt.μ_admissible .paramB () (k + n)
  rw [← thompsonPolicy_def residualRegretCompactMDP hopt] at hae
  refine measureReal_congr ?_; filter_upwards [hae] with ω hω
  rw [hω]; cases paramVar (k + n) ω <;> simp

/-- Asymptotic discount optimality (vanishing expected residual regret as `n → ∞`) for Thompson
sampling on `residualRegretCompactMDP` whenever `(π₀ ()).real {.paramB} > 0`. -/
theorem tendsto_expectedResidualRegret_thompsonPolicy_residualRegretCompactMDP
    (π₀ : Kernel Unit TwoParam) [IsMarkovKernel π₀] (hπ₀ : 0 < (π₀ ()).real {.paramB})
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let hopt := isBellmanOptimal_residualRegretCompactMDP hβ0 hβ1
    let π := bayesPosterior residualRegretCompactMDP π₀
    let τ := thompsonPolicy residualRegretCompactMDP hopt
    Tendsto (expectedResidualRegret residualRegretCompactMDP π τ .paramB β
      (residualRegretValue β) ()) atTop (𝓝 0) := by
  intro hopt π τ
  obtain ⟨a, ha, b, hb, hbd⟩ := kim_expectedPosterior_error_bound residualRegretCompactMDP π₀ hopt
    isUniformlyIdentifiable_residualRegretCompactMDP_paramB () hπ₀
  have hep (t : ℕ) : expectedPosterior residualRegretCompactMDP π τ .paramB () t .paramA =
      1 - expectedPosterior residualRegretCompactMDP π τ .paramB () t .paramB := by
    rw [one_sub_expectedPosterior_eq_prob_paramVar_ne, expectedPosterior_eq_prob_paramVar_eq]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; cases paramVar t ω <;> simp
  have hle_exp (n : ℕ) : expectedResidualRegret residualRegretCompactMDP π τ .paramB β
      (residualRegretValue β) () n ≤ ((1 / 2) * a / (1 - β)) * Real.exp (-b * (n : ℝ)) := by
    rw [expectedResidualRegret_thompsonPolicy_residualRegretCompactMDP π hβ0 hβ1 n]
    have hterm (k : ℕ) : β ^ k * ((1 / 2) * expectedPosterior residualRegretCompactMDP π τ
        .paramB () (k + n) .paramA) ≤ β ^ k * ((1 / 2) * (a * Real.exp (-b * (n : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        (pow_nonneg hβ0 k)
      rw [hep (k + n)]
      refine (hbd (k + n)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    have hsum1 : Summable (fun k : ℕ ↦ β ^ k * ((1 / 2) *
        expectedPosterior residualRegretCompactMDP π τ .paramB () (k + n) .paramA)) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hβ0 k) (mul_nonneg (by norm_num)
        (by rw [expectedPosterior_eq_prob_paramVar_eq]; exact measureReal_nonneg)))
        hterm ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)
    refine (hsum1.tsum_le_tsum hterm ((summable_geometric_of_lt_one hβ0 hβ1).mul_right
      _)).trans_eq ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring
  have hlim : Tendsto (fun n : ℕ ↦ ((1 / 2) * a / (1 - β)) * Real.exp (-b * (n : ℝ)))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -b * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hb) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul ((1 / 2) * a / (1 - β))
  exact squeeze_zero (fun n ↦ expectedResidualRegret_nonneg residualRegretCompactMDP π τ
    .paramB hβ0 hβ1 hopt () n) hle_exp hlim

/-- Uniform prior `(1 / 2, 1 / 2)` on `TwoParam`. -/
noncomputable def residualRegretUniformPrior : Kernel Unit TwoParam :=
  Kernel.const Unit ((1 / 2 : ℝ≥0∞) • Measure.dirac .paramA +
    (1 / 2 : ℝ≥0∞) • Measure.dirac .paramB)
/-- Definitional formula for `residualRegretUniformPrior`. -/
theorem residualRegretUniformPrior_def :
    residualRegretUniformPrior = Kernel.const Unit ((1 / 2 : ℝ≥0∞) • Measure.dirac .paramA +
      (1 / 2 : ℝ≥0∞) • Measure.dirac .paramB) := by rfl

/-- `residualRegretUniformPrior` is a Markov kernel. -/
instance instIsMarkovKernelResidualRegretUniformPrior :
    IsMarkovKernel residualRegretUniformPrior := by
  refine ⟨fun _ ↦ ⟨?_⟩⟩
  simp only [residualRegretUniformPrior_def, Kernel.const_apply, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Real-valued prior weight of each parameter under `residualRegretUniformPrior` is `1 / 2`. -/
theorem residualRegretUniformPrior_real_singleton (γ : TwoParam) :
    (residualRegretUniformPrior ()).real {γ} = 1 / 2 := by
  rw [measureReal_def, residualRegretUniformPrior_def, Kernel.const_apply, add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton γ),
    Measure.dirac_apply' _ (measurableSet_singleton γ), smul_eq_mul, smul_eq_mul]
  cases γ <;> simp

private lemma likelihood_pos_residualRegretCompactMDP (γ : TwoParam) (k : ℕ)
    (h : History Unit ResidualRegretControl TwoParam residualRegretCompactMDP.Rset k) :
    0 < likelihood residualRegretCompactMDP γ k h :=
  let hid := isUniformlyIdentifiable_residualRegretCompactMDP γ
  likelihood_pos_of_pos _ γ k h (fun _ ↦ hid.f_pos γ _ _ _) (fun _ ↦ hid.q_pos γ _ _ _)

private lemma lintegral_likelihoodRatio_eq_one_aux
    (M : ParametricMDP Unit ResidualRegretControl TwoParam)
    (hidB : M.IsUniformlyIdentifiable .paramB)
    (π : PosteriorRule M) (μ : RandomizedPolicy M) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (likelihood M .paramA k (historyProj k ω) /
        likelihood M .paramB k (historyProj k ω))
      ∂trajMeasure M π μ .paramB () = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g (h : History Unit ResidualRegretControl TwoParam M.Rset k)
        (z : TwoParam × ResidualRegretControl × ↥M.Rset × Unit) : ℝ≥0∞ :=
      ENNReal.ofReal (likelihood M .paramA k h / likelihood M .paramB k h) *
        ENNReal.ofReal ((M.f .paramA h.2 z.2.1 z.2.2.1 * M.q .paramA h.2 z.2.1 z.2.2.2) /
          (M.f .paramB h.2 z.2.1 z.2.2.1 * M.q .paramB h.2 z.2.1 z.2.2.2))
    have hg : Measurable (Function.uncurry g) :=
      (ENNReal.measurable_ofReal.comp (((measurable_likelihood M TwoParam.paramA k).div
        (measurable_likelihood M TwoParam.paramB k)).comp measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp (Measurable.div
          (((M.f_measurable .paramA).comp ((measurable_fst.snd.prodMk
              measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.fst)).mul
            ((M.q_measurable .paramA).comp ((measurable_fst.snd.prodMk
              measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))
          (((M.f_measurable .paramB).comp ((measurable_fst.snd.prodMk
              measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.fst)).mul
            ((M.q_measurable .paramB).comp ((measurable_fst.snd.prodMk
              measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))))
    have hstep (ω) : ENNReal.ofReal (likelihood M .paramA (k + 1) (historyProj (k + 1) ω) /
        likelihood M .paramB (k + 1) (historyProj (k + 1) ω)) = g (historyProj k ω)
        (paramVar k ω, controlVar k ω, rewardVar k ω, stateVar (k + 1) ω) := by
      rw [likelihood_historyProj_succ, likelihood_historyProj_succ, mul_div_mul_comm]
      exact ENNReal.ofReal_mul
        (div_nonneg (likelihood_nonneg _ _ _ _) (likelihood_nonneg _ _ _ _))
    simp_rw [hstep]
    rw [lintegral_one_step_eq_lintegral_periodKernel M π μ .paramB () k hg]
    have hinner (h) : ∫⁻ z, g h z ∂periodKernel M π μ .paramB k h =
        ENNReal.ofReal (likelihood M .paramA k h / likelihood M .paramB k h) := by
      have hgm : Measurable (g h) := hg.comp (measurable_prodMk_left (x := h))
      rw [lintegral_periodKernel M π μ .paramB k h hgm]
      have hγ (γ : TwoParam) : ∫⁻ u, ∫⁻ r, ∫⁻ y, g h (γ, u, r, y)
          ∂M.transitionKernel .paramB (h.2, u) ∂M.rewardKernel .paramB (h.2, u)
          ∂μ.kernel k (h, γ) =
          ENNReal.ofReal (likelihood M .paramA k h / likelihood M .paramB k h) := by
        have hu (u : ResidualRegretControl) : ∫⁻ r, ∫⁻ y, g h (γ, u, r, y)
            ∂M.transitionKernel .paramB (h.2, u) ∂M.rewardKernel .paramB (h.2, u) =
            ENNReal.ofReal (likelihood M .paramA k h / likelihood M .paramB k h) := by
          let φ : ↥M.Rset × Unit → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
            ((M.f .paramA h.2 u z.1 * M.q .paramA h.2 u z.2) /
              (M.f .paramB h.2 u z.1 * M.q .paramB h.2 u z.2))
          have hφ : Measurable φ := ENNReal.measurable_ofReal.comp
            ((((M.measurable_f .paramA h.2 u).comp measurable_fst).mul
              ((M.measurable_q .paramA h.2 u).comp measurable_snd)).div
              (((M.measurable_f .paramB h.2 u).comp measurable_fst).mul
                ((M.measurable_q .paramB h.2 u).comp measurable_snd)))
          simp_rw [g, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          change _ * ∫⁻ r, ∫⁻ y, φ (r, y) ∂M.transitionKernel .paramB (h.2, u)
              ∂M.rewardKernel .paramB (h.2, u) = _
          rw [← M.lintegral_jointKernel .paramB (h.2, u) hφ,
            M.lintegral_jointKernel_eq_prod .paramB (h.2, u) hφ]
          have hcongr (z : ↥M.Rset × Unit) : ENNReal.ofReal (M.f .paramB h.2 u z.1 *
              M.q .paramB h.2 u z.2) * φ z =
              ENNReal.ofReal (M.f .paramA h.2 u z.1 * M.q .paramA h.2 u z.2) := by
            have hpB := mul_pos (hidB.f_pos .paramB h.2 u z.1) (hidB.q_pos .paramB h.2 u z.2)
            dsimp only [φ]; rw [← ENNReal.ofReal_mul hpB.le, mul_div_cancel₀ _ hpB.ne']
          have h1 : (∫⁻ z, ENNReal.ofReal (M.f .paramA h.2 u z.1 * M.q .paramA h.2 u z.2)
              ∂(M.lam.prod M.eta)) = 1 := by
            have hk := M.lintegral_jointKernel_eq_prod .paramA (h.2, u) (g := fun _ ↦ 1)
              measurable_const
            simp only [lintegral_const, measure_univ, mul_one] at hk; exact hk.symm
          simp_rw [hcongr, h1, mul_one]
        simp_rw [hu, lintegral_const, measure_univ, mul_one]
      simp_rw [hγ, lintegral_const, measure_univ, mul_one]
    simp_rw [hinner]; exact ih

/-- Expected likelihood ratio `𝔼_{()}^{π,μ,B}[L_k^A / L_k^B] = 1` for every `k : ℕ` on
`residualRegretCompactMDP`. -/
theorem integral_likelihoodRatio_residualRegretCompactMDP
    (π : PosteriorRule residualRegretCompactMDP) (μ : RandomizedPolicy residualRegretCompactMDP)
    (k : ℕ) :
    ∫ ω, likelihood residualRegretCompactMDP .paramA k (historyProj k ω) /
        likelihood residualRegretCompactMDP .paramB k (historyProj k ω)
      ∂trajMeasure residualRegretCompactMDP π μ .paramB () = 1 := by
  have hm : Measurable (fun ω ↦ likelihood residualRegretCompactMDP TwoParam.paramA k
      (historyProj k ω) /
      likelihood residualRegretCompactMDP TwoParam.paramB k (historyProj k ω)) :=
    ((measurable_likelihood _ TwoParam.paramA k).comp (measurable_historyProj k)).div
      ((measurable_likelihood _ TwoParam.paramB k).comp (measurable_historyProj k))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦
      div_nonneg (likelihood_nonneg _ _ _ _) (likelihood_nonneg _ _ _ _)) hm.aestronglyMeasurable,
    lintegral_likelihoodRatio_eq_one_aux residualRegretCompactMDP
      isUniformlyIdentifiable_residualRegretCompactMDP_paramB π μ k, ENNReal.toReal_one]

private lemma expectedPosterior_paramA_le_half_sub
    (μ : RandomizedPolicy residualRegretCompactMDP) (k : ℕ) (c : ℝ)
    (hc : ∀ ω, c ≤ (likelihood residualRegretCompactMDP .paramA k (historyProj k ω) /
        likelihood residualRegretCompactMDP .paramB k (historyProj k ω) - 1) ^ 2 /
      (4 * (likelihood residualRegretCompactMDP .paramA k (historyProj k ω) /
        likelihood residualRegretCompactMDP .paramB k (historyProj k ω) + 1))) :
    expectedPosterior residualRegretCompactMDP
      (bayesPosterior residualRegretCompactMDP residualRegretUniformPrior) μ .paramB ()
      k .paramA ≤ 1 / 2 - c := by
  let π := bayesPosterior residualRegretCompactMDP residualRegretUniformPrior
  let Q := trajMeasure residualRegretCompactMDP π μ .paramB ()
  let R (ω : SampleSpace Unit ResidualRegretControl TwoParam residualRegretCompactMDP.Rset) :
      ℝ := likelihood residualRegretCompactMDP .paramA k (historyProj k ω) /
    likelihood residualRegretCompactMDP .paramB k (historyProj k ω)
  have hint_R : Integrable R Q := by
    refine ⟨(((measurable_likelihood _ TwoParam.paramA k).comp (measurable_historyProj k)).div
      ((measurable_likelihood _ TwoParam.paramB k).comp
        (measurable_historyProj k))).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    simp_rw [R, Real.eNorm_of_nonneg (div_nonneg (likelihood_nonneg _ _ _ _)
      (likelihood_nonneg _ _ _ _))]
    rw [lintegral_likelihoodRatio_eq_one_aux residualRegretCompactMDP
      isUniformlyIdentifiable_residualRegretCompactMDP_paramB]; exact ENNReal.one_lt_top
  have hint_post : Integrable (fun ω ↦ (π.kernel k (historyProj k ω)).real {.paramA}) Q := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ ↦ ?_)
    · simp_rw [measureReal_def]
      exact (ENNReal.measurable_toReal.comp ((Kernel.measurable_coe (π.kernel k)
        (measurableSet_singleton .paramA)).comp (measurable_historyProj k))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hint_sub : Integrable (fun ω ↦ (R ω - 1) / 4) Q :=
    (hint_R.sub (integrable_const 1)).div_const 4
  have hint_lin : Integrable (fun ω ↦ (1 / 2 : ℝ) + (R ω - 1) / 4) Q :=
    (integrable_const (1 / 2 : ℝ)).fun_add hint_sub
  have hae : (fun ω ↦ (π.kernel k (historyProj k ω)).real {.paramA}) ≤ᵐ[Q]
      fun ω ↦ (1 / 2 : ℝ) + (R ω - 1) / 4 - c := by
    filter_upwards [ae_bayesPosterior_real_singleton residualRegretCompactMDP
        residualRegretUniformPrior π μ
        (by simp [residualRegretUniformPrior_real_singleton]) k .paramA,
      ae_stateVar_zero residualRegretCompactMDP π μ .paramB ()] with ω hω hx₀
    have hden : bayesDenom residualRegretCompactMDP residualRegretUniformPrior k
        (historyProj k ω) =
        likelihood residualRegretCompactMDP .paramA k (historyProj k ω) * (1 / 2) +
          likelihood residualRegretCompactMDP .paramB k (historyProj k ω) * (1 / 2) := by
      rw [bayesDenom_def, Fintype.sum_eq_add .paramA .paramB (by decide)
        (fun x hx ↦ by cases x <;> simp at hx), historyInitState_historyProj, hx₀,
        residualRegretUniformPrior_real_singleton, residualRegretUniformPrior_real_singleton]
    have hLB := likelihood_pos_residualRegretCompactMDP .paramB k (historyProj k ω)
    have hpost : (π.kernel k (historyProj k ω)).real {.paramA} = R ω / (R ω + 1) := by
      dsimp only [R]; rw [hω, hden, residualRegretUniformPrior_real_singleton]
      field_simp [hLB.ne']
    have hR : 0 < R ω := div_pos (likelihood_pos_residualRegretCompactMDP .paramA k _) hLB
    have hsplit : R ω / (R ω + 1) = 1 / 2 + (R ω - 1) / 4 - (R ω - 1) ^ 2 / (4 * (R ω + 1)) := by
      field_simp; ring
    rw [hpost, hsplit]; linarith [hc ω]
  have hint_div : ∫ ω, (R ω - 1) / 4 ∂Q = 0 := by
    rw [integral_div, integral_sub hint_R (integrable_const 1),
      integral_likelihoodRatio_residualRegretCompactMDP π μ k,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
  rw [expectedPosterior_def]
  have hint_subc : Integrable (fun ω ↦ (1 / 2 : ℝ) + (R ω - 1) / 4 - c) Q :=
    Integrable.sub hint_lin (integrable_const c)
  refine (integral_mono_ae hint_post hint_subc hae).trans_eq ?_
  rw [integral_sub hint_lin (integrable_const c),
    integral_add (integrable_const (1 / 2 : ℝ)) hint_sub, integral_const, integral_const,
    probReal_univ]
  simp only [smul_eq_mul, one_mul, hint_div, add_zero]

/-- Under the uniform prior, `𝔼_{()}^{μ,B}[π_k(A)] ≤ 1 / 2` for every period `k` and policy `μ`.
-/
theorem expectedPosterior_paramA_le_half (μ : RandomizedPolicy residualRegretCompactMDP)
    (k : ℕ) : expectedPosterior residualRegretCompactMDP
      (bayesPosterior residualRegretCompactMDP residualRegretUniformPrior) μ .paramB ()
      k .paramA ≤ 1 / 2 := by
  simpa only [sub_zero] using expectedPosterior_paramA_le_half_sub μ k 0 fun ω ↦
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (div_nonneg
      (likelihood_nonneg _ _ _ _) (likelihood_nonneg _ _ _ _)) zero_le_one))

/-- At period `k = 1`, `𝔼_{()}^{μ,B}[π_1(A)] ≤ 1 / 2 - 1 / 84 < 1 / 2` for every policy `μ`
under the uniform prior. -/
theorem expectedPosterior_paramA_step_one_lt_half
    (μ : RandomizedPolicy residualRegretCompactMDP) : expectedPosterior residualRegretCompactMDP
      (bayesPosterior residualRegretCompactMDP residualRegretUniformPrior) μ .paramB ()
      1 .paramA < 1 / 2 := by
  have hle := expectedPosterior_paramA_le_half_sub μ 1 (1 / 84) fun ω ↦ by
    have hR_eq : likelihood residualRegretCompactMDP .paramA 1 (historyProj 1 ω) /
          likelihood residualRegretCompactMDP .paramB 1 (historyProj 1 ω) =
        residualRegretCompactMDP.f .paramA (stateVar 0 ω) (controlVar 0 ω) (rewardVar 0 ω) /
          residualRegretCompactMDP.f .paramB (stateVar 0 ω) (controlVar 0 ω) (rewardVar 0 ω) := by
      rw [likelihood_historyProj_succ, likelihood_historyProj_succ, likelihood_zero,
        likelihood_zero, one_mul, one_mul, residualRegretCompactMDP_q_eq,
        residualRegretCompactMDP_q_eq, mul_one, mul_one]
    rw [hR_eq, residualRegretCompactMDP_f_eq, residualRegretCompactMDP_f_eq]
    have hr : (rewardVar 0 ω : ℝ) = 0 ∨ (rewardVar 0 ω : ℝ) = 1 := (rewardVar 0 ω).2
    rcases hr with hr | hr <;> rw [hr] <;> cases controlVar 0 ω <;>
      simp [residualRegretGaussianMean_def] <;> norm_num
  linarith

/-- Strict inequality under `0 < β < 1` and the uniform prior at `n = 0`: future learning
reduces `expectedResidualRegret` strictly below
`(4 / 5) / (1 - β) - (𝔼[π_0(A)] * (3 / 10) / (1 - β) + 𝔼[π_0(B)] * (4 / 5) / (1 - β))`. -/
theorem expectedResidualRegret_thompsonPolicy_zero_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let hopt := isBellmanOptimal_residualRegretCompactMDP hβ0.le hβ1
    let π := bayesPosterior residualRegretCompactMDP residualRegretUniformPrior
    let τ := thompsonPolicy residualRegretCompactMDP hopt
    expectedResidualRegret residualRegretCompactMDP π τ .paramB β (residualRegretValue β) () 0 <
      (4 / 5) / (1 - β) -
        (expectedPosterior residualRegretCompactMDP π τ .paramB () 0 .paramA *
            ((3 / 10) / (1 - β)) +
          expectedPosterior residualRegretCompactMDP π τ .paramB () 0 .paramB *
            ((4 / 5) / (1 - β))) := by
  intro hopt π τ
  have he0 (γ : TwoParam) : expectedPosterior residualRegretCompactMDP π τ .paramB () 0 γ =
      1 / 2 := by
    rw [expectedPosterior_def]
    have hae : ∀ᵐ ω ∂trajMeasure residualRegretCompactMDP π τ .paramB (),
        (π.kernel 0 (historyProj 0 ω)).real {γ} = 1 / 2 := by
      filter_upwards [ae_stateVar_zero residualRegretCompactMDP π τ .paramB ()] with ω hω
      rw [historyProj_zero, hω, bayesPosterior_zero_apply,
        residualRegretUniformPrior_real_singleton]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [he0 .paramA, he0 .paramB,
    expectedResidualRegret_thompsonPolicy_residualRegretCompactMDP π hβ0.le hβ1 0]
  have hle (k : ℕ) : β ^ k * ((1 / 2) * expectedPosterior residualRegretCompactMDP π τ .paramB
      () (k + 0) .paramA) ≤ β ^ k * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [expectedPosterior_paramA_le_half τ (k + 0)])
      (pow_nonneg hβ0.le k)
  have hlt1 : β ^ 1 * ((1 / 2) * expectedPosterior residualRegretCompactMDP π τ .paramB
      () (1 + 0) .paramA) < β ^ 1 * (1 / 4) :=
    mul_lt_mul_of_pos_left (by linarith [expectedPosterior_paramA_step_one_lt_half τ])
      (pow_pos hβ0 1)
  have hnn (k : ℕ) : 0 ≤ β ^ k * ((1 / 2) * expectedPosterior residualRegretCompactMDP π τ
      .paramB () (k + 0) .paramA) :=
    mul_nonneg (pow_nonneg hβ0.le k) (mul_nonneg (by norm_num)
      (by rw [expectedPosterior_eq_prob_paramVar_eq]; exact measureReal_nonneg))
  refine (Summable.tsum_lt_tsum_of_nonneg hnn hle hlt1
    ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right (1 / 4))).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1]; ring

/-! ### Part 3: Unbounded-LLR and infinite-measure counterexamples -/

private def unboundedLlrRset : Set ℝ := {(0 : ℝ)}
private def ulR0 : ↥unboundedLlrRset := ⟨0, Set.mem_singleton 0⟩

/-- Geometric dominating probability measure `∑_{y=0}^∞ 2^{-(y+1)} δ_y` on `ℕ`. -/
noncomputable def unboundedLlrEta : Measure ℕ :=
  Measure.sum fun y : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (y + 1)) • Measure.dirac y
/-- Definitional formula for `unboundedLlrEta`. -/
theorem unboundedLlrEta_def :
    unboundedLlrEta = Measure.sum fun y : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (y + 1)) • Measure.dirac y := by
  rfl
/-- Singleton evaluation of `unboundedLlrEta`. -/
theorem unboundedLlrEta_singleton (y : ℕ) :
    unboundedLlrEta {y} = (1 / 2 : ℝ≥0∞) ^ (y + 1) := by
  rw [unboundedLlrEta_def, Measure.sum_smul_dirac_singleton]

/-- `unboundedLlrEta` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureUnboundedLlrEta : IsProbabilityMeasure unboundedLlrEta where
  measure_univ := by
    rw [unboundedLlrEta_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    rw [ENNReal.tsum_geometric_add_one]
    have h12 : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by
      rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from by norm_num]; simp
    rw [h12]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def unboundedLlrQ (γ : TwoParam) (_ : ℕ) (_ : Unit) (y : ℕ) : ℝ :=
  match γ with | .paramA => 1 | .paramB => 1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y

private lemma unboundedLlrQ_ge_half (γ : TwoParam) (x : ℕ) (u : Unit) (y : ℕ) :
    (1 / 2 : ℝ) ≤ unboundedLlrQ γ x u y := by
  cases γ with
  | paramA => simp [unboundedLlrQ]; norm_num
  | paramB =>
    simp only [unboundedLlrQ]; linarith [show (0 : ℝ) ≤ (1 / 4) * (3 / 2 : ℝ) ^ y by positivity]

private lemma unboundedLlrQ_lintegral (γ : TwoParam) (x : ℕ) (u : Unit) :
    ∫⁻ y, ENNReal.ofReal (unboundedLlrQ γ x u y) ∂unboundedLlrEta = 1 := by
  cases γ with
  | paramA =>
    simp only [unboundedLlrQ, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
  | paramB =>
    rw [unboundedLlrEta_def, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, unboundedLlrQ]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hterm (y : ℕ) : ((1 / 2 : ℝ≥0∞) ^ (y + 1)) *
        ENNReal.ofReal (1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y) =
        ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2) ^ y + (1 / 8) * (3 / 4) ^ y) := by
      rw [hhalf, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc (1 / 2 : ℝ) ^ (y + 1) * (1 / 2 + 1 / 4 * (3 / 2) ^ y)
          = 1 / 4 * (1 / 2) ^ y + 1 / 8 * ((1 / 2 : ℝ) * (3 / 2)) ^ y := by
            rw [mul_pow, pow_succ']; ring
        _ = 1 / 4 * (1 / 2) ^ y + 1 / 8 * (3 / 4) ^ y := by norm_num
    have hs1 : Summable (fun y : ℕ ↦ (1 / 4 : ℝ) * (1 / 2) ^ y) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs2 : Summable (fun y : ℕ ↦ (1 / 8 : ℝ) * (3 / 4) ^ y) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hs1.add hs2),
      hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

/-- Countably infinite state-space `ParametricMDP ℕ Unit TwoParam` with geometric dominating
transition measure and unbounded transition density ratios. -/
noncomputable def unboundedLlrMDP : ParametricMDP ℕ Unit TwoParam where
  Rset := unboundedLlrRset
  Rset_nonneg := by rintro r rfl; norm_num
  isCompact_Rset := isCompact_singleton
  lam := Measure.dirac ulR0
  sigmaFinite_lam := inferInstance
  eta := unboundedLlrEta
  sigmaFinite_eta := inferInstance
  admissible := fun _ ↦ Set.univ
  isCompact_admissible := fun _ ↦ isCompact_univ
  admissible_nonempty := fun _ ↦ ⟨(), trivial⟩
  admissible_iUnion_eq_univ := by ext u; simp
  measurableSet_admissiblePairs := by
    rw [show {p : ℕ × Unit | p.2 ∈ (Set.univ : Set Unit)} = Set.univ from by simp]
    exact MeasurableSet.univ
  f := fun _ _ _ _ ↦ 1
  f_measurable := fun _ ↦ measurable_const
  f_continuous := fun _ _ _ ↦ continuous_const
  f_nonneg := fun _ _ _ _ ↦ zero_le_one
  f_lintegral_eq_one := fun _ _ _ ↦ by
    change ∫⁻ _, ENNReal.ofReal (1 : ℝ) ∂Measure.dirac ulR0 = 1; simp
  q := unboundedLlrQ
  q_measurable := fun _ ↦ Measurable.of_discrete
  q_nonneg := fun γ x u y ↦ by linarith [unboundedLlrQ_ge_half γ x u y]
  q_lintegral_eq_one := unboundedLlrQ_lintegral

private lemma unboundedLlrMDP_f_eq (γ : TwoParam) (x : ℕ) (u : Unit)
    (r : ↥unboundedLlrMDP.Rset) : unboundedLlrMDP.f γ x u r = 1 := by rfl
private lemma unboundedLlrMDP_q_eq (γ : TwoParam) (x : ℕ) (u : Unit) (y : ℕ) :
    unboundedLlrMDP.q γ x u y = unboundedLlrQ γ x u y := by rfl
private lemma unboundedLlrMDP_eta_eq : unboundedLlrMDP.eta = unboundedLlrEta := by rfl

private lemma unboundedLlrMDP_jointKL_pos {θ γ : TwoParam} (hγ : γ ≠ θ) (x : ℕ) (u : Unit) :
    0 < unboundedLlrMDP.jointKL θ γ x u := by
  rw [pos_iff_ne_zero, ne_eq, unboundedLlrMDP.jointKL_eq_zero_iff]
  intro heq
  have hs := congrArg (fun m : Measure (↥unboundedLlrMDP.Rset × ℕ) ↦
    m (Set.univ ×ˢ ({0} : Set ℕ))) heq
  rw [unboundedLlrMDP.jointKernel_apply_prod, unboundedLlrMDP.jointKernel_apply_prod,
    measure_univ, measure_univ, one_mul, one_mul, unboundedLlrMDP.transitionKernel_apply',
    unboundedLlrMDP.transitionKernel_apply', Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    unboundedLlrMDP_eta_eq, unboundedLlrEta_singleton] at hs
  have hs_real := congrArg ENNReal.toReal hs
  simp only [smul_eq_mul] at hs_real
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, unboundedLlrMDP_q_eq, unboundedLlrMDP_q_eq,
    ENNReal.toReal_ofReal (by linarith [unboundedLlrQ_ge_half θ x u 0]),
    ENNReal.toReal_ofReal (by linarith [unboundedLlrQ_ge_half γ x u 0])] at hs_real
  have hq := mul_left_cancel₀ (by simp : ((1 / 2 : ℝ≥0∞) ^ (0 + 1)).toReal ≠ 0) hs_real
  simp only [unboundedLlrQ] at hq
  rcases θ with _ | _ <;> rcases γ with _ | _ <;>
    first | exact absurd rfl hγ | norm_num at hq

/-- `unboundedLlrMDP` satisfies `ParametricMDP.IsUniformlyIdentifiable` for both parameters. -/
theorem isUniformlyIdentifiable_unboundedLlrMDP (θ : TwoParam) :
    unboundedLlrMDP.IsUniformlyIdentifiable θ where
  f_inf_pos γ := by
    refine lt_of_lt_of_le zero_lt_one (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨_, rfl⟩; dsimp only; rw [unboundedLlrMDP_f_eq]
  q_inf_pos γ := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨⟨x, u, y⟩, rfl⟩; dsimp only; rw [unboundedLlrMDP_q_eq]
    exact unboundedLlrQ_ge_half γ x u y
  kl_inf_pos γ hγ := by
    have hker (δ : TwoParam) (x : ℕ) (u : Unit) :
        unboundedLlrMDP.jointKernel δ (x, u) = unboundedLlrMDP.jointKernel δ (0, ()) := by
      rw [unboundedLlrMDP.jointKernel_eq_withDensity_prod,
        unboundedLlrMDP.jointKernel_eq_withDensity_prod]
      congr 1
    have hconst (x : ℕ) (u : Unit) :
        unboundedLlrMDP.jointKL θ γ x u = unboundedLlrMDP.jointKL θ γ 0 () := by
      rw [unboundedLlrMDP.jointKL_def, unboundedLlrMDP.jointKL_def, hker θ x u, hker γ x u]
    simp_rw [hconst]
    exact lt_of_lt_of_le (unboundedLlrMDP_jointKL_pos hγ 0 ())
      (le_iInf fun _ ↦ le_iInf fun _ ↦ le_rfl)

private lemma trajMeasure_unboundedLlrMDP_stateVar_one_pos
    (π : PosteriorRule unboundedLlrMDP) (μ : RandomizedPolicy unboundedLlrMDP) (y : ℕ) :
    0 < (trajMeasure unboundedLlrMDP π μ .paramB 0) {ω | stateVar 1 ω = y} := by
  let E : Set (SampleSpace ℕ Unit TwoParam unboundedLlrMDP.Rset) := {ω | stateVar 1 ω = y}
  have hE : MeasurableSet E := (measurable_stateVar 1) (measurableSet_singleton y)
  let g (_ : History ℕ Unit TwoParam unboundedLlrMDP.Rset 0)
      (z : TwoParam × Unit × ↥unboundedLlrMDP.Rset × ℕ) : ℝ≥0∞ :=
    if z.2.2.2 = y then 1 else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd.snd.snd.snd measurable_const)
      measurable_const measurable_const
  have hind (ω) : E.indicator 1 ω = g (historyProj 0 ω)
      (paramVar 0 ω, controlVar 0 ω, rewardVar 0 ω, stateVar 1 ω) := by
    simp only [E, g, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> rfl
  change 0 < (trajMeasure unboundedLlrMDP π μ .paramB 0) E
  rw [← lintegral_indicator_one hE]
  simp_rw [hind]
  rw [lintegral_one_step_eq_lintegral_periodKernel unboundedLlrMDP π μ .paramB 0 0 hg]
  have hval (h' : History ℕ Unit TwoParam unboundedLlrMDP.Rset 0) :
      ∫⁻ z, g h' z ∂periodKernel unboundedLlrMDP π μ .paramB 0 h' =
        unboundedLlrEta {y} * ENNReal.ofReal (1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y) := by
    have hgm : Measurable (g h') := hg.comp (measurable_prodMk_left (x := h'))
    rw [lintegral_periodKernel unboundedLlrMDP π μ .paramB 0 h' hgm]
    have hfx : ∀ γ u r, (fun x' : ℕ ↦ g h' (γ, u, r, x')) = ({y} : Set ℕ).indicator 1 := by
      intro _ _ _; ext x'; simp only [g, Set.indicator_apply, Set.mem_singleton_iff]
      split_ifs <;> rfl
    have hx (γ u r) : ∫⁻ x', g h' (γ, u, r, x')
        ∂unboundedLlrMDP.transitionKernel .paramB (h'.2, u) =
        unboundedLlrEta {y} * ENNReal.ofReal (1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y) := by
      rw [hfx, lintegral_indicator_one (measurableSet_singleton y),
        unboundedLlrMDP.transitionKernel_apply', Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, unboundedLlrMDP_eta_eq,
        unboundedLlrMDP_q_eq]; rfl
    simp_rw [hx]; simp only [lintegral_const, measure_univ, mul_one]
  simp_rw [hval, lintegral_const, measure_univ, mul_one, unboundedLlrEta_singleton]
  exact ENNReal.mul_pos (pow_ne_zero _ (by norm_num)) (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma ae_condExp_const_of_stateVar_zero {𝒳 𝒰 P : Type*}
    [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
    [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
    (M : ParametricMDP 𝒳 𝒰 P) (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (φ : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) :
    ∃ c : ℝ, (trajMeasure M π μ θ x₀)[φ | historyFiltration 0] =ᵐ[trajMeasure M π μ θ x₀]
      fun _ ↦ c := by
  let Q := trajMeasure M π μ θ x₀; let g := Q[φ | historyFiltration 0]
  have ⟨u₀⟩ := M.nonempty_control; have ⟨r₀⟩ := M.instNonemptyRset
  let ω₀ : SampleSpace 𝒳 𝒰 P M.Rset := fun _ ↦ (x₀, θ, u₀, r₀)
  refine ⟨g ω₀, ?_⟩
  have hS : MeasurableSet[historyFiltration 0] (g ⁻¹' {g ω₀}) :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton (g ω₀))
  rw [historyFiltration_apply] at hS; obtain ⟨A, _, hA⟩ := hS
  have h0_mem : (Fin.elim0, x₀) ∈ A := by
    have hω0 : ω₀ ∈ historyProj 0 ⁻¹' A := by rw [hA]; exact Set.mem_singleton (g ω₀)
    have hp0 : historyProj 0 ω₀ = (Fin.elim0, x₀) := by rw [historyProj_zero]; simp [ω₀]
    rwa [Set.mem_preimage, hp0] at hω0
  filter_upwards [ae_stateVar_zero M π μ θ x₀] with ω hω
  exact show ω ∈ g ⁻¹' {g ω₀} by rw [← hA, Set.mem_preimage, historyProj_zero, hω]; exact h0_mem

/-- On `unboundedLlrMDP`, `ParametricMDP.IsUniformlyIdentifiable` holds for both parameters, yet
for every posterior rule `π`, randomized policy `μ`, and constant `d : ℝ`, both the one-step
log-likelihood ratio `|log Λ_1^A|` and its centered martingale increment
`|log Λ_1^A - 𝔼[log Λ_1^A | ℱ_0]|` fail to be bounded by `d`. -/
theorem exists_parametricMDP_assumption1_unbounded_llr :
    ∃ M : ParametricMDP ℕ Unit TwoParam,
      M.IsUniformlyIdentifiable .paramB ∧
      M.IsUniformlyIdentifiable .paramA ∧
      ∀ (π : PosteriorRule M) (μ : RandomizedPolicy M) (d : ℝ),
        (∃ ω, d < |Real.log (stepDensityRatio M .paramB .paramA 1 ω)|) ∧
        ¬ ∀ᵐ ω ∂trajMeasure M π μ .paramB 0,
          |Real.log (stepDensityRatio M .paramB .paramA 1 ω) -
            (trajMeasure M π μ .paramB 0)[fun ω' ↦
              Real.log (stepDensityRatio M .paramB .paramA 1 ω') |
              historyFiltration 0] ω| ≤ d := by
  refine ⟨unboundedLlrMDP, isUniformlyIdentifiable_unboundedLlrMDP .paramB,
    isUniformlyIdentifiable_unboundedLlrMDP .paramA, fun π μ d ↦ ?_⟩
  let Q := trajMeasure unboundedLlrMDP π μ .paramB 0
  obtain ⟨c, hc⟩ := ae_condExp_const_of_stateVar_zero unboundedLlrMDP π μ .paramB 0
    (fun ω' ↦ Real.log (stepDensityRatio unboundedLlrMDP .paramB .paramA 1 ω'))
  have hstep_eq (ω : SampleSpace ℕ Unit TwoParam unboundedLlrMDP.Rset) :
      stepDensityRatio unboundedLlrMDP .paramB .paramA 1 ω =
        1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ (stateVar 1 ω) := by
    rw [stepDensityRatio_succ, unboundedLlrMDP_f_eq, unboundedLlrMDP_f_eq,
      unboundedLlrMDP_q_eq, unboundedLlrMDP_q_eq]; simp [unboundedLlrQ]
  obtain ⟨y, hy⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 3 / 2)) (4 * Real.exp (max 0 d + |c|) + 1)).exists
  have hlog_gt : max 0 d + |c| < Real.log (1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  have hd1 : d < |Real.log (1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y)| := by
    rw [abs_of_pos ((add_nonneg (le_max_left _ _) (abs_nonneg c)).trans_lt hlog_gt)]
    linarith [le_max_right (0 : ℝ) d, abs_nonneg c]
  have hd2 : d < |Real.log (1 / 2 + (1 / 4) * (3 / 2 : ℝ) ^ y) - c| := by
    rw [abs_of_pos (by linarith [le_max_left (0 : ℝ) d, le_abs_self c])]
    linarith [le_max_right (0 : ℝ) d, le_abs_self c]
  let r₀ : ↥unboundedLlrMDP.Rset := ⟨0, Set.mem_singleton 0⟩
  refine ⟨⟨fun _ ↦ (y, .paramB, (), r₀), by rw [hstep_eq, stateVar_apply]; exact hd1⟩,
    fun hle ↦ ?_⟩
  have hEy_pos := trajMeasure_unboundedLlrMDP_stateVar_one_pos π μ y
  have hEy_null : Q {ω | stateVar 1 ω = y} = 0 := by
    refine measure_mono_null (fun ω (hω : stateVar 1 ω = y) ↦ ?_) (ae_iff.mp (hc.and hle))
    rintro ⟨hcω, hleω⟩; rw [hstep_eq, hω, hcω] at hleω; linarith
  exact hEy_pos.ne' hEy_null

/-- `unboundedLlrMDP` also satisfies `ParametricMDP.IsBellmanOptimal` for every `0 ≤ β < 1` with
zero optimal value `fun _ _ ↦ 0` and control `fun _ _ ↦ ()`. -/
theorem isBellmanOptimal_unboundedLlrMDP {β : ℝ} (_hβ0 : 0 ≤ β) (_hβ1 : β < 1) :
    unboundedLlrMDP.IsBellmanOptimal β (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ ()) := by
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ ⟨0, fun _ ↦ by norm_num⟩,
    fun _ ↦ measurable_const, fun _ _ ↦ trivial, fun γ x _ _ ↦ ?_, fun γ x ↦ ?_⟩
  all_goals
    rw [ParametricMDP.bellmanEval_def, ParametricMDP.expectedReward_def]
    have hr : ∫ r : ↥unboundedLlrMDP.Rset, (r : ℝ) * unboundedLlrMDP.f γ x () r
        ∂unboundedLlrMDP.lam = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun r ↦ by
        have hr0 : (r : ℝ) = 0 := r.2
        simp [hr0])
    simp [hr]

/-- Existence of a valid `ParametricMDP` whose compact reward support `Rset ⊂ ℝ_+` carries a
`σ`-finite dominating measure `lam` with `lam Set.univ = ⊤`. -/
theorem exists_sigmaFinite_compact_infinite_lam_mdp :
    ∃ M : ParametricMDP Unit Unit TwoParam,
      IsCompact M.Rset ∧ SigmaFinite M.lam ∧ M.lam Set.univ = ⊤ := by
  let S : Set ℝ := insert (0 : ℝ) (Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
  have hS_comp : IsCompact S := tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range
  have hS_nn : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro r (rfl | ⟨n, rfl⟩) <;> positivity
  let pt (n : ℕ) : ↥S := ⟨(1 : ℝ) / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩
  have hpt_inj : Function.Injective pt := by
    intro m n h
    have hv : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
    have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_inj.mp (by simpa only [one_div] using hv)
    exact_mod_cast (by linarith : (m : ℝ) = n)
  let lam : Measure ↥S := Measure.sum fun n : ℕ ↦ Measure.dirac (pt n)
  have hS_cnt : Countable ↥S := ((Set.countable_range _).insert 0).to_subtype
  have hlam_sing (r : ↥S) : lam {r} < ⊤ := by
    rw [Measure.sum_apply _ (measurableSet_singleton r)]
    by_cases hex : ∃ n : ℕ, pt n = r
    · obtain ⟨n, rfl⟩ := hex
      have hts : (∑' k : ℕ, Measure.dirac (pt k) ({pt n} : Set ↥S)) = 1 := by
        rw [tsum_eq_single n]
        · simp
        · intro k hk
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          simp [mt (fun h ↦ hpt_inj h) hk]
      rw [hts]; exact ENNReal.one_lt_top
    · have hts : (∑' k : ℕ, Measure.dirac (pt k) ({r} : Set ↥S)) = 0 := by
        refine tsum_eq_zero_iff.mpr fun k ↦ ?_
        rw [Measure.dirac_apply' _ (measurableSet_singleton r)]
        exact Set.indicator_of_notMem (show pt k ∉ ({r} : Set ↥S) from fun hk ↦ hex ⟨k, hk⟩) _
      rw [hts]; exact ENNReal.zero_lt_top
  have hlam_sf : SigmaFinite lam := by
    refine Measure.sigmaFinite_of_countable (S := Set.range fun r : ↥S ↦ ({r} : Set ↥S))
      (Set.countable_range _) (by rintro _ ⟨r, rfl⟩; exact hlam_sing r) ?_
    ext r; simp
  let f : TwoParam → Unit → Unit → ↥S → ℝ := fun _ _ _ r ↦ (r : ℝ) ^ 2 / (1 + (r : ℝ))
  have hf_tele (n : ℕ) :
      ((pt n : ℝ) ^ 2 / (1 + (pt n : ℝ))) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
    dsimp only [pt]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hf_hasSum : HasSum (fun n : ℕ ↦ f .paramA () () (pt n)) 1 := by
    simp_rw [show ∀ n : ℕ, f .paramA () () (pt n) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) from hf_tele]
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [← hf_tele n]; positivity)]
    have hpar (N : ℕ) : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      have hsub := Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hsub
    simp_rw [hpar]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  let M : ParametricMDP Unit Unit TwoParam :=
    { Rset := S
      Rset_nonneg := hS_nn
      isCompact_Rset := hS_comp
      lam := lam
      sigmaFinite_lam := hlam_sf
      eta := Measure.dirac ()
      sigmaFinite_eta := inferInstance
      admissible := fun _ ↦ Set.univ
      isCompact_admissible := fun _ ↦ isCompact_univ
      admissible_nonempty := fun _ ↦ ⟨(), trivial⟩
      admissible_iUnion_eq_univ := by ext u; simp
      measurableSet_admissiblePairs := by
        rw [show {p : Unit × Unit | p.2 ∈ (Set.univ : Set Unit)} = Set.univ from by simp]
        exact MeasurableSet.univ
      f := f
      f_measurable := fun _ ↦ by
        have hc : Continuous (fun r : ↥S ↦ (r : ℝ) ^ 2 / (1 + (r : ℝ))) :=
          (continuous_subtype_val.pow 2).div (continuous_const.add continuous_subtype_val)
            fun r ↦ by linarith [hS_nn r.1 r.2]
        exact hc.measurable.comp measurable_snd
      f_continuous := fun _ _ _ ↦ (continuous_subtype_val.pow 2).div
        (continuous_const.add continuous_subtype_val) fun r ↦ by linarith [hS_nn r.1 r.2]
      f_nonneg := fun _ _ _ r ↦ by
        have hr0 : 0 ≤ (r : ℝ) := hS_nn r.1 r.2
        dsimp only [f]; positivity
      f_lintegral_eq_one := fun _ _ _ ↦ by
        change ∫⁻ r : ↥S, ENNReal.ofReal (f .paramA () () r) ∂lam = 1
        rw [lintegral_sum_measure]
        simp_rw [lintegral_dirac]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
          have hr0 : 0 ≤ (pt n : ℝ) := hS_nn _ (pt n).2
          dsimp only [f]; positivity) hf_hasSum.summable, hf_hasSum.tsum_eq, ENNReal.ofReal_one]
      q := fun _ _ _ _ ↦ 1
      q_measurable := fun _ ↦ measurable_const
      q_nonneg := fun _ _ _ _ ↦ zero_le_one
      q_lintegral_eq_one := fun _ _ _ ↦ by
        change ∫⁻ _, ENNReal.ofReal (1 : ℝ) ∂Measure.dirac () = 1; simp }
  refine ⟨M, hS_comp, hlam_sf, ?_⟩
  change lam Set.univ = ⊤
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp

end Papers.arxiv_2405_08253
