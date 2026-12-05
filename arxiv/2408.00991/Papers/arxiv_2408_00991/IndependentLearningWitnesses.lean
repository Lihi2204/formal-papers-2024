module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.IndependentLearningInf

import PaperLib.Probability.StochasticApproximation.StepSize
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Vacuity Witness and Singular-Gram Counterexample for Section 2.2

Concrete infinite-population coupled-exploration witness and singular-Gram counterexample for
Section 2.2 (`\label{ind_learn_inf}`) of Erhan Bayraktar and Ali D. Kara, *Learning with Linear
Function Approximations in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- `witness_corollary_sgd_inf_fin_two`: Joint non-vacuity witness on `W = Fin 2`, `X = Fin 2`,
  `U = Fin 2`, `d = 2` calling `corollary_sgd_inf_posDef_of_bottleneck` directly on the canonical
  coupled exploration Markov chain `infExploreCoupledKernel` with invariant law
  `infCoupledStationaryMeasure`, exhibiting a non-trivial 2-point common-noise stationary measure
  `P = (1 / 2) δ_{μ₀} + (1 / 2) δ_{μ₁}`, `trainedMeasureInf P 0 = (5 / 8) δ_{μ₀} + (3 / 8) δ_{μ₁}`,
  and strictly positive `minGramEigenvalue`.
- `counterexample_sgd_singular_gram`: Concrete counterexample on the same ergodic 2-point coupled
  system (`0 < ε₀`, bottleneck `(μStar, 0)` satisfied) with `c ≡ 0` and
  `Φ _ _ μ = ![1, if (μ 0).toReal ∈ {5/8, 3/8} then 0 else 1]` proving essentiality of
  `0 < minGramEigenvalue`: in-sample `sgdPopLoss` converges to `0` by
  `corollary_sgd_inf_of_bottleneck`, yet `minGramEigenvalue = 0`, `L^2(P_0)` minimizers are
  non-unique, and starting from `θ₀ _ _ = ![0, |M| + 1]` keeps `indLearnThetaIter` identically
  equal to `![0, |M| + 1]` a.s., incurring out-of-sample error `|M| + 1 > M` at `PMF.pure 0`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section LocalPMFFin2InfWitnesses

@[instance_reducible]
private def pmfFin2MeasurableSpace : MeasurableSpace (PMF (Fin 2)) :=
  MeasurableSpace.comap (fun μ : PMF (Fin 2) ↦ fun j : Fin 2 ↦ (μ j).toReal) inferInstance

attribute [local instance] pmfFin2MeasurableSpace

private lemma measurable_pmfFin2_coord (j : Fin 2) :
    Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
  @Measurable.comp (PMF (Fin 2)) (Fin 2 → ℝ) ℝ pmfFin2MeasurableSpace MeasurableSpace.pi
    Real.measurableSpace (fun f ↦ f j) (fun μ j ↦ (μ j).toReal) (measurable_pi_apply j)
    (@measurable_iff_comap_le _ _ pmfFin2MeasurableSpace _ _ |>.mpr le_rfl)

private lemma pmfFin2_eq_of_zero_eq {μ ν : PMF (Fin 2)} (h : (μ 0).toReal = (ν 0).toReal) :
    μ = ν := by
  have hsum1 := μ.sum_toReal_eq_one
  have hsum2 := ν.sum_toReal_eq_one
  rw [Fin.sum_univ_two] at hsum1 hsum2
  ext j
  refine (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top j) (ν.apply_ne_top j)).mp ?_
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact h
  · linarith

private lemma measurableSet_pmfFin2_singleton (μ : PMF (Fin 2)) :
    MeasurableSet ({μ} : Set (PMF (Fin 2))) := by
  have heq : ({μ} : Set (PMF (Fin 2))) =
      (fun ν : PMF (Fin 2) ↦ (ν 0).toReal) ⁻¹' {(μ 0).toReal} := by
    ext ν
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ pmfFin2_eq_of_zero_eq h⟩
  rw [heq]
  exact (measurableSet_singleton _).preimage (measurable_pmfFin2_coord 0)

private lemma measurableSet_of_finite2 {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (B : Set α) : MeasurableSet B := by
  classical
  cases nonempty_fintype α
  have heq : B = ⋃ a ∈ Finset.univ.filter (· ∈ B), ({a} : Set α) := by ext a; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_singleton a

private def witnessInfPw : Measure (Fin 2) := uniformFin2.toMeasure

private lemma isProbabilityMeasure_witnessInfPw : IsProbabilityMeasure witnessInfPw := by
  dsimp only [witnessInfPw]; infer_instance

attribute [local instance] isProbabilityMeasure_witnessInfPw

private def witnessInfT : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2) :=
  fun _ u _ ↦ bernoulliPMF (if u = 0 then 3 / 4 else 1 / 4)

private def witnessInfGamma : Fin 2 → Fin 2 → PMF (Fin 2) :=
  fun w _ ↦ bernoulliPMF (if w = 0 then 3 / 4 else 1 / 4)

private def witnessMu0 : PMF (Fin 2) := bernoulliPMF (5 / 8)

private def witnessMu1 : PMF (Fin 2) := bernoulliPMF (3 / 8)

private lemma witnessMu0_zero : (witnessMu0 0).toReal = 5 / 8 :=
  toReal_bernoulliPMF_zero (by norm_num) (by norm_num)

private lemma witnessMu1_zero : (witnessMu1 0).toReal = 3 / 8 :=
  toReal_bernoulliPMF_zero (by norm_num) (by norm_num)

private lemma witnessMu0_ne_witnessMu1 : witnessMu0 ≠ witnessMu1 := fun h ↦ by
  have hz := congrArg (fun μ : PMF (Fin 2) ↦ (μ 0).toReal) h
  rw [witnessMu0_zero, witnessMu1_zero] at hz
  norm_num at hz

private lemma policyStepKernel_witnessInf (w x : Fin 2) (μ : PMF (Fin 2)) :
    policyStepKernel witnessInfT μ (witnessInfGamma w) x =
      if w = 0 then witnessMu0 else witnessMu1 := by
  have h0 : (policyStepKernel witnessInfT μ (witnessInfGamma w) x 0).toReal =
      ((if w = 0 then witnessMu0 else witnessMu1) 0).toReal := by
    rw [toReal_policyStepKernel_apply, Fin.sum_univ_two]
    dsimp only [witnessInfGamma, witnessInfT]
    rcases Fin.exists_fin_two.mp ⟨w, rfl⟩ with rfl | rfl
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero, witnessMu0_zero]
      rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num),
        toReal_bernoulliPMF_one (by norm_num) (by norm_num),
        toReal_bernoulliPMF_zero (by norm_num) (by norm_num)]
      norm_num
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, witnessMu1_zero]
      rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num),
        toReal_bernoulliPMF_one (by norm_num) (by norm_num),
        toReal_bernoulliPMF_zero (by norm_num) (by norm_num)]
      norm_num
  exact pmfFin2_eq_of_zero_eq h0

private lemma meanFieldStep_witnessInf (w : Fin 2) (μ : PMF (Fin 2)) :
    meanFieldStep witnessInfT μ (witnessInfGamma w) =
      if w = 0 then witnessMu0 else witnessMu1 := by
  rw [meanFieldStep_def, show policyStepKernel witnessInfT μ (witnessInfGamma w) =
      fun _ ↦ if w = 0 then witnessMu0 else witnessMu1 from
    funext fun x ↦ policyStepKernel_witnessInf w x μ, PMF.bind_const]

private lemma measurable_meanFieldStep_witnessInf :
    Measurable (fun p : PMF (Fin 2) × Fin 2 ↦
      meanFieldStep witnessInfT p.1 (witnessInfGamma p.2)) := by
  have heq : (fun p : PMF (Fin 2) × Fin 2 ↦
        meanFieldStep witnessInfT p.1 (witnessInfGamma p.2)) =
      fun p ↦ if p.2 = 0 then witnessMu0 else witnessMu1 := by
    funext p; exact meanFieldStep_witnessInf p.2 p.1
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton (0 : Fin 2)).preimage measurable_snd)
    measurable_const measurable_const

private def witnessInfP : Measure (PMF (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac witnessMu0 + (1 / 2 : ℝ≥0∞) • Measure.dirac witnessMu1

private lemma isProbabilityMeasure_witnessInfP : IsProbabilityMeasure witnessInfP := by
  constructor
  simp only [witnessInfP, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

attribute [local instance] isProbabilityMeasure_witnessInfP

private lemma lintegral_witnessInfP {f : PMF (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, f μ ∂witnessInfP = (1 / 2 : ℝ≥0∞) * f witnessMu0 + (1 / 2 : ℝ≥0∞) * f witnessMu1 := by
  simp only [witnessInfP, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
    smul_eq_mul]

private lemma integrable_dirac_half {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (a : α) (ha : MeasurableSet ({a} : Set α)) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := by
  refine (Integrable.of_bound hf.aestronglyMeasurable |f a| ?_).smul_measure (by norm_num)
  have hzero : Measure.dirac a {x | x ≠ a} = 0 := by
    rw [show ({x | x ≠ a} : Set α) = ({a} : Set α)ᶜ from rfl, Measure.dirac_apply' _ ha.compl]
    simp
  filter_upwards [ae_iff.mpr hzero] with x hx
  have hx' : x = a := by simpa using hx
  rw [hx', Real.norm_eq_abs]

private lemma integral_witnessInfP {f : PMF (Fin 2) → ℝ} (hf : Measurable f) :
    ∫ μ, f μ ∂witnessInfP = (1 / 2 : ℝ) * f witnessMu0 + (1 / 2 : ℝ) * f witnessMu1 := by
  rw [witnessInfP, integral_add_measure
      (integrable_dirac_half hf witnessMu0 (measurableSet_pmfFin2_singleton witnessMu0))
      (integrable_dirac_half hf witnessMu1 (measurableSet_pmfFin2_singleton witnessMu1)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f witnessMu0 hf.stronglyMeasurable,
    integral_dirac' f witnessMu1 hf.stronglyMeasurable]
  simp [smul_eq_mul]

private lemma invariant_witnessInfP :
    (commonNoiseMfKernel pmfFin2MeasurableSpace witnessInfT witnessInfPw witnessInfGamma).Invariant
      witnessInfP := by
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  have hconst : ∀ μ : PMF (Fin 2),
      commonNoiseMfKernel pmfFin2MeasurableSpace witnessInfT witnessInfPw witnessInfGamma μ B =
        witnessInfP B := fun μ ↦ by
    rw [commonNoiseMfKernel_apply' witnessInfT witnessInfPw witnessInfGamma
      measurable_meanFieldStep_witnessInf μ hB]
    have hpre : {w : Fin 2 | meanFieldStep witnessInfT μ (witnessInfGamma w) ∈ B} =
        {w : Fin 2 | (if w = 0 then witnessMu0 else witnessMu1) ∈ B} := by
      ext w; simp [meanFieldStep_witnessInf w μ]
    rw [hpre]
    dsimp only [witnessInfPw]
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_of_finite2 _),
      PMF.toOuterMeasure_apply_fintype, Fin.sum_univ_two]
    simp only [Fin.isValue, witnessInfP, add_apply, smul_apply, Measure.dirac_apply' _ hB,
      smul_eq_mul]
    by_cases h0 : witnessMu0 ∈ B <;> by_cases h1 : witnessMu1 ∈ B <;>
      simp [uniformFin2_apply, h0, h1]
  simp_rw [hconst, lintegral_const, measure_univ, mul_one]

private lemma integral_witnessInfP_zero : ∫ ν, (ν 0).toReal ∂witnessInfP = 1 / 2 := by
  rw [integral_witnessInfP (measurable_pmfFin2_coord 0), witnessMu0_zero, witnessMu1_zero]
  norm_num

private lemma ofReal_div_pos_eq (a b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal (a / b) = ENNReal.ofReal a / ENNReal.ofReal b :=
  ENNReal.ofReal_div_of_pos hb

private lemma trainedMeasureInf_witnessInfP_eq :
    trainedMeasureInf witnessInfP 0 =
      (5 / 8 : ℝ≥0∞) • Measure.dirac witnessMu0 + (3 / 8 : ℝ≥0∞) • Measure.dirac witnessMu1 := by
  ext B hB
  rw [trainedMeasureInf_def, withDensity_apply _ hB, ← lintegral_indicator hB]
  have hf_m : Measurable (B.indicator fun μ : PMF (Fin 2) ↦
      ENNReal.ofReal ((μ 0).toReal / ∫ ν, (ν 0).toReal ∂witnessInfP)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_pmfFin2_coord 0).div_const _)).indicator hB
  rw [lintegral_witnessInfP hf_m, integral_witnessInfP_zero]
  have h58 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((5 / 8 : ℝ) / (1 / 2 : ℝ)) = 5 / 8 := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ofReal_div_pos_eq _ _ zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rw [ofReal_div_pos_eq _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h38 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((3 / 8 : ℝ) / (1 / 2 : ℝ)) = 3 / 8 := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ofReal_div_pos_eq _ _ zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rw [ofReal_div_pos_eq _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
  by_cases h0 : witnessMu0 ∈ B <;> by_cases h1 : witnessMu1 ∈ B
  · simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, witnessMu0_zero, witnessMu1_zero,
      Pi.one_apply, mul_one]
    rw [h58, h38]
  · simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, witnessMu0_zero, Pi.one_apply,
      mul_one, mul_zero, add_zero]
    rw [h58]
  · simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, witnessMu1_zero, Pi.one_apply,
      mul_one, mul_zero, zero_add]
    rw [h38]
  · simp [h0, h1]

private lemma bernoulli_zero_ennreal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    bernoulliPMF p 0 = ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_toReal ((bernoulliPMF p).apply_ne_top 0), toReal_bernoulliPMF_zero h0 h1]

private lemma witnessInf_bottleneck :
    (∀ (μ : PMF (Fin 2)) (x' : Fin 2), ENNReal.ofReal (5 / 16 : ℝ) ≤
      ∫⁻ w in {w | meanFieldStep witnessInfT μ (witnessInfGamma w) = witnessMu0},
        policyStepKernel witnessInfT μ (witnessInfGamma w) x' 0 ∂witnessInfPw) ∧
    (0 < ∫⁻ w in {w | meanFieldStep witnessInfT witnessMu0 (witnessInfGamma w) = witnessMu0},
      witnessInfGamma w 0 0 * witnessInfT 0 0 witnessMu0 0 ∂witnessInfPw) := by
  have hS : ∀ μ : PMF (Fin 2),
      {w : Fin 2 | meanFieldStep witnessInfT μ (witnessInfGamma w) = witnessMu0} = {0} := by
    intro μ
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, meanFieldStep_witnessInf]
    rcases Fin.exists_fin_two.mp ⟨w, rfl⟩ with rfl | rfl
    · simp
    · simp [witnessMu0_ne_witnessMu1.symm]
  have hpw0 : witnessInfPw {0} = 1 / 2 := by
    dsimp only [witnessInfPw]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), uniformFin2_apply]
    simp
  refine ⟨fun μ x' ↦ ?_, ?_⟩
  · rw [hS μ, lintegral_singleton]
    have hpol : policyStepKernel witnessInfT μ (witnessInfGamma 0) x' 0 = 5 / 8 := by
      rw [policyStepKernel_witnessInf]
      simp only [Fin.isValue, ↓reduceIte, witnessMu0]
      rw [bernoulli_zero_ennreal (5 / 8) (by norm_num) (by norm_num),
        ofReal_div_pos_eq _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [hpol, hpw0, show (5 : ℝ≥0∞) / 8 = ENNReal.ofReal (5 / 8) by
        rw [ofReal_div_pos_eq _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
      show (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2) by
        rw [ofReal_div_pos_eq _ _ zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [hS witnessMu0, lintegral_singleton, hpw0]
    have hg0 : witnessInfGamma 0 0 0 = 3 / 4 := by
      dsimp only [witnessInfGamma]
      simp only [Fin.isValue, ↓reduceIte]
      rw [bernoulli_zero_ennreal (3 / 4) (by norm_num) (by norm_num),
        ofReal_div_pos_eq _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have ht0 : witnessInfT 0 0 witnessMu0 0 = 3 / 4 := by
      dsimp only [witnessInfT]
      simp only [Fin.isValue, ↓reduceIte]
      rw [bernoulli_zero_ennreal (3 / 4) (by norm_num) (by norm_num),
        ofReal_div_pos_eq _ _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [hg0, ht0]
    exact ENNReal.mul_pos (ENNReal.mul_pos (by norm_num) (by norm_num)).ne' (by norm_num)

private lemma isMarkovKernel_witnessInfCoupled :
    IsMarkovKernel (infExploreCoupledKernel pmfFin2MeasurableSpace witnessInfPw witnessInfT
      witnessInfGamma) :=
  isMarkovKernel_infExploreCoupledKernel witnessInfPw witnessInfT witnessInfGamma
    measurable_meanFieldStep_witnessInf (fun _ _ ↦ measurable_of_countable _)
    (fun _ _ _ ↦ by dsimp only [witnessInfT]; exact measurable_const)

attribute [local instance] isMarkovKernel_witnessInfCoupled

private lemma isProb_witnessInfStat :
    IsProbabilityMeasure (infCoupledStationaryMeasure pmfFin2MeasurableSpace witnessInfPw
      witnessInfT witnessInfGamma witnessInfP) :=
  isProbabilityMeasure_infCoupledStationaryMeasure witnessInfPw witnessInfT witnessInfGamma
    measurable_pmfFin2_coord measurable_meanFieldStep_witnessInf
    (fun _ _ ↦ measurable_of_countable _)
    (fun _ _ _ ↦ by dsimp only [witnessInfT]; exact measurable_const)

private lemma witness_corollary_sgd_inf_aux :
    let P_w := witnessInfPw
    let T := witnessInfT
    let γ := witnessInfGamma
    let P := witnessInfP
    let P_0 := trainedMeasureInf P 0
    let Z_proc : ℕ → (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) →
        PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2) := fun t ω ↦ ω t
    let κ := infExploreCoupledKernel pmfFin2MeasurableSpace P_w T γ
    let πStat := infCoupledStationaryMeasure pmfFin2MeasurableSpace P_w T γ P
    let P_prob := markovChainLaw πStat κ
    let Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ :=
      fun _ _ μ k ↦ if k = 0 then 1 else (μ 0).toReal
    let c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ := fun _ _ μ ↦ (1 / 2 : ℝ) * (μ 0).toReal
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let A : Set (PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) :=
      {z | z.2.1 = 0 ∧ z.2.2.1 = 0}
    let α : ℕ → Fin 2 → Fin 2 →
        (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) → ℝ :=
      fun t x' u' ω ↦ visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    IsProbabilityMeasure P_w ∧
      IsProbabilityMeasure P ∧
      IsMarkovKernel κ ∧
      IsProbabilityMeasure πStat ∧
      (commonNoiseMfKernel pmfFin2MeasurableSpace T P_w γ).Invariant P ∧
      P_0 = (5 / 8 : ℝ≥0∞) • Measure.dirac (bernoulliPMF (5 / 8)) +
        (3 / 8 : ℝ≥0∞) • Measure.dirac (bernoulliPMF (3 / 8)) ∧
      0 < ∫ ν, (ν 0).toReal ∂P ∧
      0 < minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) ∧
      (∃! θStar : EuclideanSpace ℝ (Fin 2),
        IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
          ∀ᵐ ω ∂P_prob,
            (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
            ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2) ∧
            Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
              (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
              (fun _ _ ↦ 0) 0 0 t ω) atTop (𝓝 θStar)) ∧
      (∀ j : Fin 2, ∃! qStar : EuclideanSpace ℝ (Fin 2),
        IsL2Minimizer P_0 (Φ 0 0) (fun μ ↦ (T 0 0 μ j).toReal) qStar.ofLp ∧
          ∀ᵐ ω ∂P_prob,
            Tendsto (fun t ↦ indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
              (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ _ ↦ 0) 0 0 j t ω)
              atTop (𝓝 qStar)) := by
  intro P_w T γ P P_0 Z_proc κ πStat P_prob Φ c β A α
  have hinv := invariant_witnessInfP
  have hm_eval : ∀ j : Fin 2, Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
    measurable_pmfFin2_coord
  have hγ_meas : ∀ x' u', Measurable (fun w : Fin 2 ↦ (γ w x' u').toReal) :=
    fun _ _ ↦ measurable_of_countable _
  have hT_meas : ∀ x' u' j, Measurable (fun μ : PMF (Fin 2) ↦ (T x' u' μ j).toReal) :=
    fun _ _ _ ↦ by dsimp only [T, witnessInfT]; exact measurable_const
  have : IsProbabilityMeasure πStat := isProb_witnessInfStat
  have hx_pos : 0 < ∫ ν, (ν 0).toReal ∂P := by rw [integral_witnessInfP_zero]; norm_num
  have hΦ_meas : Measurable (Φ 0 0) :=
    measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> simp [Φ, measurable_const, measurable_pmfFin2_coord 0]
  have hΦ_bdd : ∀ μ k, |Φ 0 0 μ k| ≤ 1 := fun μ k ↦ by
    fin_cases k
    · simp [Φ]
    · change |(μ 0).toReal| ≤ 1
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
  have hc_meas : Measurable (c 0 0) := measurable_const.mul (measurable_pmfFin2_coord 0)
  have hc_bdd : ∀ μ, |c 0 0 μ| ≤ 1 := fun μ ↦ by
    dsimp only [c]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
    have h1 : (μ 0).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
    linarith
  have : IsProbabilityMeasure P_0 := isProbabilityMeasure_trainedMeasureInf (hm_eval 0) hx_pos
  have hlam : 0 < minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 128) ?_
    refine le_minGramEigenvalue_of_forall (by decide : 0 < 2) fun v ↦ ?_
    rw [dotProduct_mulVec_gramMatrix (integrable_feature_mul hΦ_meas hΦ_bdd) v]
    have hm_sq : Measurable (fun μ : PMF (Fin 2) ↦ (∑ k : Fin 2, Φ 0 0 μ k * v k) ^ 2) :=
      (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp hΦ_meas).mul measurable_const).pow_const 2
    have hm_mul : Measurable (fun μ : PMF (Fin 2) ↦
        (μ 0).toReal * (∑ k : Fin 2, Φ 0 0 μ k * v k) ^ 2) :=
      (hm_eval 0).mul hm_sq
    dsimp only [P_0, P]
    rw [integral_trainedMeasureInf (hm_eval 0) hx_pos, integral_witnessInfP hm_mul,
      integral_witnessInfP_zero]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Φ, one_ne_zero, one_mul,
      witnessMu0_zero, witnessMu1_zero]
    nlinarith [sq_nonneg ((v 0 + (5 / 8 : ℝ) * v 1) + (v 0 + (3 / 8 : ℝ) * v 1)),
      sq_nonneg ((5 / 2 : ℝ) * (v 0 + (5 / 8 : ℝ) * v 1) +
        (3 / 2 : ℝ) * (v 0 + (3 / 8 : ℝ) * v 1)),
      sq_nonneg (v 0 + (5 / 8 : ℝ) * v 1), sq_nonneg (v 0 + (3 / 8 : ℝ) * v 1)]
  obtain ⟨hhit, hfrom⟩ := witnessInf_bottleneck
  have hRM := isRobbinsMonroStepSize_one_div_succ
  have hβ_anti : Antitone β := by
    have heq : β = polyStepSize 1 1 1 := by ext k; simp [β, polyStepSize_apply]
    rw [heq]; exact polyStepSize_antitone zero_le_one zero_lt_one zero_le_one
  have hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|) :=
    summable_abs_sub_succ_of_antitone hRM.nonneg hβ_anti
  obtain ⟨hθ_res, hQ_res⟩ :=
    corollary_sgd_inf_posDef_of_bottleneck P_w T γ hinv hm_eval measurable_meanFieldStep_witnessInf
      hγ_meas hT_meas (by decide : 0 < 2) hx_pos hΦ_meas hΦ_bdd hlam hc_meas hc_bdd
      (μ₀ := πStat) (P_prob := P_prob) (fun t ↦ measurable_pi_apply t) HasLaw.id
      witnessMu0 0 (by norm_num) hhit (fun h ↦ (h rfl).elim) hfrom hRM.nonneg hRM.not_summable
      hRM.summable_sq hβ_bv (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
  exact ⟨isProbabilityMeasure_witnessInfPw, isProbabilityMeasure_witnessInfP,
    isMarkovKernel_witnessInfCoupled, isProb_witnessInfStat, hinv,
    trainedMeasureInf_witnessInfP_eq, hx_pos, hlam, hθ_res, hQ_res⟩

private lemma witnessInf_stationary_mu_ae :
    let κ := infExploreCoupledKernel pmfFin2MeasurableSpace witnessInfPw witnessInfT
      witnessInfGamma
    let πStat := infCoupledStationaryMeasure pmfFin2MeasurableSpace witnessInfPw witnessInfT
      witnessInfGamma witnessInfP
    ∀ᵐ ω ∂(markovChainLaw πStat κ),
      ∀ t : ℕ, (ω t).1 = witnessMu0 ∨ (ω t).1 = witnessMu1 := by
  intro κ πStat
  have hm_eval : ∀ j : Fin 2, Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
    measurable_pmfFin2_coord
  have hγ_meas : ∀ x' u', Measurable (fun w : Fin 2 ↦ (witnessInfGamma w x' u').toReal) :=
    fun _ _ ↦ measurable_of_countable _
  have hT_meas : ∀ x' u' j, Measurable (fun μ : PMF (Fin 2) ↦ (witnessInfT x' u' μ j).toReal) :=
    fun _ _ _ ↦ by dsimp only [witnessInfT]; exact measurable_const
  have : IsProbabilityMeasure πStat := isProb_witnessInfStat
  have hπ_inv : κ.Invariant πStat := invariant_infExploreCoupledKernel witnessInfPw witnessInfT
    witnessInfGamma invariant_witnessInfP hm_eval measurable_meanFieldStep_witnessInf hγ_meas
    hT_meas
  let S : Set (PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) :=
    {z | z.1 = witnessMu0 ∨ z.1 = witnessMu1}
  have hS : MeasurableSet S :=
    ((measurableSet_pmfFin2_singleton witnessMu0).union
      (measurableSet_pmfFin2_singleton witnessMu1)).preimage measurable_fst
  have hπ_S : πStat Sᶜ = 0 := by
    rw [show πStat = infCoupledStationaryMeasure pmfFin2MeasurableSpace witnessInfPw witnessInfT
        witnessInfGamma witnessInfP from rfl,
      infCoupledStationaryMeasure_apply witnessInfPw witnessInfT witnessInfGamma hm_eval
        measurable_meanFieldStep_witnessInf hγ_meas hT_meas hS.compl]
    have hzero : ∀ᵐ μ ∂witnessInfP, (∑ x' : Fin 2, μ x' *
        ∫⁻ w : Fin 2, ∑ u : Fin 2, ∑ xNext : Fin 2,
          Sᶜ.indicator (fun _ ↦ witnessInfGamma w x' u * witnessInfT x' u μ xNext)
            (μ, x', u, xNext, meanFieldStep witnessInfT μ (witnessInfGamma w)) ∂witnessInfPw) =
        0 := by
      have hm : MeasurableSet ({witnessMu0, witnessMu1}ᶜ : Set (PMF (Fin 2))) :=
        ((measurableSet_pmfFin2_singleton witnessMu0).union
          (measurableSet_pmfFin2_singleton witnessMu1)).compl
      have hs0 : witnessInfP {μ : PMF (Fin 2) | ¬ (μ = witnessMu0 ∨ μ = witnessMu1)} = 0 := by
        rw [show {μ : PMF (Fin 2) | ¬ (μ = witnessMu0 ∨ μ = witnessMu1)} =
            ({witnessMu0, witnessMu1} : Set (PMF (Fin 2)))ᶜ by
          ext μ; simp [Set.mem_insert_iff, Set.mem_singleton_iff]]
        simp only [witnessInfP, add_apply, smul_apply, Measure.dirac_apply' _ hm]
        simp
      filter_upwards [ae_iff.mpr hs0] with μ hμ
      have hμ' : μ = witnessMu0 ∨ μ = witnessMu1 := by simpa using hμ
      have hnot : ∀ x' u xNext w,
          (μ, x', u, xNext, meanFieldStep witnessInfT μ (witnessInfGamma w)) ∉ Sᶜ :=
        fun _ _ _ _ hc ↦ hc hμ'
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      have hi : (fun w : Fin 2 ↦ ∑ u : Fin 2, ∑ xNext : Fin 2,
          Sᶜ.indicator (fun _ ↦ witnessInfGamma w x' u * witnessInfT x' u μ xNext)
            (μ, x', u, xNext, meanFieldStep witnessInfT μ (witnessInfGamma w))) = fun _ ↦ 0 := by
        funext w; refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun xNext _ ↦ ?_
        exact Set.indicator_of_notMem (hnot x' u xNext w) _
      rw [hi, lintegral_zero, mul_zero]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  rw [ae_all_iff]
  intro t
  have hmap : (markovChainLaw πStat κ).map (fun ω ↦ ω t) = πStat := by
    rw [Measure.markovChainLaw_map_eval, hπ_inv.pow_comp t]
  have hpi : (markovChainLaw πStat κ) {ω | ω t ∉ S} = 0 := by
    change (markovChainLaw πStat κ) {ω | ω t ∈ Sᶜ} = 0
    rw [show {ω : ℕ → _ | ω t ∈ Sᶜ} = (fun ω ↦ ω t) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply t) hS.compl, hmap, hπ_S]
  exact ae_iff.mpr hpi

private lemma counterexample_sgd_singular_gram_aux (M : ℝ) :
    let P_w := witnessInfPw
    let T := witnessInfT
    let γ := witnessInfGamma
    let P := witnessInfP
    let P_0 := trainedMeasureInf P 0
    let Z_proc : ℕ → (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) →
        PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2) := fun t ω ↦ ω t
    let κ := infExploreCoupledKernel pmfFin2MeasurableSpace P_w T γ
    let πStat := infCoupledStationaryMeasure pmfFin2MeasurableSpace P_w T γ P
    let P_prob := markovChainLaw πStat κ
    let Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ :=
      fun _ _ μ k ↦ if k = 0 then 1 else if (μ 0).toReal = 5 / 8 ∨ (μ 0).toReal = 3 / 8
        then 0 else 1
    let c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ := fun _ _ _ ↦ 0
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let α : ℕ → Fin 2 → Fin 2 →
        (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) → ℝ :=
      fun t x' u' ω ↦ visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    let θ₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![0, |M| + 1]
    IsProbabilityMeasure P_w ∧ IsProbabilityMeasure P ∧ IsMarkovKernel κ ∧
      IsProbabilityMeasure πStat ∧
      (commonNoiseMfKernel pmfFin2MeasurableSpace T P_w γ).Invariant P ∧
      0 < ∫ ν, (ν 0).toReal ∂P ∧ 0 < ∫ w, (γ w 0 0).toReal ∂P_w ∧
      (∃ (θStar : Fin 2 → ℝ) (QStar : Fin 2 → Fin 2 → ℝ),
        IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar ∧
        (∀ j : Fin 2,
          IsL2Minimizer P_0 (Φ 0 0) (fun μ ↦ (T 0 0 μ j).toReal) (fun r ↦ QStar r j)) ∧
        (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0) P_0
          (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω))
          atTop (𝓝 (sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0) P_0
            (WithLp.toLp 2 θStar))))) ∧
      minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) = 0 ∧
      (∀ a : ℝ, IsL2Minimizer P_0 (Φ 0 0) (c 0 0) (fun k : Fin 2 ↦ if k = 0 then 0 else a)) ∧
      IsL2Minimizer P_0 (Φ 0 0) (c 0 0) (θ₀ 0 0).ofLp ∧
      (∀ᵐ ω ∂P_prob, ∀ t, indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω = θ₀ 0 0) ∧
      (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ |c 0 0 (PMF.pure 0) -
        ∑ k, Φ 0 0 (PMF.pure 0) k * (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω).ofLp k|)
        atTop (𝓝 (|M| + 1))) ∧
      M < |M| + 1 := by
  intro P_w T γ P P_0 Z_proc κ πStat P_prob Φ c β α θ₀
  have hinv := invariant_witnessInfP
  have hm_eval : ∀ j : Fin 2, Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
    measurable_pmfFin2_coord
  have hγ_meas : ∀ x' u', Measurable (fun w : Fin 2 ↦ (γ w x' u').toReal) :=
    fun _ _ ↦ measurable_of_countable _
  have hT_meas : ∀ x' u' j, Measurable (fun μ : PMF (Fin 2) ↦ (T x' u' μ j).toReal) :=
    fun _ _ _ ↦ by dsimp only [T, witnessInfT]; exact measurable_const
  have : IsProbabilityMeasure πStat := isProb_witnessInfStat
  have hx_pos : 0 < ∫ ν, (ν 0).toReal ∂P := by rw [integral_witnessInfP_zero]; norm_num
  have hexp : 0 < ∫ w, (γ w 0 0).toReal ∂P_w := by
    dsimp only [P_w, witnessInfPw]
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      uniformFin2_apply, Fin.isValue, ↓reduceIte, one_ne_zero, γ, witnessInfGamma]
    rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num),
      toReal_bernoulliPMF_zero (by norm_num) (by norm_num)]
    norm_num
  have hS58 : MeasurableSet {μ : PMF (Fin 2) | (μ 0).toReal = 5 / 8 ∨ (μ 0).toReal = 3 / 8} :=
    ((measurableSet_singleton (5 / 8 : ℝ)).preimage (hm_eval 0)).union
      ((measurableSet_singleton (3 / 8 : ℝ)).preimage (hm_eval 0))
  have hΦ_meas : Measurable (Φ 0 0) :=
    measurable_pi_iff.mpr fun k ↦ by
      fin_cases k
      · simp [Φ, measurable_const]
      · simpa [Φ] using Measurable.ite hS58 measurable_const measurable_const
  have hΦ_bdd : ∀ μ k, |Φ 0 0 μ k| ≤ 1 := fun μ k ↦ by
    fin_cases k
    · simp [Φ]
    · dsimp only [Φ]; split_ifs <;> norm_num
  have hc_meas : Measurable (c 0 0) := measurable_const
  have hc_bdd : ∀ μ, |c 0 0 μ| ≤ (0 : ℝ) := fun μ ↦ by simp [c]
  obtain ⟨hhit, hfrom⟩ := witnessInf_bottleneck
  have hRM := isRobbinsMonroStepSize_one_div_succ
  have hβ_anti : Antitone β := by
    have heq : β = polyStepSize 1 1 1 := by ext k; simp [β, polyStepSize_apply]
    rw [heq]; exact polyStepSize_antitone zero_le_one zero_lt_one zero_le_one
  have hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|) :=
    summable_abs_sub_succ_of_antitone hRM.nonneg hβ_anti
  obtain ⟨θStar, QStar, hθ_min, hQ_min, hθ_ae, _⟩ :=
    corollary_sgd_inf_of_bottleneck P_w T γ hinv hm_eval measurable_meanFieldStep_witnessInf
      hγ_meas hT_meas hx_pos hΦ_meas hΦ_bdd hc_meas hc_bdd
      (μ₀ := πStat) (P_prob := P_prob) (fun t ↦ measurable_pi_apply t) HasLaw.id
      witnessMu0 0 (by norm_num) hhit (fun h ↦ (h rfl).elim) hfrom hRM.nonneg hRM.not_summable
      hRM.summable_sq hβ_bv θ₀ (fun _ _ _ ↦ 0)
  have hθ_conv := hθ_ae.mono fun ω ⟨_, _, _, _, h⟩ ↦ h
  have hΦ1_eq : Φ 0 0 witnessMu0 1 = 0 ∧ Φ 0 0 witnessMu1 1 = 0 := by
    simp [Φ, witnessMu0_zero, witnessMu1_zero]
  have : IsProbabilityMeasure P_0 := isProbabilityMeasure_trainedMeasureInf (hm_eval 0) hx_pos
  have hlam0 : minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) = 0 := by
    refine le_antisymm ?_
      (minGramEigenvalue_nonneg (by decide) (integrable_feature_mul hΦ_meas hΦ_bdd))
    let v : Fin 2 → ℝ := ![0, 1]
    have hmul := minGramEigenvalue_mul_sum_sq_le P_0 (by decide : 0 < 2) (Φ 0 0) v
    rw [dotProduct_mulVec_gramMatrix (integrable_feature_mul hΦ_meas hΦ_bdd) v] at hmul
    have hsq_m : Measurable (fun μ : PMF (Fin 2) ↦ (∑ k : Fin 2, Φ 0 0 μ k * v k) ^ 2) :=
      (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp hΦ_meas).mul measurable_const).pow_const 2
    have hprod_m : Measurable (fun μ : PMF (Fin 2) ↦
        (μ 0).toReal * (∑ k : Fin 2, Φ 0 0 μ k * v k) ^ 2) := (hm_eval 0).mul hsq_m
    have hint0 : ∫ μ, (∑ k : Fin 2, Φ 0 0 μ k * v k) ^ 2 ∂P_0 = 0 := by
      dsimp only [P_0, P]
      rw [integral_trainedMeasureInf (hm_eval 0) hx_pos, integral_witnessInfP hprod_m]
      simp [Fin.sum_univ_two, v, hΦ1_eq.1, hΦ1_eq.2]
    rw [hint0, Fin.sum_univ_two] at hmul
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, one_pow, mul_one] at hmul
    exact hmul
  have hl2 : ∀ a : ℝ,
      IsL2Minimizer P_0 (Φ 0 0) (c 0 0) (fun k : Fin 2 ↦ if k = 0 then 0 else a) := by
    intro a
    rw [isL2Minimizer_def]
    intro θ'
    have hloss0 : ∫ μ, (c 0 0 μ - ∑ k : Fin 2, Φ 0 0 μ k * (if k = 0 then 0 else a)) ^ 2 ∂P_0 =
        0 := by
      have hm_l2 : Measurable (fun μ : PMF (Fin 2) ↦ (μ 0).toReal *
          (c 0 0 μ - ∑ k : Fin 2, Φ 0 0 μ k * (if k = 0 then 0 else a)) ^ 2) :=
        (hm_eval 0).mul ((hc_meas.sub (Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp hΦ_meas).mul measurable_const)).pow_const 2)
      dsimp only [P_0, P]
      rw [integral_trainedMeasureInf (hm_eval 0) hx_pos, integral_witnessInfP hm_l2]
      simp [c, Fin.sum_univ_two, hΦ1_eq.1, hΦ1_eq.2]
    rw [hloss0]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hθ0_min : IsL2Minimizer P_0 (Φ 0 0) (c 0 0) (θ₀ 0 0).ofLp := by
    have heq : (θ₀ 0 0).ofLp = fun k : Fin 2 ↦ if k = 0 then 0 else |M| + 1 := by
      funext k; fin_cases k <;> simp [θ₀]
    rw [heq]; exact hl2 (|M| + 1)
  have hconst_ae : ∀ᵐ ω ∂P_prob, ∀ t,
      indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω = θ₀ 0 0 := by
    filter_upwards [witnessInf_stationary_mu_ae] with ω hω t
    induction t with
    | zero => exact indLearnThetaIter_zero _ _ _ _ _ _ _ _ _ _
    | succ t ih =>
      rw [indLearnThetaIter_succ, ih]
      have hip : ⟪WithLp.toLp 2 (Φ 0 0 (Z_proc t ω).1), θ₀ 0 0⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Fin.isValue, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Z_proc]
        rcases hω t with h0 | h1
        · simp [h0, hΦ1_eq.1]
        · simp [h1, hΦ1_eq.2]
      simp [c, hip]
  have hout_const : ∀ᵐ ω ∂P_prob, ∀ t,
      |c 0 0 (PMF.pure 0) - ∑ k : Fin 2, Φ 0 0 (PMF.pure 0) k *
        (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω).ofLp k| =
        |M| + 1 := by
    filter_upwards [hconst_ae] with ω hω t
    rw [hω t]
    have hpure0 : ((PMF.pure (0 : Fin 2)) 0).toReal = 1 := by simp
    simp only [c, Fin.sum_univ_two, Φ, hpure0, θ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    rw [abs_of_neg (by linarith [abs_nonneg M])]
    ring
  have hM_lt : M < |M| + 1 := lt_of_le_of_lt (le_abs_self M) (lt_add_one |M|)
  refine ⟨isProbabilityMeasure_witnessInfPw, isProbabilityMeasure_witnessInfP,
    isMarkovKernel_witnessInfCoupled, isProb_witnessInfStat, hinv, hx_pos, hexp,
    ⟨θStar, QStar, hθ_min, hQ_min, hθ_conv⟩, hlam0, hl2, hθ0_min, hconst_ae,
    hout_const.mono fun ω h ↦ by simp_rw [h]; exact tendsto_const_nhds, hM_lt⟩

end LocalPMFFin2InfWitnesses

/-- **Concrete `W = Fin 2, X = Fin 2, U = Fin 2, d = 2` joint non-vacuity witness for
Corollary 2.1**: on the canonical path law of `infExploreCoupledKernel` started from
`infCoupledStationaryMeasure`, exhibits a non-trivial 2-point stationary distribution
`P = (1 / 2) δ_{μ₀} + (1 / 2) δ_{μ₁}` (`μ₀ = bernoulliPMF (5 / 8)`, `μ₁ = bernoulliPMF (3 / 8)`),
`trainedMeasureInf P 0 = (5 / 8) δ_{μ₀} + (3 / 8) δ_{μ₁}`, strictly positive
`minGramEigenvalue`, and unique global `L^2(P_0)` minimizers to which `indLearnThetaIter` and
`indLearnQIter` converge almost surely. -/
theorem witness_corollary_sgd_inf_fin_two :
    ∃ (mPMF : MeasurableSpace (PMF (Fin 2))),
      let _ := mPMF
      ∃ (P_w : Measure (Fin 2)) (_ : IsProbabilityMeasure P_w)
        (T : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2))
        (γ : Fin 2 → Fin 2 → PMF (Fin 2))
        (P : Measure (PMF (Fin 2))) (_ : IsProbabilityMeasure P)
        (_ : IsMarkovKernel (infExploreCoupledKernel mPMF P_w T γ))
        (Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ)
        (c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ)
        (β : ℕ → ℝ),
        let P_0 := trainedMeasureInf P 0
        let Z_proc : ℕ → (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) →
            PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2) := fun t ω ↦ ω t
        let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
        let P_prob := markovChainLaw πStat (infExploreCoupledKernel mPMF P_w T γ)
        let A : Set (PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) :=
          {z | z.2.1 = 0 ∧ z.2.2.1 = 0}
        let α : ℕ → Fin 2 → Fin 2 →
            (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) → ℝ :=
          fun t x' u' ω ↦ visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
        IsProbabilityMeasure πStat ∧
        (commonNoiseMfKernel mPMF T P_w γ).Invariant P ∧
        P_0 = (5 / 8 : ℝ≥0∞) • Measure.dirac (bernoulliPMF (5 / 8)) +
          (3 / 8 : ℝ≥0∞) • Measure.dirac (bernoulliPMF (3 / 8)) ∧
        0 < ∫ ν, (ν 0).toReal ∂P ∧
        0 < minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) ∧
        (∃! θStar : EuclideanSpace ℝ (Fin 2),
          IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
            ∀ᵐ ω ∂P_prob,
              (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
              ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2) ∧
              Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
                (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
                (fun _ _ ↦ 0) 0 0 t ω) atTop (𝓝 θStar)) ∧
        (∀ j : Fin 2, ∃! qStar : EuclideanSpace ℝ (Fin 2),
          IsL2Minimizer P_0 (Φ 0 0) (fun μ ↦ (T 0 0 μ j).toReal) qStar.ofLp ∧
            ∀ᵐ ω ∂P_prob,
              Tendsto (fun t ↦ indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
                (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ _ ↦ 0) 0 0 j t ω)
                atTop (𝓝 qStar)) := by
  let _ : MeasurableSpace (PMF (Fin 2)) := pmfFin2MeasurableSpace
  obtain ⟨hPw, hP, hκ, hπ, hinv, hP0, hx, hlam, hθ, hQ⟩ := witness_corollary_sgd_inf_aux
  exact ⟨pmfFin2MeasurableSpace, witnessInfPw, hPw, witnessInfT, witnessInfGamma, witnessInfP, hP,
    hκ, fun _ _ μ k ↦ if k = 0 then 1 else (μ 0).toReal,
    fun _ _ μ ↦ (1 / 2 : ℝ) * (μ 0).toReal, fun k ↦ 1 / ((k : ℝ) + 1),
    hπ, hinv, hP0, hx, hlam, hθ, hQ⟩

/-- **Essentiality of `0 < minGramEigenvalue` for parameter convergence and out-of-sample error**:
on the same ergodic 2-point coupled system (`μ₀ = bernoulliPMF (5 / 8)`, `μ₁ = bernoulliPMF (3 / 8)`
satisfying every hypothesis of `corollary_sgd_inf_of_bottleneck`), `c ≡ 0` and
`Φ _ _ μ = ![1, if (μ 0).toReal ∈ {5 / 8, 3 / 8} then 0 else 1]` yield `minGramEigenvalue = 0`,
non-unique `L^2(P_0)` minimizers, and for every `M : ℝ`, starting from `θ₀ _ _ = ![0, |M| + 1]`
keeps `indLearnThetaIter` identically equal to `θ₀ 0 0` a.s., incurring out-of-sample error
`|M| + 1 > M` at `PMF.pure 0`. -/
theorem counterexample_sgd_singular_gram :
    ∃ (mPMF : MeasurableSpace (PMF (Fin 2))),
      let _ := mPMF
      ∃ (P_w : Measure (Fin 2)) (_ : IsProbabilityMeasure P_w)
        (T : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2))
        (γ : Fin 2 → Fin 2 → PMF (Fin 2))
        (P : Measure (PMF (Fin 2))) (_ : IsProbabilityMeasure P)
        (_ : IsMarkovKernel (infExploreCoupledKernel mPMF P_w T γ))
        (Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ)
        (c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ)
        (β : ℕ → ℝ),
        let P_0 := trainedMeasureInf P 0
        let Z_proc : ℕ → (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) →
            PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2) := fun t ω ↦ ω t
        let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
        let P_prob := markovChainLaw πStat (infExploreCoupledKernel mPMF P_w T γ)
        let α : ℕ → Fin 2 → Fin 2 →
            (ℕ → PMF (Fin 2) × Fin 2 × Fin 2 × Fin 2 × PMF (Fin 2)) → ℝ :=
          fun t x' u' ω ↦ visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
        IsProbabilityMeasure πStat ∧
        (commonNoiseMfKernel mPMF T P_w γ).Invariant P ∧
        0 < ∫ ν, (ν 0).toReal ∂P ∧ 0 < ∫ w, (γ w 0 0).toReal ∂P_w ∧
        minGramEigenvalue P_0 (by decide : 0 < 2) (Φ 0 0) = 0 ∧
        (∀ a : ℝ, IsL2Minimizer P_0 (Φ 0 0) (c 0 0) (fun k : Fin 2 ↦ if k = 0 then 0 else a)) ∧
        ∀ M : ℝ,
          let θ₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
            fun _ _ ↦ WithLp.toLp 2 ![0, |M| + 1]
          IsL2Minimizer P_0 (Φ 0 0) (c 0 0) (θ₀ 0 0).ofLp ∧
          (∀ᵐ ω ∂P_prob, ∀ t, indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω = θ₀ 0 0) ∧
          (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ |c 0 0 (PMF.pure 0) -
            ∑ k, Φ 0 0 (PMF.pure 0) k * (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
              (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ 0 0 t ω).ofLp k|)
            atTop (𝓝 (|M| + 1))) ∧
          M < |M| + 1 := by
  let _ : MeasurableSpace (PMF (Fin 2)) := pmfFin2MeasurableSpace
  obtain ⟨hPw, hP, hκ, hπ, hinv, hx, hexp, _, hlam0, hl2, _, _, _, _⟩ :=
    counterexample_sgd_singular_gram_aux 0
  refine ⟨pmfFin2MeasurableSpace, witnessInfPw, hPw, witnessInfT, witnessInfGamma, witnessInfP, hP,
    hκ, fun _ _ μ k ↦ if k = 0 then 1 else if (μ 0).toReal = 5 / 8 ∨ (μ 0).toReal = 3 / 8
      then 0 else 1,
    fun _ _ _ ↦ 0, fun k ↦ 1 / ((k : ℝ) + 1),
    hπ, hinv, hx, hexp, hlam0, hl2, fun M ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hθ0, hconst, hout, hM⟩ :=
    counterexample_sgd_singular_gram_aux M
  exact ⟨hθ0, hconst, hout, hM⟩

end

end Papers.arxiv_2408_00991

end
