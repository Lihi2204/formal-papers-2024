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
# Literal Corollary 2.1 Counterexample Without Assumption 2.2 (Section 2.2)

Concrete counterexample demonstrating that literal Section 2.2 Corollary 2.1 (`\label{sgd_inf}`) of
Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field
Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38) fails without uniform geometric ergodicity
of the mean-field exploration flow (`\label{exp_assmp}`).

## Main declarations

- `corollary_sgd_inf_literal_counterexample`: Concrete stationary counterexample on `W = Fin 1`,
  `X = Fin 3`, `U = Fin 1`, `d = 1` proving that literal Section 2.2 Corollary 2.1 fails under
  marginal total-variation convergence (of both the full chain and the `(0, 0)`-watched return
  chain) together with Robbins–Monro bounded-variation step sizes when Assumption 2.2
  (`\label{exp_assmp}`) fails: `min sgdPopLoss = 1` at `θStar = 0`, yet `sgdPopLoss` along
  `indLearnThetaIter` converges a.s. to `2 ≠ 1` and iterates split to `±1` across `μ₀` vs `μ₁`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section LocalPMFFin3InfWitnesses

@[instance_reducible]
private def pmfFin3MeasurableSpace : MeasurableSpace (PMF (Fin 3)) :=
  MeasurableSpace.comap (fun μ : PMF (Fin 3) ↦ fun j : Fin 3 ↦ (μ j).toReal) inferInstance

attribute [local instance] pmfFin3MeasurableSpace

private lemma measurable_pmfFin3_coord (j : Fin 3) :
    Measurable (fun μ : PMF (Fin 3) ↦ (μ j).toReal) :=
  @Measurable.comp (PMF (Fin 3)) (Fin 3 → ℝ) ℝ pmfFin3MeasurableSpace MeasurableSpace.pi
    Real.measurableSpace (fun f ↦ f j) (fun μ j ↦ (μ j).toReal) (measurable_pi_apply j)
    (@measurable_iff_comap_le _ _ pmfFin3MeasurableSpace _ _ |>.mpr le_rfl)

private lemma measurableSet_pmfFin3_singleton (μ : PMF (Fin 3)) :
    MeasurableSet ({μ} : Set (PMF (Fin 3))) := by
  have heq : ({μ} : Set (PMF (Fin 3))) =
      ⋂ j : Fin 3, (fun ν : PMF (Fin 3) ↦ (ν j).toReal) ⁻¹' {(μ j).toReal} := by
    ext ν
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h j ↦ h ▸ rfl, fun h ↦ ?_⟩
    ext j
    exact (ENNReal.toReal_eq_toReal_iff' (ν.apply_ne_top j) (μ.apply_ne_top j)).mp (h j)
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton _).preimage (measurable_pmfFin3_coord j)

private lemma measurableSet_pmfFin3_eq {α : Type*} [MeasurableSpace α] {f g : α → PMF (Fin 3)}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | f a = g a} := by
  have heq : {a : α | f a = g a} =
      ⋂ j : Fin 3, (fun a ↦ (f a j).toReal - (g a j).toReal) ⁻¹' {(0 : ℝ)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      sub_eq_zero]
    refine ⟨fun h j ↦ h ▸ rfl, fun h ↦ ?_⟩
    ext j
    exact (ENNReal.toReal_eq_toReal_iff' ((f a).apply_ne_top j) ((g a).apply_ne_top j)).mp (h j)
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurableSet_singleton (0 : ℝ)).preimage
    (((measurable_pmfFin3_coord j).comp hf).sub ((measurable_pmfFin3_coord j).comp hg))

private def pmfFin3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : PMF (Fin 3) :=
  PMF.ofFintype ![ENNReal.ofReal a, ENNReal.ofReal b, ENNReal.ofReal c] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, h,
      ENNReal.ofReal_one])

private def ceInfMu0 : PMF (Fin 3) :=
  pmfFin3 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def ceInfMu1 : PMF (Fin 3) :=
  pmfFin3 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma ceInfMu0_apply (j : Fin 3) :
    ceInfMu0 j = match j with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0 := by
  fin_cases j <;> simp [ceInfMu0, pmfFin3, ENNReal.ofReal_ofNat]

private lemma ceInfMu1_apply (j : Fin 3) :
    ceInfMu1 j = match j with | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 2 := by
  fin_cases j <;> simp [ceInfMu1, pmfFin3, ENNReal.ofReal_ofNat]

private lemma ceInfMu0_toReal (j : Fin 3) :
    (ceInfMu0 j).toReal = match j with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0 := by
  fin_cases j <;> simp [ceInfMu0_apply]

private lemma ceInfMu1_toReal (j : Fin 3) :
    (ceInfMu1 j).toReal = match j with | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 2 := by
  fin_cases j <;> simp [ceInfMu1_apply]

private lemma ceInfMu0_ne_ceInfMu1 : ceInfMu0 ≠ ceInfMu1 := fun h ↦ by
  have hz := congrArg (fun μ : PMF (Fin 3) ↦ (μ 1).toReal) h
  rw [ceInfMu0_toReal 1, ceInfMu1_toReal 1] at hz
  norm_num at hz

private def ceInfPw : Measure (Fin 1) := Measure.dirac 0

private lemma isProbabilityMeasure_ceInfPw : IsProbabilityMeasure ceInfPw := by
  dsimp only [ceInfPw]; infer_instance

attribute [local instance] isProbabilityMeasure_ceInfPw

private def ceInfGamma : Fin 1 → Fin 3 → PMF (Fin 1) := fun _ _ ↦ PMF.pure 0

private def ceInfT : Fin 3 → Fin 1 → PMF (Fin 3) → PMF (Fin 3) :=
  fun _ _ μ ↦ if (μ 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1

private lemma measurable_ceInfGamma :
    ∀ x' u', Measurable (fun w : Fin 1 ↦ (ceInfGamma w x' u').toReal) :=
  fun _ _ ↦ by dsimp only [ceInfGamma]; exact measurable_const

private lemma measurable_ceInfT :
    ∀ x' u' j, Measurable (fun μ : PMF (Fin 3) ↦ (ceInfT x' u' μ j).toReal) := by
  intro x' u' j
  have heq : (fun μ : PMF (Fin 3) ↦ (ceInfT x' u' μ j).toReal) =
      fun μ ↦ if (μ 1).toReal = 1 / 2 then (ceInfMu0 j).toReal else (ceInfMu1 j).toReal := by
    funext μ; dsimp only [ceInfT]; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton (1 / 2 : ℝ)).preimage
    (measurable_pmfFin3_coord 1)) measurable_const measurable_const

private def ceInfP : Measure (PMF (Fin 3)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ceInfMu0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ceInfMu1

private lemma isProbabilityMeasure_ceInfP : IsProbabilityMeasure ceInfP := by
  constructor
  simp only [ceInfP, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

attribute [local instance] isProbabilityMeasure_ceInfP

private lemma meanFieldStep_ceInf (w : Fin 1) (μ : PMF (Fin 3)) :
    meanFieldStep ceInfT μ (ceInfGamma w) =
      if (μ 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1 := by
  have hpol : policyStepKernel ceInfT μ (ceInfGamma w) =
      fun _ ↦ if (μ 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1 := by
    funext x; rw [policyStepKernel_def, ceInfGamma, PMF.pure_bind]; rfl
  rw [meanFieldStep_def, hpol, PMF.bind_const]

private lemma measurable_meanFieldStep_ceInf :
    Measurable (fun p : PMF (Fin 3) × Fin 1 ↦ meanFieldStep ceInfT p.1 (ceInfGamma p.2)) := by
  have heq : (fun p : PMF (Fin 3) × Fin 1 ↦ meanFieldStep ceInfT p.1 (ceInfGamma p.2)) =
      fun p ↦ if (p.1 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1 := by
    funext p; exact meanFieldStep_ceInf p.2 p.1
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton (1 / 2 : ℝ)).preimage
    ((measurable_pmfFin3_coord 1).comp measurable_fst)) measurable_const measurable_const

private lemma isMarkovKernel_ceInfCoupled :
    IsMarkovKernel (infExploreCoupledKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma) :=
  isMarkovKernel_infExploreCoupledKernel ceInfPw ceInfT ceInfGamma
    measurable_meanFieldStep_ceInf measurable_ceInfGamma measurable_ceInfT

attribute [local instance] isMarkovKernel_ceInfCoupled

private lemma lintegral_ceInfP {f : PMF (Fin 3) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, f μ ∂ceInfP = (1 / 2 : ℝ≥0∞) * f ceInfMu0 + (1 / 2 : ℝ≥0∞) * f ceInfMu1 := by
  simp only [ceInfP, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hf,
    smul_eq_mul]

private lemma integrable_ceInf_dirac_half {f : PMF (Fin 3) → ℝ} (hf : Measurable f)
    (μ : PMF (Fin 3)) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac μ) := by
  refine (Integrable.of_bound hf.aestronglyMeasurable |f μ| ?_).smul_measure (by norm_num)
  have hzero : Measure.dirac μ {ν : PMF (Fin 3) | ν ≠ μ} = 0 := by
    rw [show {ν : PMF (Fin 3) | ν ≠ μ} = ({μ} : Set (PMF (Fin 3)))ᶜ from rfl,
      Measure.dirac_apply' _ (measurableSet_pmfFin3_singleton μ).compl]
    simp
  filter_upwards [ae_iff.mpr hzero] with ν hν
  have hν' : ν = μ := by simpa using hν
  rw [hν', Real.norm_eq_abs]

private lemma integral_ceInfP {f : PMF (Fin 3) → ℝ} (hf : Measurable f) :
    ∫ μ, f μ ∂ceInfP = (1 / 2 : ℝ) * f ceInfMu0 + (1 / 2 : ℝ) * f ceInfMu1 := by
  rw [ceInfP, integral_add_measure (integrable_ceInf_dirac_half hf ceInfMu0)
      (integrable_ceInf_dirac_half hf ceInfMu1),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f ceInfMu0 hf.stronglyMeasurable,
    integral_dirac' f ceInfMu1 hf.stronglyMeasurable]
  simp [smul_eq_mul]

private lemma commonNoiseMfKernel_ceInf_mu0 :
    commonNoiseMfKernel pmfFin3MeasurableSpace ceInfT ceInfPw ceInfGamma ceInfMu0 =
      Measure.dirac ceInfMu0 := by
  have hm0 : Measurable (fun w : Fin 1 ↦ meanFieldStep ceInfT ceInfMu0 (ceInfGamma w)) :=
    measurable_meanFieldStep_ceInf.comp (measurable_const.prodMk measurable_id)
  rw [commonNoiseMfKernel_apply ceInfT ceInfPw ceInfGamma measurable_meanFieldStep_ceInf ceInfMu0,
    ceInfPw, Measure.map_dirac' hm0, meanFieldStep_ceInf, ceInfMu0_toReal 1]
  simp

private lemma commonNoiseMfKernel_ceInf_mu1 :
    commonNoiseMfKernel pmfFin3MeasurableSpace ceInfT ceInfPw ceInfGamma ceInfMu1 =
      Measure.dirac ceInfMu1 := by
  have hm1 : Measurable (fun w : Fin 1 ↦ meanFieldStep ceInfT ceInfMu1 (ceInfGamma w)) :=
    measurable_meanFieldStep_ceInf.comp (measurable_const.prodMk measurable_id)
  rw [commonNoiseMfKernel_apply ceInfT ceInfPw ceInfGamma measurable_meanFieldStep_ceInf ceInfMu1,
    ceInfPw, Measure.map_dirac' hm1, meanFieldStep_ceInf, ceInfMu1_toReal 1]
  norm_num

private lemma invariant_ceInfP :
    (commonNoiseMfKernel pmfFin3MeasurableSpace ceInfT ceInfPw ceInfGamma).Invariant ceInfP := by
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_ceInfP (Kernel.measurable_coe _ hB),
    commonNoiseMfKernel_ceInf_mu0, commonNoiseMfKernel_ceInf_mu1]
  simp [ceInfP, Measure.dirac_apply' _ hB]

private lemma trainedMeasureInf_ceInfP_eq : trainedMeasureInf ceInfP 0 = ceInfP := by
  have hint0 : ∫ ν, (ν 0).toReal ∂ceInfP = 1 / 2 := by
    rw [integral_ceInfP (measurable_pmfFin3_coord 0), ceInfMu0_toReal 0, ceInfMu1_toReal 0]
    norm_num
  ext B hB
  rw [trainedMeasureInf_def, withDensity_apply _ hB, ← lintegral_indicator hB]
  have hf_m : Measurable (B.indicator fun μ : PMF (Fin 3) ↦
      ENNReal.ofReal ((μ 0).toReal / ∫ ν, (ν 0).toReal ∂ceInfP)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_pmfFin3_coord 0).div_const _)).indicator hB
  rw [lintegral_ceInfP hf_m, hint0]
  simp only [ceInfP, add_apply, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
  have h2inv : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  by_cases h0 : ceInfMu0 ∈ B <;> by_cases h1 : ceInfMu1 ∈ B <;>
    simp [h0, h1, ceInfMu0_toReal 0, ceInfMu1_toReal 0, h2inv]

private lemma ceInfCoupledStep_eq (p : PMF (Fin 3) × Fin 3) :
    infCoupledStepKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma p =
      let μ' := if (p.1 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1
      (1 / 2 : ℝ≥0∞) • Measure.dirac (p.1, p.2, 0, 0, μ') +
        (1 / 2 : ℝ≥0∞) •
          Measure.dirac (p.1, p.2, 0, (if (p.1 1).toReal = 1 / 2 then 1 else 2), μ') := by
  ext B hB
  rw [infCoupledStepKernel_apply ceInfPw ceInfT ceInfGamma measurable_meanFieldStep_ceInf
    measurable_ceInfGamma measurable_ceInfT p hB, ceInfPw, lintegral_dirac, Fin.sum_univ_one,
    Fin.sum_univ_three]
  dsimp only [ceInfGamma, ceInfT]
  simp only [Fin.isValue, PMF.pure_apply, ↓reduceIte, one_mul, meanFieldStep_ceInf, add_apply,
    smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
  split_ifs with hp
  · simp only [ceInfMu0_apply]
    by_cases h0 : (p.1, p.2, (0 : Fin 1), (0 : Fin 3), ceInfMu0) ∈ B <;>
      by_cases h1 : (p.1, p.2, (0 : Fin 1), (1 : Fin 3), ceInfMu0) ∈ B <;>
      simp [h0, h1]
  · simp only [ceInfMu1_apply]
    by_cases h0 : (p.1, p.2, (0 : Fin 1), (0 : Fin 3), ceInfMu1) ∈ B <;>
      by_cases h2 : (p.1, p.2, (0 : Fin 1), (2 : Fin 3), ceInfMu1) ∈ B <;>
      simp [h0, h2]

private lemma four_eighths_ennreal : (8⁻¹ : ℝ≥0∞) + 8⁻¹ + 8⁻¹ + 8⁻¹ = 2⁻¹ := by
  have h8 : (8⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div]
  rw [h8, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private noncomputable def ceInfStatExplicit :
    Measure (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :=
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu0, 0, 0, 0, ceInfMu0) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu0, 0, 0, 1, ceInfMu0) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu0, 1, 0, 0, ceInfMu0) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu0, 1, 0, 1, ceInfMu0) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu1, 0, 0, 0, ceInfMu1) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu1, 0, 0, 2, ceInfMu1) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu1, 2, 0, 0, ceInfMu1) +
  (1 / 8 : ℝ≥0∞) • Measure.dirac (ceInfMu1, 2, 0, 2, ceInfMu1)

private lemma infCoupledStationaryMeasure_ceInf_eq :
    infCoupledStationaryMeasure pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma ceInfP =
      ceInfStatExplicit := by
  have : IsMarkovKernel (infCoupledStepKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma) :=
    isMarkovKernel_infCoupledStepKernel ceInfPw ceInfT ceInfGamma measurable_meanFieldStep_ceInf
      measurable_ceInfGamma measurable_ceInfT
  ext B hB
  rw [infCoupledStationaryMeasure_apply ceInfPw ceInfT ceInfGamma measurable_pmfFin3_coord
    measurable_meanFieldStep_ceInf measurable_ceInfGamma measurable_ceInfT hB]
  have hinner : ∀ μ : PMF (Fin 3), (∑ x' : Fin 3, μ x' *
      ∫⁻ w : Fin 1, ∑ u : Fin 1, ∑ xNext : Fin 3,
        B.indicator (fun _ ↦ ceInfGamma w x' u * ceInfT x' u μ xNext)
          (μ, x', u, xNext, meanFieldStep ceInfT μ (ceInfGamma w)) ∂ceInfPw) =
      ∑ x' : Fin 3, μ x' *
        infCoupledStepKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma (μ, x') B :=
    fun μ ↦ Finset.sum_congr rfl fun x' _ ↦ by
      rw [infCoupledStepKernel_apply ceInfPw ceInfT ceInfGamma measurable_meanFieldStep_ceInf
        measurable_ceInfGamma measurable_ceInfT (μ, x') hB]
  simp_rw [hinner]
  have hm_sum : Measurable (fun μ : PMF (Fin 3) ↦ ∑ x' : Fin 3, μ x' *
      infCoupledStepKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma (μ, x') B) := by
    refine Finset.measurable_sum _ fun x' _ ↦ ?_
    have hμx : Measurable (fun μ : PMF (Fin 3) ↦ μ x') := by
      have : (fun μ : PMF (Fin 3) ↦ μ x') = fun μ ↦ ENNReal.ofReal (μ x').toReal :=
        funext fun μ ↦ (ENNReal.ofReal_toReal (μ.apply_ne_top x')).symm
      rw [this]; exact ENNReal.measurable_ofReal.comp (measurable_pmfFin3_coord x')
    exact hμx.mul ((Kernel.measurable_coe _ hB).comp (measurable_id.prodMk measurable_const))
  rw [lintegral_ceInfP hm_sum]
  have hmu0_true : ((ceInfMu0 1).toReal = 1 / 2) ↔ True := by simp [ceInfMu0_toReal 1]
  have hmu1_false : ((ceInfMu1 1).toReal = 1 / 2) ↔ False := by
    rw [ceInfMu1_toReal 1]; norm_num
  simp_rw [Fin.sum_univ_three, ceInfCoupledStep_eq, hmu0_true, hmu1_false]
  simp only [↓reduceIte, ceInfMu0_apply, ceInfMu1_apply, Fin.isValue, zero_mul, add_zero,
    add_apply, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul, ceInfStatExplicit]
  have h8 : ∀ a b : ℝ≥0∞, (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * a +
      (1 / 2 : ℝ≥0∞) * b)) = (1 / 8 : ℝ≥0∞) * a + (1 / 8 : ℝ≥0∞) * b := fun a b ↦ by
    have he : ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) = 1 / 8 := by
      have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h8' : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h2, h8', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * a + (1 / 2 : ℝ≥0∞) * b))
        = ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) * a +
            ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) * b := by ring
      _ = (1 / 8 : ℝ≥0∞) * a + (1 / 8 : ℝ≥0∞) * b := by rw [he]
  rw [mul_add, h8, h8, mul_add, h8, h8]
  ring

private lemma isProb_ceInfStat :
    IsProbabilityMeasure (infCoupledStationaryMeasure pmfFin3MeasurableSpace ceInfPw
      ceInfT ceInfGamma ceInfP) :=
  isProbabilityMeasure_infCoupledStationaryMeasure ceInfPw ceInfT ceInfGamma
    measurable_pmfFin3_coord measurable_meanFieldStep_ceInf measurable_ceInfGamma measurable_ceInfT

private lemma ceInf_bottleneck_hit (z : PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :
    let κ := infExploreCoupledKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma
    let A : Set (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :=
      {z | z.2.1 = 0 ∧ z.2.2.1 = 0}
    ENNReal.ofReal (1 / 2 : ℝ) ≤ ((κ ^ 2) z) A := by
  intro κ A
  have hA : MeasurableSet A :=
    ((measurableSet_singleton (0 : Fin 3)).preimage measurable_snd.fst).inter
      ((measurableSet_singleton (0 : Fin 1)).preimage measurable_snd.snd.fst)
  let E0 : Set (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) := {y | y.2.2.2.1 = 0}
  have hE0 : MeasurableSet E0 := (measurableSet_singleton (0 : Fin 3)).preimage
    measurable_snd.snd.snd.fst
  have hyA : ∀ y ∈ E0, κ y A = 1 := fun y hy ↦ by
    dsimp only [κ, E0] at hy ⊢
    rw [infExploreCoupledKernel_apply, ceInfCoupledStep_eq]
    simp only [Set.mem_ofPred_eq] at hy
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    have h1 : (y.2.2.2.2, y.2.2.2.1, (0 : Fin 1), (0 : Fin 3),
        if (y.2.2.2.2 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1) ∈ A := ⟨hy, rfl⟩
    have h2 : (y.2.2.2.2, y.2.2.2.1, (0 : Fin 1),
        (if (y.2.2.2.2 1).toReal = 1 / 2 then (1 : Fin 3) else 2),
        if (y.2.2.2.2 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1) ∈ A := ⟨hy, rfl⟩
    simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one,
      ENNReal.add_halves 1]
  have hzE0 : κ z E0 = 1 / 2 := by
    dsimp only [κ]
    rw [infExploreCoupledKernel_apply, ceInfCoupledStep_eq]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hE0, smul_eq_mul, E0]
    split_ifs <;> simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ z hA]
  calc ENNReal.ofReal (1 / 2 : ℝ)
      = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat]
    _ = ∫⁻ _y in E0, (1 : ℝ≥0∞) ∂(κ z) := by rw [setLIntegral_const, hzE0, one_mul]
    _ = ∫⁻ y in E0, κ y A ∂(κ z) := setLIntegral_congr_fun hE0 fun y hy ↦ (hyA y hy).symm
    _ ≤ ∫⁻ y, κ y A ∂(κ z) := setLIntegral_le_lintegral _ _

private lemma ceInf_returnKernel_init_eq :
    let κ := infExploreCoupledKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma
    let πStat := infCoupledStationaryMeasure pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma
      ceInfP
    let A : Set (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :=
      {z | z.2.1 = 0 ∧ z.2.2.1 = 0}
    have hA : MeasurableSet A :=
      ((measurableSet_singleton (0 : Fin 3)).preimage measurable_snd.fst).inter
        ((measurableSet_singleton (0 : Fin 1)).preimage measurable_snd.snd.fst)
    IsProbabilityMeasure (condProbMeasure πStat A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure πStat A) ∧
      πStat.restrict A + (returnKernel κ hA) ∘ₘ (πStat.restrict Aᶜ) = condProbMeasure πStat A := by
  intro κ πStat A hA
  have : IsProbabilityMeasure πStat := isProb_ceInfStat
  have hπ_inv : κ.Invariant πStat := invariant_infExploreCoupledKernel ceInfPw ceInfT ceInfGamma
    invariant_ceInfP measurable_pmfFin3_coord measurable_meanFieldStep_ceInf
    measurable_ceInfGamma measurable_ceInfT
  have hπ_A : πStat A = 1 / 2 := by
    rw [show πStat = ceInfStatExplicit from infCoupledStationaryMeasure_ceInf_eq]
    simp only [ceInfStatExplicit, add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, A]
    have hne1 : (1 : Fin 3) ≠ 0 := by decide
    have hne2 : (2 : Fin 3) ≠ 0 := by decide
    simp [hne1, hne2, four_eighths_ennreal]
  have hπ_A_pos : 0 < πStat.real A := by rw [Measure.real, hπ_A]; norm_num
  have : IsMarkovKernel (returnKernel κ hA) :=
    isMarkovKernel_returnKernel_of_pow hA zero_lt_two (by norm_num) ceInf_bottleneck_hit
  obtain ⟨hprob_c, hinv_c⟩ :=
    invariant_returnKernel_of_pow hπ_inv hA hπ_A_pos zero_lt_two (by norm_num) ceInf_bottleneck_hit
  let proj : (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) → PMF (Fin 3) × Fin 3 :=
    fun z ↦ (z.2.2.2.2, z.2.2.2.1)
  have hproj : Measurable proj := measurable_snd.snd.snd.snd.prodMk measurable_snd.snd.snd.fst
  let lift : (PMF (Fin 3) × Fin 3) → (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :=
    fun p ↦ (ceInfMu0, 0, 0, p.2, p.1)
  have hlift : Measurable lift := measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have hmap_eq : (πStat.restrict Aᶜ).map proj = (πStat.restrict A).map proj := by
    classical
    ext C hC
    rw [Measure.map_apply hproj hC, Measure.map_apply hproj hC,
      Measure.restrict_apply (hC.preimage hproj), Measure.restrict_apply (hC.preimage hproj),
      show πStat = ceInfStatExplicit from infCoupledStationaryMeasure_ceInf_eq]
    have hne1' : ((1 : Fin 3) = 0) ↔ False := by decide
    have hne2' : ((2 : Fin 3) = 0) ↔ False := by decide
    have hS1 : MeasurableSet (proj ⁻¹' C ∩ Aᶜ) := (hC.preimage hproj).inter hA.compl
    have hS2 : MeasurableSet (proj ⁻¹' C ∩ A) := (hC.preimage hproj).inter hA
    simp only [ceInfStatExplicit, add_apply, smul_apply, Measure.dirac_apply' _ hS1,
      Measure.dirac_apply' _ hS2, smul_eq_mul]
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Pi.one_apply, A, proj, hne1', hne2', not_false_eq_true,
      not_true_eq_false, and_self, and_true, and_false, ↓reduceIte, mul_zero, add_zero, zero_add]
  have hret_bind : (returnKernel κ hA) ∘ₘ (πStat.restrict Aᶜ) =
      (returnKernel κ hA) ∘ₘ (πStat.restrict A) := by
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable _),
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    have hpt : ∀ z, returnKernel κ hA z B = returnKernel κ hA (lift (proj z)) B := fun z ↦ by
      have hκ : κ z = κ (lift (proj z)) := by
        dsimp only [κ, lift, proj]
        rw [infExploreCoupledKernel_apply, infExploreCoupledKernel_apply]
      exact congrArg (fun μ ↦ μ B) (returnKernel_eq_of_kernel_eq hA hκ)
    have hfun : (fun z ↦ returnKernel κ hA z B) =
        fun z ↦ returnKernel κ hA (lift (proj z)) B := funext hpt
    rw [hfun]
    calc ∫⁻ z, ((fun p ↦ returnKernel κ hA (lift p) B) (proj z)) ∂(πStat.restrict Aᶜ)
        = ∫⁻ p, returnKernel κ hA (lift p) B ∂((πStat.restrict Aᶜ).map proj) :=
          (lintegral_map ((Kernel.measurable_coe _ hB).comp hlift) hproj).symm
      _ = ∫⁻ p, returnKernel κ hA (lift p) B ∂((πStat.restrict A).map proj) := by rw [hmap_eq]
      _ = ∫⁻ z, ((fun p ↦ returnKernel κ hA (lift p) B) (proj z)) ∂(πStat.restrict A) :=
          lintegral_map ((Kernel.measurable_coe _ hB).comp hlift) hproj
  have hret_A : (returnKernel κ hA) ∘ₘ (πStat.restrict A) = πStat.restrict A := by
    have hinv' := hinv_c.def
    rw [condProbMeasure_def, hπ_A, one_div, inv_inv] at hinv'
    ext B hB
    have hB' := congrArg (fun ν : Measure _ ↦ ν B) hinv'
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_smul_measure,
      ← Measure.bind_apply hB (Kernel.aemeasurable _), smul_eq_mul, smul_apply, smul_eq_mul] at hB'
    have hmul := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) hB'
    have h2inv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    simpa only [← mul_assoc, h2inv, one_mul] using hmul
  refine ⟨hprob_c, hinv_c, ?_⟩
  rw [hret_bind, hret_A, ← two_smul ℝ≥0∞ (πStat.restrict A), condProbMeasure_def, hπ_A]
  simp only [one_div, inv_inv]

private lemma ae_ceInf_const_traj :
    let κ := infExploreCoupledKernel pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma
    let πStat := infCoupledStationaryMeasure pmfFin3MeasurableSpace ceInfPw ceInfT ceInfGamma
      ceInfP
    let P_prob := markovChainLaw πStat κ
    (∀ᵐ ω ∂P_prob, ∀ t, (ω t).1 = (ω 0).1) ∧
      P_prob {ω | (ω 0).1 = ceInfMu0} = 1 / 2 ∧
      P_prob {ω | (ω 0).1 = ceInfMu1} = 1 / 2 := by
  intro κ πStat P_prob
  have : IsProbabilityMeasure πStat := isProb_ceInfStat
  let Z := PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)
  let nextMu : PMF (Fin 3) → PMF (Fin 3) :=
    fun μ ↦ if (μ 1).toReal = 1 / 2 then ceInfMu0 else ceInfMu1
  have hnext_m : Measurable nextMu :=
    Measurable.ite ((measurableSet_singleton (1 / 2 : ℝ)).preimage (measurable_pmfFin3_coord 1))
      measurable_const measurable_const
  let S_rel : Set (Z × Z) := {p | p.2.1 = p.1.2.2.2.2 ∧ p.2.2.2.2.2 = nextMu p.1.2.2.2.2}
  have hS_rel : MeasurableSet S_rel :=
    (measurableSet_pmfFin3_eq measurable_snd.fst measurable_fst.snd.snd.snd.snd).inter
      (measurableSet_pmfFin3_eq measurable_snd.snd.snd.snd.snd
        (hnext_m.comp measurable_fst.snd.snd.snd.snd))
  have hstep_ae : ∀ᵐ ω ∂P_prob, ∀ t, (ω (t + 1)).1 = (ω t).2.2.2.2 ∧
      (ω (t + 1)).2.2.2.2 = nextMu (ω t).2.2.2.2 := by
    rw [ae_all_iff]
    intro t
    have hp := HasLaw.pair_succ_markovChainLaw πStat κ HasLaw.id t
    have hpair_m : Measurable (fun ω : ℕ → Z ↦ (ω t, ω (t + 1))) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hcomp0 : ((((κ ^ t : Kernel Z Z) ∘ₘ πStat) ⊗ₘ κ) S_relᶜ) = 0 := by
      rw [Measure.compProd_apply hS_rel.compl]
      have hfib : ∀ z : Z, κ z (Prod.mk z ⁻¹' S_relᶜ) = 0 := fun z ↦ by
        dsimp only [κ]
        rw [infExploreCoupledKernel_apply, ceInfCoupledStep_eq]
        have hm : MeasurableSet (Prod.mk z ⁻¹' S_relᶜ) :=
          hS_rel.compl.preimage (measurable_const.prodMk measurable_id)
        simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul, S_rel, nextMu]
        simp
      rw [lintegral_congr fun z ↦ by simpa using hfib z, lintegral_zero]
    have hp0 : P_prob {ω : ℕ → Z | ¬ ((ω (t + 1)).1 = (ω t).2.2.2.2 ∧
        (ω (t + 1)).2.2.2.2 = nextMu (ω t).2.2.2.2)} = 0 := by
      change P_prob {ω : ℕ → Z | (ω t, ω (t + 1)) ∈ S_relᶜ} = 0
      rw [show {ω : ℕ → Z | (ω t, ω (t + 1)) ∈ S_relᶜ} = (fun ω ↦ (ω t, ω (t + 1))) ⁻¹' S_relᶜ
          from rfl, ← Measure.map_apply hpair_m hS_rel.compl]
      simpa only [id_eq] using congrArg (fun ν ↦ ν S_relᶜ) hp.map_eq |>.trans hcomp0
    exact ae_iff.mpr hp0
  let E01 : Set Z := {z | z.1 = z.2.2.2.2 ∧ (z.1 = ceInfMu0 ∨ z.1 = ceInfMu1)}
  have hE01 : MeasurableSet E01 :=
    (measurableSet_pmfFin3_eq measurable_fst measurable_snd.snd.snd.snd).inter
      (((measurableSet_pmfFin3_singleton ceInfMu0).union
        (measurableSet_pmfFin3_singleton ceInfMu1)).preimage measurable_fst)
  have h0_ae : ∀ᵐ ω ∂P_prob, ω 0 ∈ E01 := by
    have hpi0 : πStat E01ᶜ = 0 := by
      rw [show πStat = ceInfStatExplicit from infCoupledStationaryMeasure_ceInf_eq]
      simp only [ceInfStatExplicit, add_apply, smul_apply, Measure.dirac_apply' _ hE01.compl,
        smul_eq_mul, E01]
      simp
    have hp0 : P_prob {ω : ℕ → Z | ω 0 ∉ E01} = 0 := by
      change P_prob {ω : ℕ → Z | ω 0 ∈ E01ᶜ} = 0
      rw [show {ω : ℕ → Z | ω 0 ∈ E01ᶜ} = (fun ω ↦ ω 0) ⁻¹' E01ᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) hE01.compl, markovChainLaw_map_eval_zero, hpi0]
    exact ae_iff.mpr hp0
  have hconst_ae : ∀ᵐ ω ∂P_prob, ∀ t, (ω t).1 = (ω 0).1 := by
    filter_upwards [h0_ae, hstep_ae] with ω ⟨h0eq, h0or⟩ hst
    have hind : ∀ t, (ω t).1 = (ω 0).1 ∧ (ω t).2.2.2.2 = (ω 0).1 := by
      intro t
      induction t with
      | zero => exact ⟨rfl, h0eq.symm⟩
      | succ t ih =>
        obtain ⟨hs1, hs2⟩ := hst t
        have hnx : nextMu (ω 0).1 = (ω 0).1 := by
          rcases h0or with h | h <;> rw [h]
          · simp [nextMu, ceInfMu0_toReal 1]
          · simp [nextMu, ceInfMu1_toReal 1]
        exact ⟨hs1.trans ih.2, hs2.trans (by rw [ih.2, hnx])⟩
    exact fun t ↦ (hind t).1
  have hS0 : MeasurableSet {z : Z | z.1 = ceInfMu0} :=
    (measurableSet_pmfFin3_singleton ceInfMu0).preimage measurable_fst
  have hS1 : MeasurableSet {z : Z | z.1 = ceInfMu1} :=
    (measurableSet_pmfFin3_singleton ceInfMu1).preimage measurable_fst
  have hm0 : P_prob {ω | (ω 0).1 = ceInfMu0} = 1 / 2 := by
    rw [show {ω : ℕ → Z | (ω 0).1 = ceInfMu0} = (fun ω ↦ ω 0) ⁻¹' {z : Z | z.1 = ceInfMu0}
        from rfl, ← Measure.map_apply (measurable_pi_apply 0) hS0, markovChainLaw_map_eval_zero,
      show πStat = ceInfStatExplicit from infCoupledStationaryMeasure_ceInf_eq]
    simp [ceInfStatExplicit, Measure.dirac_apply' _ hS0, ceInfMu0_ne_ceInfMu1.symm,
      four_eighths_ennreal]
  have hm1 : P_prob {ω | (ω 0).1 = ceInfMu1} = 1 / 2 := by
    rw [show {ω : ℕ → Z | (ω 0).1 = ceInfMu1} = (fun ω ↦ ω 0) ⁻¹' {z : Z | z.1 = ceInfMu1}
        from rfl, ← Measure.map_apply (measurable_pi_apply 0) hS1, markovChainLaw_map_eval_zero,
      show πStat = ceInfStatExplicit from infCoupledStationaryMeasure_ceInf_eq]
    simp [ceInfStatExplicit, Measure.dirac_apply' _ hS1, ceInfMu0_ne_ceInfMu1,
      four_eighths_ennreal]
  exact ⟨hconst_ae, hm0, hm1⟩

private lemma ceBeta_isRobbinsMonro :
    IsRobbinsMonroStepSize (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) := by
  have heq : (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
    ext k; field_simp
  rw [heq]
  exact isRobbinsMonroStepSize_one_div_succ.const_mul (by norm_num)

private lemma corollary_sgd_inf_literal_counterexample_aux :
    let P_w := ceInfPw
    let T := ceInfT
    let γ := ceInfGamma
    let P := ceInfP
    let P_0 := trainedMeasureInf P 0
    let Z_proc : ℕ → (ℕ → PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) →
        PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3) := fun t ω ↦ ω t
    let κ := infExploreCoupledKernel pmfFin3MeasurableSpace P_w T γ
    let πStat := infCoupledStationaryMeasure pmfFin3MeasurableSpace P_w T γ P
    let P_prob := markovChainLaw πStat κ
    let Φ : Fin 3 → Fin 1 → PMF (Fin 3) → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
    let c : Fin 3 → Fin 1 → PMF (Fin 3) → ℝ :=
      fun _ _ μ ↦ if (μ 1).toReal = 1 / 2 then 1 else -1
    let β : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
    let A : Set (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :=
      {z | z.2.1 = 0 ∧ z.2.2.1 = 0}
    let hA : MeasurableSet A :=
      ((measurableSet_singleton (0 : Fin 3)).preimage measurable_snd.fst).inter
        ((measurableSet_singleton (0 : Fin 1)).preimage measurable_snd.snd.fst)
    let μ₀_A := πStat.restrict A + (returnKernel κ hA) ∘ₘ (πStat.restrict Aᶜ)
    let α : ℕ → Fin 3 → Fin 1 →
        (ℕ → PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) → ℝ :=
      fun t x' u' ω ↦ visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    let kFeat : PMF (Fin 3) → EuclideanSpace ℝ (Fin 1) := fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)
    IsProbabilityMeasure P_w ∧ IsProbabilityMeasure P ∧ IsMarkovKernel κ ∧
      IsProbabilityMeasure πStat ∧
      (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ).Invariant P ∧
      0 < ∫ ν, (ν 0).toReal ∂P ∧ 0 < ∫ w, (γ w 0 0).toReal ∂P_w ∧
      P_0 = P ∧ 0 < minGramEigenvalue P_0 (by decide : 0 < 1) (Φ 0 0) ∧
      (∀ z, ENNReal.ofReal (1 / 2 : ℝ) ≤ ((κ ^ 2) z) A) ∧
      IsMarkovKernel (returnKernel κ hA) ∧
      IsProbabilityMeasure (condProbMeasure πStat A) ∧
      (returnKernel κ hA).Invariant (condProbMeasure πStat A) ∧
      μ₀_A = condProbMeasure πStat A ∧
      (∀ t : ℕ, tvDist (P_prob.map (fun ω ↦ ω t)) πStat = 0) ∧
      (∀ k : ℕ, tvDist ((@markovChainLaw _ _ μ₀_A (returnKernel κ hA)
          (isMarkovKernel_returnKernel_of_pow hA zero_lt_two (by norm_num)
            ceInf_bottleneck_hit)).map
          (fun ω ↦ ω k)) (condProbMeasure πStat A) = 0) ∧
      (¬ ∃ (ε : ℝ) (ν : Measure (PMF (Fin 3))),
        0 < ε ∧ IsDoeblinMinorized (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ) ε ν) ∧
      (∀ t : ℕ, tvDist (((commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ) ^ t) ceInfMu0) P =
        1) ∧
      (∀ᵐ ω ∂P_prob, (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
        ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2)) ∧
      (∃! θStar : EuclideanSpace ℝ (Fin 1),
        IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
          θStar = 0 ∧ sgdPopLoss kFeat (c 0 0) P_0 θStar = 1) ∧
      (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
        (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
          (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 2)) ∧
      P_prob {ω | Tendsto (fun t ↦ (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
        (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 1)} = 1 / 2 ∧
      P_prob {ω | Tendsto (fun t ↦ (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
        (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 (-1))} = 1 / 2 ∧
      ¬ (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
        (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
          (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 1)) ∧
      ¬ (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
        (fun _ _ ↦ 0) 0 0 t ω) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1)))) := by
  intro P_w T γ P P_0 Z_proc κ πStat P_prob Φ c β A hA μ₀_A α kFeat
  have hinv_P := invariant_ceInfP
  have : IsProbabilityMeasure πStat := isProb_ceInfStat
  have hπ_inv : κ.Invariant πStat := invariant_infExploreCoupledKernel P_w T γ hinv_P
    measurable_pmfFin3_coord measurable_meanFieldStep_ceInf measurable_ceInfGamma measurable_ceInfT
  have hx_pos : 0 < ∫ ν, (ν 0).toReal ∂P := by
    rw [integral_ceInfP (measurable_pmfFin3_coord 0), ceInfMu0_toReal 0, ceInfMu1_toReal 0]
    norm_num
  have hexp : 0 < ∫ w, (γ w 0 0).toReal ∂P_w := by
    dsimp only [P_w, ceInfPw]
    rw [integral_dirac]; simp [γ, ceInfGamma]
  have hP0_eq : P_0 = P := trainedMeasureInf_ceInfP_eq
  have : IsProbabilityMeasure P_0 := hP0_eq.symm ▸ isProbabilityMeasure_ceInfP
  have hΦ_m : Measurable (Φ 0 0) := measurable_const
  have hΦ_b : ∀ μ k, |Φ 0 0 μ k| ≤ 1 := fun _ _ ↦ by simp [Φ]
  have hlam : 0 < minGramEigenvalue P_0 (by decide : 0 < 1) (Φ 0 0) := by
    refine lt_of_lt_of_le zero_lt_one (le_minGramEigenvalue_of_forall (by decide) fun v ↦ ?_)
    rw [dotProduct_mulVec_gramMatrix (integrable_feature_mul hΦ_m hΦ_b) v]
    simp [Φ, probReal_univ]
  have : IsMarkovKernel (returnKernel κ hA) :=
    isMarkovKernel_returnKernel_of_pow hA zero_lt_two (by norm_num) ceInf_bottleneck_hit
  obtain ⟨hprob_c, hinv_c, hμ0_eq⟩ := ceInf_returnKernel_init_eq
  have htv_full : ∀ t : ℕ, tvDist (P_prob.map (fun ω ↦ ω t)) πStat = 0 := fun t ↦ by
    rw [Measure.markovChainLaw_map_eval, hπ_inv.pow_comp t, tvDist_self]
  have htv_ret : ∀ k : ℕ, tvDist ((@markovChainLaw _ _ μ₀_A (returnKernel κ hA) ‹_›).map
      (fun ω ↦ ω k)) (condProbMeasure πStat A) = 0 := fun k ↦ by
    dsimp only [μ₀_A]
    rw [Measure.markovChainLaw_map_eval, hμ0_eq, hinv_c.pow_comp k, tvDist_self]
  have : IsMarkovKernel (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ) :=
    isMarkovKernel_commonNoiseMfKernel T P_w γ measurable_meanFieldStep_ceInf
  have hno_doeb : ¬ ∃ (ε : ℝ) (ν : Measure (PMF (Fin 3))),
      0 < ε ∧ IsDoeblinMinorized (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ) ε ν := by
    rintro ⟨ε, ν, hε, hD⟩
    have hle := hD.tvDist_le ceInfMu0 ceInfMu1
    rw [commonNoiseMfKernel_ceInf_mu0, commonNoiseMfKernel_ceInf_mu1, tvDist_dirac_left] at hle
    have hsing : (Measure.dirac ceInfMu1).real {ceInfMu0} = 0 := by
      rw [Measure.real, Measure.dirac_apply' _ (measurableSet_pmfFin3_singleton ceInfMu0)]
      simp [ceInfMu0_ne_ceInfMu1.symm]
    rw [hsing, sub_zero, mul_one] at hle
    linarith
  have hpow_mf : ∀ t : ℕ,
      ((commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ ^ t) ceInfMu0) =
        Measure.dirac ceInfMu0 := fun t ↦ by
    induction t with
    | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    | succ t ih =>
      have hpow : (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ ^ (t + 1) :
          Kernel _ _) = commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ ∘ₖ
            (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ ^ t) := by
        simpa only [Nat.add_comm t 1, pow_one] using
          Kernel.pow_add (commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ) 1 t
      rw [hpow, Kernel.comp_apply, ih, Measure.dirac_bind (Kernel.measurable _),
        commonNoiseMfKernel_ceInf_mu0]
  have htv_mf : ∀ t : ℕ,
      tvDist (((commonNoiseMfKernel pmfFin3MeasurableSpace T P_w γ) ^ t) ceInfMu0) P = 1 :=
    fun t ↦ by
      rw [hpow_mf t, tvDist_dirac_left]
      have hp0 : P.real {ceInfMu0} = 1 / 2 := by
        rw [Measure.real, show P = ceInfP from rfl, ceInfP]
        simp [Measure.dirac_apply' _ (measurableSet_pmfFin3_singleton ceInfMu0),
          ceInfMu0_ne_ceInfMu1.symm]
      rw [hp0]; norm_num
  obtain ⟨_, _, _, hae_vis⟩ := returnKernel_hasLaw_subsampled (fun t ↦ measurable_pi_apply t)
    (HasLaw.id (μ := P_prob)) hA zero_lt_two (by norm_num) ceInf_bottleneck_hit
  have hc_m : Measurable (c 0 0) :=
    Measurable.ite ((measurableSet_singleton (1 / 2 : ℝ)).preimage (measurable_pmfFin3_coord 1))
      measurable_const measurable_const
  have hk_eq : ∀ μ (v : EuclideanSpace ℝ (Fin 1)), ⟪kFeat μ, v⟫_ℝ = v 0 := fun μ v ↦ by
    simp [kFeat, Φ, PiLp.inner_apply]
  have hpop_form : ∀ v : EuclideanSpace ℝ (Fin 1),
      sgdPopLoss kFeat (c 0 0) P_0 v = (v 0) ^ 2 + 1 := fun v ↦ by
    rw [sgdPopLoss_def, hP0_eq]
    have hm : Measurable (fun μ : PMF (Fin 3) ↦ sgdQuadLoss kFeat (c 0 0) μ v) := by
      simp_rw [sgdQuadLoss_apply, hk_eq]
      exact (measurable_const.sub hc_m).pow_const 2
    rw [integral_ceInfP hm]
    simp only [sgdQuadLoss_apply, hk_eq, c, ceInfMu0_toReal 1, ceInfMu1_toReal 1, ↓reduceIte]
    norm_num; ring
  have hθStar_ex : ∃! θStar : EuclideanSpace ℝ (Fin 1),
      IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
        θStar = 0 ∧ sgdPopLoss kFeat (c 0 0) P_0 θStar = 1 := by
    refine ⟨0, ⟨?_, rfl, by rw [hpop_form]; simp⟩, fun v ⟨hv, _, _⟩ ↦ ?_⟩
    · rw [← forall_sgdPopLoss_le_iff_isL2Minimizer]
      intro v; rw [hpop_form, hpop_form]; simp [sq_nonneg (v 0)]
    · have hle := (forall_sgdPopLoss_le_iff_isL2Minimizer P_0 (Φ 0 0) (c 0 0) v).mpr hv 0
      rw [hpop_form, hpop_form] at hle
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hle
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0)])
      ext i
      rcases Fin.exists_fin_one.mp ⟨i, rfl⟩ with rfl
      simpa only [PiLp.zero_apply] using hv0
  have hRM := ceBeta_isRobbinsMonro
  have hα_ae : ∀ᵐ ω ∂P_prob, (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
      ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2) := by
    filter_upwards [hae_vis] with ω ⟨hmono, _, hstep⟩
    obtain ⟨hv, hz⟩ := hstep β
    have hv' : ∀ k, α (visitTimeSet Z_proc A k ω) 0 0 ω = β k := fun k ↦ by
      dsimp only [α, A]; exact hv k
    have hz' : ∀ t, t ∉ Set.range (fun k ↦ visitTimeSet Z_proc A k ω) → α t 0 0 ω = 0 :=
      fun t ht ↦ by dsimp only [α, A] at ht ⊢; exact hz t ht
    have hsum_eq : (fun k ↦ α (visitTimeSet Z_proc A k ω) 0 0 ω) = β := funext hv'
    have hsq_eq : (fun k ↦ α (visitTimeSet Z_proc A k ω) 0 0 ω ^ 2) = fun k ↦ β k ^ 2 :=
      funext fun k ↦ by rw [hv' k]
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_,
      (summable_iff_summable_visit hmono hz').not.mpr (by rw [hsum_eq]; exact hRM.not_summable),
      (summable_sq_iff_summable_visit_sq hmono hz').mpr (by rw [hsq_eq]; exact hRM.summable_sq)⟩
    · dsimp only [α]; rw [visitStepSize_def]
      split_ifs
      · exact hRM.nonneg _
      · exact le_rfl
    · dsimp only [α]; rw [visitStepSize_def]
      split_ifs with h
      · exact (ht h).elim
      · rfl
  have hprod0 : Tendsto (fun k ↦ ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 0) := by
    have heq : (fun k ↦ ∏ j ∈ Finset.range k, (1 - β j)) =
        fun k ↦ ∏ j ∈ Finset.Ico 0 k, (1 - 1 * β j) := by
      ext k; simp [Nat.Ico_zero_eq_range]
    rw [heq]
    refine tendsto_prod_one_sub_mul_zero hRM.nonneg hRM.not_summable zero_lt_one (m := 0)
      fun k _ ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [one_mul, div_le_one (by positivity)]; linarith
  obtain ⟨hconst_traj, hm0, hm1⟩ := ae_ceInf_const_traj
  have hconv_case : ∀ᵐ ω ∂P_prob,
      ((ω 0).1 = ceInfMu0 → Tendsto (fun t ↦ (indLearnThetaIter Φ c α
        (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
        (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 1)) ∧
      ((ω 0).1 = ceInfMu1 → Tendsto (fun t ↦ (indLearnThetaIter Φ c α
        (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
        (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 (-1))) := by
    filter_upwards [hae_vis, hconst_traj] with ω ⟨hmono, hmem, hstep⟩ htr
    obtain ⟨hv, hz⟩ := hstep β
    have hz' : ∀ t, t ∉ Set.range (fun k ↦ visitTimeSet Z_proc A k ω) → α t 0 0 ω = 0 :=
      fun t ht ↦ by dsimp only [α, A] at ht ⊢; exact hz t ht
    have hv' : ∀ k, α (visitTimeSet Z_proc A k ω) 0 0 ω = β k := fun k ↦ by
      dsimp only [α, A]; exact hv k
    let θSeq : ℕ → ℝ := fun t ↦ (indLearnThetaIter Φ c α
      (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
      (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 t ω) 0
    have hconst_seq : ∀ t, t ∉ Set.range (fun k ↦ visitTimeSet Z_proc A k ω) →
        θSeq (t + 1) = θSeq t := fun t ht ↦ by
      dsimp only [θSeq]; simp [indLearnThetaIter_succ, hz' t ht]
    refine ⟨fun h0 ↦ tendsto_of_visit_tendsto hmono hconst_seq ?_,
        fun h1 ↦ tendsto_of_visit_tendsto hmono hconst_seq ?_⟩
    · have hrec : ∀ k, θSeq (visitTimeSet Z_proc A k ω) - 1 =
          -(∏ j ∈ Finset.range k, (1 - β j)) := fun k ↦ by
        induction k with
        | zero =>
          dsimp only [θSeq]
          rw [indLearnThetaIter_visit_eq_sgdIter Φ c α
            (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 ω hmono
            (fun m ↦ (hmem m : (Z_proc _ _).2.1 = 0 ∧ (Z_proc _ _).2.2.1 = 0)) hz' 0,
            sgdIter_zero]
          simp
        | succ k ih =>
          dsimp only [θSeq]
          rw [indLearnThetaIter_visit_eq_sgdIter Φ c α
            (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 ω hmono
            (fun m ↦ (hmem m : (Z_proc _ _).2.1 = 0 ∧ (Z_proc _ _).2.2.1 = 0)) hz' (k + 1),
            sgdIter_succ, Finset.prod_range_succ]
          have hprev := indLearnThetaIter_visit_eq_sgdIter Φ c α
            (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 ω hmono
            (fun m ↦ (hmem m : (Z_proc _ _).2.1 = 0 ∧ (Z_proc _ _).2.2.1 = 0)) hz' k
          have hc0 : c 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1 = 1 := by
            rw [htr _, h0]; simp [c, ceInfMu0_toReal 1]
          have hprev' : (sgdIter (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0)
              (fun m ↦ 1 / 2 * α (visitTimeSet Z_proc A m ω) 0 0 ω)
              (fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1) 0 k ω) 0 =
              θSeq (visitTimeSet Z_proc A k ω) := by
            dsimp only [θSeq]; rw [hprev]
          have hφ0 : Φ 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1 0 = 1 := rfl
          change (sgdIter (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0)
              (fun m ↦ 1 / 2 * α (visitTimeSet Z_proc A m ω) 0 0 ω)
              (fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1) 0 k ω -
            (1 / 2 * α (visitTimeSet Z_proc A k ω) 0 0 ω) •
              ((2 * (⟪WithLp.toLp 2 (Φ 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1),
                sgdIter (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0)
                  (fun m ↦ 1 / 2 * α (visitTimeSet Z_proc A m ω) 0 0 ω)
                  (fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1) 0 k ω⟫_ℝ -
                c 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1)) •
                WithLp.toLp 2 (Φ 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1))) 0 - 1 = _
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, Fin.isValue, hφ0, mul_one, hc0,
            hprev', hv' k]
          calc θSeq (visitTimeSet Z_proc A k ω) -
                (1 / 2 * β k) * (2 * (θSeq (visitTimeSet Z_proc A k ω) - 1)) - 1
              = (θSeq (visitTimeSet Z_proc A k ω) - 1) * (1 - β k) := by ring
            _ = -((∏ j ∈ Finset.range k, (1 - β j)) * (1 - β k)) := by rw [ih]; ring
      have heq : (fun k ↦ θSeq (visitTimeSet Z_proc A k ω)) =
          fun k ↦ 1 - ∏ j ∈ Finset.range k, (1 - β j) := by
        funext k; linarith [hrec k]
      rw [heq]
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod0
    · have hrec : ∀ k, θSeq (visitTimeSet Z_proc A k ω) + 1 =
          ∏ j ∈ Finset.range k, (1 - β j) := fun k ↦ by
        induction k with
        | zero =>
          dsimp only [θSeq]
          rw [indLearnThetaIter_visit_eq_sgdIter Φ c α
            (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 ω hmono
            (fun m ↦ (hmem m : (Z_proc _ _).2.1 = 0 ∧ (Z_proc _ _).2.2.1 = 0)) hz' 0,
            sgdIter_zero]
          simp
        | succ k ih =>
          dsimp only [θSeq]
          rw [indLearnThetaIter_visit_eq_sgdIter Φ c α
            (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 ω hmono
            (fun m ↦ (hmem m : (Z_proc _ _).2.1 = 0 ∧ (Z_proc _ _).2.2.1 = 0)) hz' (k + 1),
            sgdIter_succ, Finset.prod_range_succ]
          have hprev := indLearnThetaIter_visit_eq_sgdIter Φ c α
            (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 ω hmono
            (fun m ↦ (hmem m : (Z_proc _ _).2.1 = 0 ∧ (Z_proc _ _).2.2.1 = 0)) hz' k
          have hc1 : c 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1 = -1 := by
            rw [htr _, h1]; simp [c, ceInfMu1_toReal 1]
          have hprev' : (sgdIter (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0)
              (fun m ↦ 1 / 2 * α (visitTimeSet Z_proc A m ω) 0 0 ω)
              (fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1) 0 k ω) 0 =
              θSeq (visitTimeSet Z_proc A k ω) := by
            dsimp only [θSeq]; rw [hprev]
          have hφ0 : Φ 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1 0 = 1 := rfl
          change (sgdIter (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0)
              (fun m ↦ 1 / 2 * α (visitTimeSet Z_proc A m ω) 0 0 ω)
              (fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1) 0 k ω -
            (1 / 2 * α (visitTimeSet Z_proc A k ω) 0 0 ω) •
              ((2 * (⟪WithLp.toLp 2 (Φ 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1),
                sgdIter (fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)) (c 0 0)
                  (fun m ↦ 1 / 2 * α (visitTimeSet Z_proc A m ω) 0 0 ω)
                  (fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1) 0 k ω⟫_ℝ -
                c 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1)) •
                WithLp.toLp 2 (Φ 0 0 (Z_proc (visitTimeSet Z_proc A k ω) ω).1))) 0 + 1 = _
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, Fin.isValue, hφ0, mul_one, hc1,
            hprev', hv' k]
          calc θSeq (visitTimeSet Z_proc A k ω) -
                (1 / 2 * β k) * (2 * (θSeq (visitTimeSet Z_proc A k ω) - (-1))) + 1
              = (θSeq (visitTimeSet Z_proc A k ω) + 1) * (1 - β k) := by ring
            _ = (∏ j ∈ Finset.range k, (1 - β j)) * (1 - β k) := by rw [ih]
      have heq : (fun k ↦ θSeq (visitTimeSet Z_proc A k ω)) =
          fun k ↦ (∏ j ∈ Finset.range k, (1 - β j)) - 1 := by
        funext k; linarith [hrec k]
      rw [heq]
      simpa only [zero_sub] using hprod0.sub (tendsto_const_nhds (x := (1 : ℝ)))
  let Z := PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)
  have h0or1 : ∀ᵐ ω ∂P_prob, (ω 0).1 = ceInfMu0 ∨ (ω 0).1 = ceInfMu1 := by
    have hS01 : MeasurableSet ({z : Z | z.1 = ceInfMu0 ∨ z.1 = ceInfMu1}ᶜ) :=
      (((measurableSet_pmfFin3_singleton ceInfMu0).union
        (measurableSet_pmfFin3_singleton ceInfMu1)).preimage measurable_fst).compl
    have hpi : πStat {z : Z | z.1 = ceInfMu0 ∨ z.1 = ceInfMu1}ᶜ = 0 := by
      rw [show πStat = ceInfStatExplicit from infCoupledStationaryMeasure_ceInf_eq]
      simp [ceInfStatExplicit, Measure.dirac_apply' _ hS01]
    have hp0 : P_prob {ω : ℕ → Z | ¬ ((ω 0).1 = ceInfMu0 ∨ (ω 0).1 = ceInfMu1)} = 0 := by
      rw [show {ω : ℕ → Z | ¬ ((ω 0).1 = ceInfMu0 ∨ (ω 0).1 = ceInfMu1)} =
          (fun ω : ℕ → Z ↦ ω 0) ⁻¹' ({z : Z | z.1 = ceInfMu0 ∨ z.1 = ceInfMu1}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) hS01, markovChainLaw_map_eval_zero, hpi]
    exact ae_iff.mpr hp0
  have hloss_ae : ∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
      (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
        (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 2) := by
    filter_upwards [hconv_case, h0or1] with ω ⟨h0c, h1c⟩ hor
    simp_rw [hpop_form]
    rcases hor with h0 | h1
    · convert ((h0c h0).pow 2).add (tendsto_const_nhds (x := (1 : ℝ))) using 2; norm_num
    · convert ((h1c h1).pow 2).add (tendsto_const_nhds (x := (1 : ℝ))) using 2; norm_num
  let S_one : Set (ℕ → Z) :=
    {ω | Tendsto (fun t ↦ (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
      (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
      (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 1)}
  let S_mone : Set (ℕ → Z) :=
    {ω | Tendsto (fun t ↦ (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
      (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
      (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 (-1))}
  have hdisj : Disjoint S_one S_mone := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    have heq := tendsto_nhds_unique h1 h2; norm_num at heq
  have hge1 : (1 / 2 : ℝ≥0∞) ≤ P_prob S_one := by
    let E0 : Set (ℕ → Z) := {ω | (ω 0).1 = ceInfMu0}
    have hE0_sub : ∀ᵐ ω ∂P_prob, ω ∈ E0 → ω ∈ S_one :=
      hconv_case.mono fun ω ⟨h0c, _⟩ h0 ↦ h0c h0
    have h0 : P_prob (E0 \ S_one) = 0 := by
      rw [show E0 \ S_one = {ω | ¬ (ω ∈ E0 → ω ∈ S_one)} from by ext ω; simp [not_imp]]
      exact ae_iff.mp hE0_sub
    have hm_le : P_prob E0 ≤ P_prob S_one := calc
      P_prob E0 ≤ P_prob (S_one ∪ (E0 \ S_one)) :=
        measure_mono fun ω hω ↦ by
          by_cases hs : ω ∈ S_one <;> [exact Or.inl hs; exact Or.inr ⟨hω, hs⟩]
      _ ≤ P_prob S_one + P_prob (E0 \ S_one) := measure_union_le _ _
      _ = P_prob S_one := by rw [h0, add_zero]
    dsimp only [E0] at hm_le
    rwa [hm0] at hm_le
  have hge2 : (1 / 2 : ℝ≥0∞) ≤ P_prob S_mone := by
    let E1 : Set (ℕ → Z) := {ω | (ω 0).1 = ceInfMu1}
    have hE1_sub : ∀ᵐ ω ∂P_prob, ω ∈ E1 → ω ∈ S_mone :=
      hconv_case.mono fun ω ⟨_, h1c⟩ h1 ↦ h1c h1
    have h0 : P_prob (E1 \ S_mone) = 0 := by
      rw [show E1 \ S_mone = {ω | ¬ (ω ∈ E1 → ω ∈ S_mone)} from by ext ω; simp [not_imp]]
      exact ae_iff.mp hE1_sub
    have hm_le : P_prob E1 ≤ P_prob S_mone := calc
      P_prob E1 ≤ P_prob (S_mone ∪ (E1 \ S_mone)) :=
        measure_mono fun ω hω ↦ by
          by_cases hs : ω ∈ S_mone <;> [exact Or.inl hs; exact Or.inr ⟨hω, hs⟩]
      _ ≤ P_prob S_mone + P_prob (E1 \ S_mone) := measure_union_le _ _
      _ = P_prob S_mone := by rw [h0, add_zero]
    dsimp only [E1] at hm_le
    rwa [hm1] at hm_le
  have hα_m : ∀ s x' u', Measurable (fun ω ↦ α s x' u' ω) := by
    intro s x' u'
    let A' : Set Z := {z | z.2.1 = x' ∧ z.2.2.1 = u'}
    have hA' : MeasurableSet A' :=
      ((measurableSet_singleton x').preimage measurable_snd.fst).inter
        ((measurableSet_singleton u').preimage measurable_snd.snd.fst)
    have hY : ∀ m, Measurable (fun ω : ℕ → Z ↦
        @decide (Z_proc m ω ∈ A') (Classical.propDecidable _)) := by
      intro m
      refine measurable_to_countable' fun b ↦ ?_
      cases b
      · have heq : (fun ω : ℕ → Z ↦
            @decide (Z_proc m ω ∈ A') (Classical.propDecidable _)) ⁻¹' {false} =
            (fun ω : ℕ → Z ↦ ω m) ⁻¹' A'ᶜ := by
          ext ω; by_cases hmem : ω m ∈ A' <;> simp [Z_proc, hmem]
        rw [heq]; exact hA'.compl.preimage (measurable_pi_apply m)
      · have heq : (fun ω : ℕ → Z ↦
            @decide (Z_proc m ω ∈ A') (Classical.propDecidable _)) ⁻¹' {true} =
            (fun ω : ℕ → Z ↦ ω m) ⁻¹' A' := by
          ext ω; by_cases hmem : ω m ∈ A' <;> simp [Z_proc, hmem]
        rw [heq]; exact hA'.preimage (measurable_pi_apply m)
    have heq : (fun ω ↦ α s x' u' ω) = fun ω ↦
        @ite ℝ (ω s ∈ A') (Classical.propDecidable _)
          (β (visitCount (fun i ↦ @decide (Z_proc i ω ∈ A') (Classical.propDecidable _))
            true s)) 0 := by
      funext ω; dsimp only [α]; rw [visitStepSize_def]
    rw [heq]
    classical
    refine Measurable.ite (hA'.preimage (measurable_pi_apply (X := fun _ : ℕ ↦ Z) s)) ?_
      measurable_const
    change Measurable (fun ω : ℕ → Z ↦
      β (visitCount (fun i ↦ @decide (Z_proc i ω ∈ A') (Classical.propDecidable _)) true s))
    refine (measurable_of_countable β).comp (measurable_to_countable' fun k ↦ ?_)
    have hvc : Measurable (fun ω : ℕ → Z ↦ visitCount
        (fun i ↦ @decide (Z_proc i ω ∈ A') (Classical.propDecidable _)) true s) := by
      clear k heq
      induction s with
      | zero => simp [visitCount_zero]
      | succ m ih =>
        simp_rw [visitCount_succ]
        exact Measurable.ite ((measurableSet_singleton true).preimage (hY m))
          (ih.add measurable_const) ih
    exact hvc (measurableSet_singleton k)
  have hit_m : ∀ t, Measurable (fun ω ↦ indLearnThetaIter Φ c α
      (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
      (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 t ω) := fun t ↦ by
    induction t with
    | zero => simp_rw [indLearnThetaIter_zero]; exact measurable_const
    | succ t ih =>
      simp_rw [indLearnThetaIter_succ]
      have hc_t : Measurable (fun ω ↦ c (Z_proc t ω).2.1 (Z_proc t ω).2.2.1 (Z_proc t ω).1) :=
        Measurable.ite ((measurableSet_singleton (1 / 2 : ℝ)).preimage
          ((measurable_pmfFin3_coord 1).comp (measurable_fst.comp (measurable_pi_apply t))))
          measurable_const measurable_const
      have hφ_t : Measurable (fun ω ↦ WithLp.toLp 2 (Φ 0 0 (Z_proc t ω).1)) := by
        dsimp only [Φ]; exact measurable_const
      exact ih.add ((hα_m t 0 0).smul ((hc_t.sub
        ((continuous_inner (𝕜 := ℝ)).measurable.comp (hφ_t.prodMk ih))).smul hφ_t))
  have hS_one_meas : MeasurableSet S_one :=
    measurableSet_tendsto_real (fun t ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp (hit_m t)) 1
  have hS_mone_meas : MeasurableSet S_mone :=
    measurableSet_tendsto_real (fun t ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp (hit_m t)) (-1)
  have hnot_loss : ¬ (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
      (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
        (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 1)) := fun hbad ↦ by
    obtain ⟨ω, h1, h2⟩ := (hloss_ae.and hbad).exists
    have heq := tendsto_nhds_unique h1 h2; norm_num at heq
  have hnot_it : ¬ (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ indLearnThetaIter Φ c α
      (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
      (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 t ω) atTop
      (𝓝 (0 : EuclideanSpace ℝ (Fin 1)))) := fun hbad ↦ by
    obtain ⟨ω, h1, h2⟩ := (hloss_ae.and hbad).exists
    have h2' : Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
        (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
          (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 1) := by
      simp_rw [hpop_form]
      have h0 : Tendsto (fun t ↦ (indLearnThetaIter Φ c α
          (fun m ω' ↦ (Z_proc m ω').2.1) (fun m ω' ↦ (Z_proc m ω').2.2.1)
          (fun m ω' ↦ (Z_proc m ω').1) (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto 0).comp h2
      convert (h0.pow 2).add (tendsto_const_nhds (x := (1 : ℝ))) using 2; norm_num
    have heq := tendsto_nhds_unique h1 h2'; norm_num at heq
  have hsum_le : P_prob S_one + P_prob S_mone ≤ 1 := by
    calc P_prob S_one + P_prob S_mone
        = P_prob (S_one ∪ S_mone) := (measure_union hdisj hS_mone_meas).symm
      _ ≤ P_prob Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hs1 : P_prob S_one = 1 / 2 := by
    have hle : P_prob S_one ≤ 1 / 2 := by
      have h1 := ENNReal.add_halves 1
      have : P_prob S_one ≤ 1 - P_prob S_mone := ENNReal.le_sub_of_add_le_right
        (measure_ne_top P_prob S_mone) hsum_le
      exact this.trans (tsub_le_tsub_left hge2 1 |>.trans_eq (by
        rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 from
          (ENNReal.eq_sub_of_add_eq (by norm_num) h1).symm]))
    exact le_antisymm hle hge1
  have hs2 : P_prob S_mone = 1 / 2 := by
    have hle : P_prob S_mone ≤ 1 / 2 := by
      have h1 := ENNReal.add_halves 1
      have : P_prob S_mone ≤ 1 - P_prob S_one := ENNReal.le_sub_of_add_le_left
        (measure_ne_top P_prob S_one) hsum_le
      exact this.trans (tsub_le_tsub_left hge1 1 |>.trans_eq (by
        rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 from
          (ENNReal.eq_sub_of_add_eq (by norm_num) h1).symm]))
    exact le_antisymm hle hge2
  exact ⟨isProbabilityMeasure_ceInfPw, isProbabilityMeasure_ceInfP, isMarkovKernel_ceInfCoupled,
    isProb_ceInfStat, hinv_P, hx_pos, hexp, hP0_eq, hlam, ceInf_bottleneck_hit, ‹_›,
    hprob_c, hinv_c, hμ0_eq, htv_full, htv_ret, hno_doeb, htv_mf, hα_ae, hθStar_ex, hloss_ae,
    hs1, hs2, hnot_loss, hnot_it⟩

end LocalPMFFin3InfWitnesses

/-- **Counterexample to literal Section 2.2 Corollary 2.1 without Assumption 2.2
(`\label{exp_assmp}`)**: on `W = Fin 1`, `X = Fin 3`, `U = Fin 1`, `d = 1` with stationary
exploration measure `P = (1 / 2) δ_{μ₀} + (1 / 2) δ_{μ₁}` (`P_0 = trainedMeasureInf P 0 = P`),
the full coupled chain and its `(0, 0)`-watched return-time chain are both strictly stationary
(zero marginal TV distance, `L = 2, δ_hit = 1 / 2`), `minGramEigenvalue P_0 = 1 > 0`, and `α`
satisfies Robbins–Monro bounded variation a.s., yet Assumption 2.2 fails (`¬ IsDoeblinMinorized`
and `tvDist ((κ^t) μ₀) P = 1`), the unique `L^2(P_0)` minimizer is `θStar = 0` with optimal loss
`1`, and a.s. `sgdPopLoss` along `indLearnThetaIter` converges to `2 ≠ 1` while the iterates split
equally (`1 / 2` each) to `+1` and `-1`. -/
theorem corollary_sgd_inf_literal_counterexample :
    ∃ (mPMF : MeasurableSpace (PMF (Fin 3))),
      let _ := mPMF
      ∃ (P_w : Measure (Fin 1)) (_ : IsProbabilityMeasure P_w)
        (T : Fin 3 → Fin 1 → PMF (Fin 3) → PMF (Fin 3))
        (γ : Fin 1 → Fin 3 → PMF (Fin 1))
        (P : Measure (PMF (Fin 3))) (_ : IsProbabilityMeasure P)
        (_ : IsMarkovKernel (infExploreCoupledKernel mPMF P_w T γ))
        (Φ : Fin 3 → Fin 1 → PMF (Fin 3) → Fin 1 → ℝ)
        (c : Fin 3 → Fin 1 → PMF (Fin 3) → ℝ)
        (β : ℕ → ℝ) (μ₀_mf : PMF (Fin 3)),
        let P_0 := trainedMeasureInf P 0
        let Z_proc : ℕ → (ℕ → PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) →
            PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3) := fun t ω ↦ ω t
        let κ := infExploreCoupledKernel mPMF P_w T γ
        let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
        let P_prob := markovChainLaw πStat κ
        let A : Set (PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) :=
          {z | z.2.1 = 0 ∧ z.2.2.1 = 0}
        let hA : MeasurableSet A :=
          ((measurableSet_singleton (0 : Fin 3)).preimage measurable_snd.fst).inter
            ((measurableSet_singleton (0 : Fin 1)).preimage measurable_snd.snd.fst)
        let μ₀_A := πStat.restrict A + (returnKernel κ hA) ∘ₘ (πStat.restrict Aᶜ)
        let α : ℕ → Fin 3 → Fin 1 →
            (ℕ → PMF (Fin 3) × Fin 3 × Fin 1 × Fin 3 × PMF (Fin 3)) → ℝ :=
          fun t x' u' ω ↦ visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
        let kFeat : PMF (Fin 3) → EuclideanSpace ℝ (Fin 1) := fun μ ↦ WithLp.toLp 2 (Φ 0 0 μ)
        IsProbabilityMeasure πStat ∧
        (commonNoiseMfKernel mPMF T P_w γ).Invariant P ∧
        0 < ∫ ν, (ν 0).toReal ∂P ∧ 0 < ∫ w, (γ w 0 0).toReal ∂P_w ∧
        P_0 = P ∧ 0 < minGramEigenvalue P_0 (by decide : 0 < 1) (Φ 0 0) ∧
        (∀ z, ENNReal.ofReal (1 / 2 : ℝ) ≤ ((κ ^ 2) z) A) ∧
        IsMarkovKernel (returnKernel κ hA) ∧
        IsProbabilityMeasure (condProbMeasure πStat A) ∧
        (returnKernel κ hA).Invariant (condProbMeasure πStat A) ∧
        μ₀_A = condProbMeasure πStat A ∧
        (∀ t : ℕ, tvDist (P_prob.map (fun ω ↦ ω t)) πStat = 0) ∧
        (∀ (hret : IsMarkovKernel (returnKernel κ hA)) (k : ℕ),
          tvDist ((@markovChainLaw _ _ μ₀_A (returnKernel κ hA) hret).map (fun ω ↦ ω k))
            (condProbMeasure πStat A) = 0) ∧
        (¬ ∃ (ε : ℝ) (ν : Measure (PMF (Fin 3))),
          0 < ε ∧ IsDoeblinMinorized (commonNoiseMfKernel mPMF T P_w γ) ε ν) ∧
        (∀ t : ℕ, tvDist (((commonNoiseMfKernel mPMF T P_w γ) ^ t) μ₀_mf) P = 1) ∧
        (∀ᵐ ω ∂P_prob, (∀ t, 0 ≤ α t 0 0 ω) ∧ (∀ t, Z_proc t ω ∉ A → α t 0 0 ω = 0) ∧
          ¬ Summable (fun t ↦ α t 0 0 ω) ∧ Summable (fun t ↦ α t 0 0 ω ^ 2)) ∧
        (∃! θStar : EuclideanSpace ℝ (Fin 1),
          IsL2Minimizer P_0 (Φ 0 0) (c 0 0) θStar.ofLp ∧
            θStar = 0 ∧ sgdPopLoss kFeat (c 0 0) P_0 θStar = 1) ∧
        (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
          (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
            (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 2)) ∧
        P_prob {ω | Tendsto (fun t ↦ (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
          (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 1)} = 1 / 2 ∧
        P_prob {ω | Tendsto (fun t ↦ (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
          (fun _ _ ↦ 0) 0 0 t ω) 0) atTop (𝓝 (-1))} = 1 / 2 ∧
        ¬ (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ sgdPopLoss kFeat (c 0 0) P_0
          (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
            (fun _ _ ↦ 0) 0 0 t ω)) atTop (𝓝 1)) ∧
        ¬ (∀ᵐ ω ∂P_prob, Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1)
          (fun _ _ ↦ 0) 0 0 t ω) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1)))) := by
  let _ : MeasurableSpace (PMF (Fin 3)) := pmfFin3MeasurableSpace
  obtain ⟨hPw, hP, hκ, hπ, hinv, hx, hexp, hP0, hlam, hhit, hret, hprob_c, hinv_c, hμ0_eq,
    htv, htv_ret, hnoD, htvM, hα, hmin, hloss, hs1, hs2, hnl, hni⟩ :=
    corollary_sgd_inf_literal_counterexample_aux
  refine ⟨pmfFin3MeasurableSpace, ceInfPw, hPw, ceInfT, ceInfGamma, ceInfP, hP, hκ,
    fun _ _ _ _ ↦ 1, fun _ _ μ ↦ if (μ 1).toReal = 1 / 2 then 1 else -1,
    fun k ↦ 1 / (2 * ((k : ℝ) + 1)), ceInfMu0,
    hπ, hinv, hx, hexp, hP0, hlam, hhit, hret, hprob_c, hinv_c, hμ0_eq, htv, fun hret' k ↦ ?_,
    hnoD, htvM, hα, hmin, hloss, hs1, hs2, hnl, hni⟩
  simpa only [Subsingleton.elim hret' hret] using htv_ret k

end

end Papers.arxiv_2408_00991

end
