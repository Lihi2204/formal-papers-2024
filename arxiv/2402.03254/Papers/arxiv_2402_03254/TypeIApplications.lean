module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Papers.arxiv_2402_03254.Defs
public import Papers.arxiv_2402_03254.TypeIBounds

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Contraction
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering

/-!
# Type-I Applications: Data-Dependent Priors, Empirical MI, VC Bounds, and Thresholds

This module formalizes under standard Lean axioms the applications of the Type-I symmetric
conditional prior framework: data-dependent Type-I priors, product-prior decomposition into
empirical and population KL divergences, VC-dimension recovery via Sauer–Shelah covering, and
the continuous `[0, 1]` threshold-classifier witness separating Type-I bounds from empirical
mutual information.

## Main declarations

* `Papers.arxiv_2402_03254.condMutualInfoJ_le_integral_data_klDiv`,
  `Papers.arxiv_2402_03254.empiricalFeatureMeasure`,
  `Papers.arxiv_2402_03254.integral_klDiv_constPiPrior_eq_add`,
  `Papers.arxiv_2402_03254.empiricalFeatureModelMeasure`,
  `Papers.arxiv_2402_03254.empiricalPredMarginal`,
  `Papers.arxiv_2402_03254.empiricalFeaturePredMeasure`,
  `Papers.arxiv_2402_03254.lintegral_empirical_klDiv_eq_mul_mutualInfo`,
  `Papers.arxiv_2402_03254.mul_mutualInfo_empiricalFeaturePredMeasure_le`,
  `Papers.arxiv_2402_03254.lintegral_empirical_klDiv_const_alg_eq_mul_mutualInfo`:
  data-dependent Type-I prior bound, product-prior decomposition into empirical and population
  feature KL terms, and identification of the empirical term with $n \hat{I}(X; \hat{Y})$.
* `Papers.arxiv_2402_03254.measurableSet_mem_tupleTrace_of_countable`,
  `Papers.arxiv_2402_03254.condMutualInfoJ_le_vcDim_bound`,
  `Papers.arxiv_2402_03254.label_gen_bound_of_hasVCDimLe`,
  `Papers.arxiv_2402_03254.thresholdHypothesis`,
  `Papers.arxiv_2402_03254.thresholdPredKernel`,
  `Papers.arxiv_2402_03254.hasVCDimLe_range_thresholdHypothesis`,
  `Papers.arxiv_2402_03254.mutualInfo_thresholdDataMeasure_eq_binEntropy`,
  `Papers.arxiv_2402_03254.mutualInfo_thresholdDataMeasure`,
  `Papers.arxiv_2402_03254.label_gen_bound_thresholdPredKernel`: Sauer–Shelah VC-dimension
  specialization with trace-projection measurability and continuous `[0, 1]` threshold-classifier
  separation witness.

## Source correspondence

* `\label{eq:expLabelXY}` and `\label{eq:expLabelMI}` (with VC-dimension and `[0, 1]` threshold
  discussions in `main.tex`, lines 203–220): `condMutualInfoJ_le_integral_data_klDiv`,
  `integral_klDiv_constPiPrior_eq_add`, `lintegral_empirical_klDiv_eq_mul_mutualInfo`,
  `condMutualInfoJ_le_vcDim_bound`, `label_gen_bound_of_hasVCDimLe`,
  `hasVCDimLe_range_thresholdHypothesis`, `mutualInfo_thresholdDataMeasure_eq_binEntropy`,
  `mutualInfo_thresholdDataMeasure`, `label_gen_bound_thresholdPredKernel`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2402_03254

/-! ### 1. Data-Dependent Priors, Empirical Mutual Information, VC Dimension, and Thresholds -/

section DataPriorsAndVCDim
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]

private def z2nMeasureGivenY (μ : Measure (X × Fin K)) (y2n : Fin (2 * n) → Fin K) :
    Measure (Fin (2 * n) → X × Fin K) :=
  Measure.pi fun k : Fin (2 * n) ↦ (condFeatureGivenLabel μ (y2n k)).map (fun x ↦ (x, y2n k))

private instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ] (y2n : Fin (2 * n) → Fin K) :
    IsProbabilityMeasure (z2nMeasureGivenY μ y2n) := by
  dsimp [z2nMeasureGivenY]
  have : ∀ k : Fin (2 * n), IsProbabilityMeasure
      ((condFeatureGivenLabel μ (y2n k)).map (fun x ↦ (x, y2n k))) := fun k ↦
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  infer_instance

private lemma map_permuteVec_z2nMeasureGivenY (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (perm : Equiv.Perm (Fin (2 * n))) (y2n : Fin (2 * n) → Fin K) :
    (z2nMeasureGivenY μ y2n).map (permuteVec perm) =
      z2nMeasureGivenY μ (permuteVec perm y2n) := by
  have : ∀ k : Fin (2 * n), SigmaFinite
      ((condFeatureGivenLabel μ (y2n k)).map (fun x ↦ (x, y2n k))) := fun k ↦ by
    have : IsProbabilityMeasure ((condFeatureGivenLabel μ (y2n k)).map (fun x ↦ (x, y2n k))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    infer_instance
  rw [z2nMeasureGivenY, z2nMeasureGivenY]
  have hfn : (permuteVec perm fun k ↦
      (condFeatureGivenLabel μ (y2n k)).map (fun x ↦ (x, y2n k))) =
      fun k ↦ (condFeatureGivenLabel μ (permuteVec perm y2n k)).map
        (fun x ↦ (x, permuteVec perm y2n k)) := by
    ext k; simp [permuteVec_apply]
  exact (map_permuteVec_pi
    (fun k ↦ (condFeatureGivenLabel μ (y2n k)).map (fun x ↦ (x, y2n k))) perm).trans
    (by rw [hfn])

private lemma map_fst_sMeasureGivenY_local (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (y' : Fin n → Fin K) :
    (sMeasureGivenY μ y').map (fun s' i ↦ (s' i).1) = x'MeasureGivenY μ y' := by
  have : ∀ i : Fin n, SigmaFinite
      ((condFeatureGivenLabel μ (y' i)).map (fun x ↦ (x, y' i))) := fun i ↦ by
    have : IsProbabilityMeasure ((condFeatureGivenLabel μ (y' i)).map (fun x ↦ (x, y' i))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    infer_instance
  rw [x'MeasureGivenY_def]
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hE),
    show (fun s' : Fin n → X × Fin K ↦ fun i : Fin n ↦ (s' i).1) ⁻¹' Set.univ.pi E =
      Set.univ.pi (fun i ↦ Prod.fst ⁻¹' E i) by ext; simp,
    sMeasureGivenY_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurable_fst (hE i))]
  rfl

private lemma bind_labelVecMeasure_sMeasureGivenY_local (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] :
    (labelVecMeasure μ n).bind (sMeasureGivenY μ) = sampleMeasure μ n := by
  classical
  have hsum_pair : ∀ {E : Set (X × Fin K)}, MeasurableSet E →
      ∑ y : Fin K, ((condFeatureGivenLabel μ y).map (fun x ↦ (x, y))) E * labelMarginal μ {y} =
        μ E := fun {E} hE ↦ by
    have hterm : ∀ y : Fin K,
        ((condFeatureGivenLabel μ y).map (fun x ↦ (x, y))) E * labelMarginal μ {y} =
          μ ((Set.univ ×ˢ {y}) ∩ E) := fun y ↦ by
      have hmarg : labelMarginal μ {y} = μ (Set.univ ×ˢ {y}) := by
        rw [labelMarginal_def, Measure.map_apply measurable_snd (measurableSet_singleton y)]
        congr 1; ext ⟨x, y'⟩; simp
      have hpair : Measurable (fun x : X ↦ (x, y)) := by fun_prop
      rw [hmarg, Measure.map_apply hpair hE, condFeatureGivenLabel_def]; split_ifs with hy
      · have hpre : Prod.fst ⁻¹' ((fun x : X ↦ (x, y)) ⁻¹' E) ∩ (Set.univ ×ˢ {y}) =
            (Set.univ ×ˢ {y}) ∩ E := by
          ext ⟨x, y'⟩
          simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
        rw [Measure.map_apply measurable_fst (hpair hE),
          ProbabilityTheory.cond_apply (MeasurableSet.univ.prod (measurableSet_singleton y)),
          Set.inter_comm (Set.univ ×ˢ {y}), hpre, mul_comm, ← mul_assoc,
          ENNReal.mul_inv_cancel hy (measure_ne_top μ _), one_mul]
      · push Not at hy
        rw [hy, mul_zero, le_antisymm ((measure_mono Set.inter_subset_left).trans hy.le) zero_le]
    simp_rw [hterm]
    rw [← measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ Disjoint.mono Set.inter_subset_left
        Set.inter_subset_left (Set.disjoint_left.mpr fun ⟨_, y⟩ hy₁ hy₂ ↦
          hne (by simpa using hy₁.2.symm.trans hy₂.2)))
      (fun y _ ↦ (MeasurableSet.univ.prod (measurableSet_singleton y)).inter hE)]
    congr 1; ext ⟨x, y⟩; simp
  have hsf : ∀ (y : Fin n → Fin K) (i : Fin n),
      SigmaFinite ((condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))) := fun y i ↦ by
    have : IsProbabilityMeasure ((condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    infer_instance
  rw [sampleMeasure_def]; refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hE) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  have hval : ∀ y : Fin n → Fin K, sMeasureGivenY μ y (Set.univ.pi E) * labelVecMeasure μ n {y} =
      ∏ i : Fin n, (((condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))) (E i) *
        labelMarginal μ {y i}) := fun y ↦ by
    have := hsf y
    rw [sMeasureGivenY_def, Measure.pi_pi, labelVecMeasure_def,
      show ({y} : Set (Fin n → Fin K)) = Set.univ.pi (fun i ↦ {y i}) by ext; simp [funext_iff],
      Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp_rw [hval]
  rw [← Fintype.prod_sum (fun i c ↦ ((condFeatureGivenLabel μ c).map (fun x ↦ (x, c))) (E i) *
    labelMarginal μ {c})]
  exact Finset.prod_congr rfl fun i _ ↦ hsum_pair (hE i)

private lemma bind_labelVecMeasure_condGhost_eq (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg] :
    (labelVecMeasure μ (2 * n)).bind (fun y2n ↦
      (sMeasureGivenY μ (secondHalf y2n)).prod ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)) =
      ghostTrainModelMeasure μ alg := by
  have hb1 := bind_labelVecMeasure_sMeasureGivenY_local (n := n) μ
  have hb2 : (labelVecMeasure μ n).bind (fun y ↦ sMeasureGivenY μ y ⊗ₘ alg) =
      trainModelMeasure μ alg := by
    refine Measure.ext fun E hE ↦ ?_
    have hm_s : Measurable (sMeasureGivenY μ : (Fin n → Fin K) → Measure (Fin n → X × Fin K)) :=
      measurable_of_countable _
    have : SFinite ((labelVecMeasure μ n).bind (sMeasureGivenY μ)) := by
      rw [hb1]; infer_instance
    rw [trainModelMeasure_def, ← hb1, Measure.compProd_apply hE,
      Measure.lintegral_bind hm_s.aemeasurable (alg.measurable_kernel_prodMk_left hE).aemeasurable,
      Measure.bind_apply hE (measurable_of_countable _).aemeasurable]
    exact (lintegral_congr fun _ ↦ (Measure.compProd_apply hE).symm).symm
  have hprod : ((labelVecMeasure μ n).prod (labelVecMeasure μ n)).bind
      (fun yy' : (Fin n → Fin K) × (Fin n → Fin K) ↦
        (sMeasureGivenY μ yy'.2).prod ((sMeasureGivenY μ yy'.1) ⊗ₘ alg)) =
      ghostTrainModelMeasure μ alg := by
    rw [ghostTrainModelMeasure_def]
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    have hA_eq : sampleMeasure μ n A =
        ((labelVecMeasure μ n).bind (sMeasureGivenY μ)) A := congrArg (· A) hb1.symm
    have hB_eq : trainModelMeasure μ alg B =
        ((labelVecMeasure μ n).bind (fun y ↦ sMeasureGivenY μ y ⊗ₘ alg)) B :=
      congrArg (· B) hb2.symm
    rw [hA_eq, hB_eq, Measure.bind_apply (hA.prod hB) (measurable_of_countable _).aemeasurable,
      Measure.bind_apply hA (measurable_of_countable _).aemeasurable,
      Measure.bind_apply hB (measurable_of_countable _).aemeasurable,
      lintegral_fintype, lintegral_fintype, lintegral_fintype]
    simp_rw [Measure.prod_prod]
    rw [Fintype.sum_prod_type]
    have hswap : ∀ p : (Fin n → Fin K) × (Fin n → Fin K),
        (labelVecMeasure μ n).prod (labelVecMeasure μ n) {p} =
          labelVecMeasure μ n {p.1} * labelVecMeasure μ n {p.2} := fun p ↦ by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp_rw [hswap]
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have h2n : ((labelVecMeasure μ n).prod (labelVecMeasure μ n)).map
      (fun p ↦ concatVec p.1 p.2) = labelVecMeasure μ (2 * n) := by
    rw [labelVecMeasure_def, labelVecMeasure_def, map_concatVec_prod_pi]
  rw [← hprod, ← h2n, Measure.bind_map (by fun_prop) (measurable_of_countable _).aemeasurable]
  congr 1; ext ⟨y, y'⟩
  dsimp only; rw [firstHalf_concatVec, secondHalf_concatVec]

/-- Any data-dependent Type-I symmetric Markov conditional prior `Q₁` yields an upper bound on
`condMutualInfoJ` via its expected relative entropy against `predVecKernel pred`. -/
theorem condMutualInfoJ_le_integral_data_klDiv (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q₁ : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q₁]
    (hQ₁ : IsTypeISymmetric Q₁) :
    condMutualInfoJ μ alg pred ≤
      ∫⁻ p, klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q₁ (concatVec p.2.1 p.1)) ∂(ghostTrainModelMeasure μ alg) := by
  let Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K) :=
    ⟨fun y2n ↦ Q₁ ∘ₘ z2nMeasureGivenY μ y2n, measurable_of_countable _⟩
  have : IsMarkovKernel Q := ⟨fun y2n ↦ by
    change IsProbabilityMeasure (Q₁ ∘ₘ z2nMeasureGivenY μ y2n); infer_instance⟩
  have hQ_sym : IsTypeISymmetric Q := by
    rw [isTypeISymmetric_def]
    intro perm hperm y2n
    ext s hs
    have hQ_y : Q y2n = Q₁ ∘ₘ z2nMeasureGivenY μ y2n := rfl
    have hQ_py : Q (permuteVec perm y2n) = Q₁ ∘ₘ z2nMeasureGivenY μ (permuteVec perm y2n) := rfl
    rw [Measure.map_apply (measurable_permuteVec perm) hs, hQ_y, hQ_py,
      Measure.bind_apply (measurable_permuteVec perm hs) Q₁.measurable.aemeasurable,
      Measure.bind_apply hs Q₁.measurable.aemeasurable]
    have hstep : ∀ z : Fin (2 * n) → X × Fin K,
        Q₁ z (permuteVec perm ⁻¹' s) = Q₁ (permuteVec perm z) s := fun z ↦ by
      rw [← Measure.map_apply (measurable_permuteVec perm) hs,
        (isTypeISymmetric_def Q₁).mp hQ₁ perm hperm z]
    simp_rw [hstep]
    rw [← map_permuteVec_z2nMeasureGivenY μ perm y2n,
      lintegral_map (Q₁.measurable_coe hs) (measurable_permuteVec perm)]
  let κP : Kernel ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) (Fin (2 * n) → Fin K) :=
    (predVecKernel pred).comap
      (fun p ↦ (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2)) (by fun_prop)
  let κQ : Kernel ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) (Fin (2 * n) → Fin K) :=
    Q₁.comap (fun p ↦ concatVec p.2.1 p.1) (by fun_prop)
  have : IsMarkovKernel κP := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  have : IsMarkovKernel κQ := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  have hpt : ∀ y2n : Fin (2 * n) → Fin K,
      klDiv (condPredKernel μ alg pred y2n) (Q y2n) ≤
        ∫⁻ p, klDiv (κP p) (κQ p)
          ∂((sMeasureGivenY μ (secondHalf y2n)).prod ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)) :=
    fun y2n ↦ by
      let M := (sMeasureGivenY μ (secondHalf y2n)).prod ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)
      have hP_eq : condPredKernel μ alg pred y2n = κP ∘ₘ M := by
        let fM : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) →
            (Fin n → X) × ((Fin n → X × Fin K) × W) :=
          Prod.map (fun s' : Fin n → X × Fin K ↦ fun i ↦ (s' i).1) id
        let gP : (Fin n → X) × ((Fin n → X × Fin K) × W) → (Fin (2 * n) → X) × W :=
          fun q ↦ (concatVec (fun i ↦ (q.2.1 i).1) q.1, q.2.2)
        have hfM : Measurable fM := by fun_prop
        have hgP : Measurable gP := by fun_prop
        let κPg : Kernel ((Fin n → X) × ((Fin n → X × Fin K) × W)) (Fin (2 * n) → Fin K) :=
          (predVecKernel pred).comap gP hgP
        have hmapM : M.map fM =
            (x'MeasureGivenY μ (secondHalf y2n)).prod
              ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg) := by
          dsimp [M, fM]
          rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
            map_fst_sMeasureGivenY_local]
        ext s hs
        rw [condPredKernel_apply]
        change (κPg ∘ₘ ((x'MeasureGivenY μ (secondHalf y2n)).prod
          ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg))) s = (κP ∘ₘ M) s
        rw [← hmapM, Measure.bind_apply hs κPg.measurable.aemeasurable,
          Measure.bind_apply hs κP.measurable.aemeasurable]
        exact lintegral_map (κPg.measurable_coe hs) hfM
      have hQ_eq : Q y2n = κQ ∘ₘ M := by
        have hmapZ : M.map (fun p ↦ concatVec p.2.1 p.1) = z2nMeasureGivenY μ y2n := by
          have h1 : M.map (fun p ↦ (p.2.1, p.1)) =
              (sMeasureGivenY μ (firstHalf y2n)).prod (sMeasureGivenY μ (secondHalf y2n)) := by
            dsimp [M]
            change ((sMeasureGivenY μ (secondHalf y2n)).prod
              ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg)).map
              (Prod.swap ∘ Prod.map id Prod.fst) = _
            rw [← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
              ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
              ← Measure.fst, Measure.fst_compProd, Measure.prod_swap]
          have hcat : ((sMeasureGivenY μ (firstHalf y2n)).prod
              (sMeasureGivenY μ (secondHalf y2n))).map (fun q ↦ concatVec q.1 q.2) =
              z2nMeasureGivenY μ y2n := by
            have hsf : ∀ (y : Fin n → Fin K) (i : Fin n), SigmaFinite
                ((condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))) := fun y i ↦ by
              have : IsProbabilityMeasure
                  ((condFeatureGivenLabel μ (y i)).map (fun x ↦ (x, y i))) :=
                ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
                  measure_univ]⟩
              infer_instance
            have := hsf (firstHalf y2n)
            have := hsf (secondHalf y2n)
            rw [sMeasureGivenY_def, sMeasureGivenY_def, map_concatVec_pi_prod_pi]
            dsimp [z2nMeasureGivenY]; congr 1; ext k
            rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
          rw [show (fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦ concatVec p.2.1 p.1) =
            (fun q ↦ concatVec q.1 q.2) ∘ (fun p ↦ (p.2.1, p.1)) from rfl,
            ← Measure.map_map measurable_concatVec (by fun_prop), h1, hcat]
        ext s hs
        change (Q₁ ∘ₘ z2nMeasureGivenY μ y2n) s = (κQ ∘ₘ M) s
        rw [← hmapZ, Measure.bind_apply hs Q₁.measurable.aemeasurable,
          Measure.bind_apply hs κQ.measurable.aemeasurable,
          lintegral_map (Q₁.measurable_coe hs) (by fun_prop)]
        rfl
      rw [hP_eq, hQ_eq]
      exact klDiv_comp_same_le_lintegral
  calc condMutualInfoJ μ alg pred
      ≤ expectedLabelKL μ alg pred Q :=
        condMutualInfoJ_le_expectedLabelKL_of_isTypeISymmetric μ alg pred Q hQ_sym
    _ = ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n)) := by
        rw [expectedLabelKL_def]
    _ ≤ ∫⁻ y2n, (∫⁻ p, klDiv (κP p) (κQ p)
          ∂((sMeasureGivenY μ (secondHalf y2n)).prod
            ((sMeasureGivenY μ (firstHalf y2n)) ⊗ₘ alg))) ∂(labelVecMeasure μ (2 * n)) :=
        lintegral_mono hpt
    _ = ∫⁻ p, klDiv (κP p) (κQ p) ∂(ghostTrainModelMeasure μ alg) := by
        rw [← bind_labelVecMeasure_condGhost_eq μ alg,
          Measure.lintegral_bind (measurable_of_countable _).aemeasurable
            (Kernel.measurable_klDiv κP κQ).aemeasurable]

/-- Empirical feature distribution $\hat{\mu}_{X \mid s} = \frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ of
an `n`-sample `s : Fin n → X × Fin K`. -/
def empiricalFeatureMeasure (s : Fin n → X × Fin K) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (s i).1

theorem empiricalFeatureMeasure_def (s : Fin n → X × Fin K) :
    empiricalFeatureMeasure s = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (s i).1 := by rfl

@[simp, grind =]
theorem empiricalFeatureMeasure_apply (s : Fin n → X × Fin K) {A : Set X} (hA : MeasurableSet A) :
    empiricalFeatureMeasure s A =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s i).1 := by
  rw [empiricalFeatureMeasure_def, smul_apply, sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Measure.dirac_apply' _ hA

/-- Exact product-prior decomposition of the conditional KL divergence against `constPiPrior`: for
`0 < n` and any reference distribution `Q₀` on `Fin K`, the `2n`-coordinate relative entropy splits
into `n` times the empirical-feature KL term plus `n` times the population-feature KL term. -/
theorem integral_klDiv_constPiPrior_eq_add (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (Q₀ : Measure (Fin K)) [IsProbabilityMeasure Q₀] :
    (∫⁻ p, klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (constPiPrior n (X × Fin K) Q₀ (concatVec p.2.1 p.1)) ∂(ghostTrainModelMeasure μ alg)) =
      (n : ℝ≥0∞) * (∫⁻ sw, (∫⁻ x, klDiv (pred (x, sw.2)) Q₀ ∂(empiricalFeatureMeasure sw.1))
          ∂(trainModelMeasure μ alg)) +
        (n : ℝ≥0∞) * ∫⁻ xw, klDiv (pred xw) Q₀
          ∂((featureMarginal μ).prod (trainModelMeasure μ alg).snd) := by
  have hm_kl : Measurable fun xw : X × W ↦ klDiv (pred xw) Q₀ :=
    Kernel.measurable_klDiv pred (Kernel.const (X × W) Q₀)
  have hpt : ∀ p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W),
      klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
          (constPiPrior n (X × Fin K) Q₀ (concatVec p.2.1 p.1)) =
        (∑ i : Fin n, klDiv (pred ((p.2.1 i).1, p.2.2)) Q₀) +
          ∑ i : Fin n, klDiv (pred ((p.1 i).1, p.2.2)) Q₀ := fun p ↦ by
    rw [predVecKernel_apply, constPiPrior_apply, klDiv_pi_eq_sum]
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      { toFun := Sum.elim (idx₁ n) (idx₂ n)
        invFun := fun k ↦ if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
        left_inv := fun x ↦ by
          rcases x with i | i <;> dsimp <;> split_ifs with h
          · simp
          · simp at h
          · simp at h
          · congr 1; exact Fin.ext (by simp)
        right_inv := fun k ↦ by
          dsimp; split_ifs with h
          · exact Fin.ext (by simp)
          · exact Fin.ext (by simp; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [e]
  simp_rw [hpt]
  have hm1 : Measurable fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦
      ∑ i : Fin n, klDiv (pred ((p.2.1 i).1, p.2.2)) Q₀ :=
    Finset.measurable_sum _ fun i _ ↦ hm_kl.comp (by fun_prop)
  rw [lintegral_add_left hm1]
  congr 1
  · rw [ghostTrainModelMeasure_def, lintegral_prod _ hm1.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hemp : ∀ sw : (Fin n → X × Fin K) × W,
        (∫⁻ x, klDiv (pred (x, sw.2)) Q₀ ∂(empiricalFeatureMeasure sw.1)) =
          (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, klDiv (pred ((sw.1 i).1, sw.2)) Q₀ := fun sw ↦ by
      rw [empiricalFeatureMeasure_def, lintegral_smul_measure, smul_eq_mul,
        lintegral_finsetSum_measure]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact lintegral_dirac' _ (hm_kl.comp (measurable_id.prodMk measurable_const))
    simp_rw [hemp]
    have hm_sum : Measurable fun sw : (Fin n → X × Fin K) × W ↦
        ∑ i : Fin n, klDiv (pred ((sw.1 i).1, sw.2)) Q₀ :=
      Finset.measurable_sum _ fun i _ ↦ hm_kl.comp (by fun_prop)
    rw [show (fun sw : (Fin n → X × Fin K) × W ↦
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, klDiv (pred ((sw.1 i).1, sw.2)) Q₀) =
        fun sw : (Fin n → X × Fin K) × W ↦
          (n : ℝ≥0∞)⁻¹ * (fun sw ↦ ∑ i : Fin n, klDiv (pred ((sw.1 i).1, sw.2)) Q₀) sw from rfl,
      lintegral_const_mul _ hm_sum, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n), one_mul]
  · have hm_sum2 : ∀ i : Fin n, Measurable fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦
        klDiv (pred ((p.1 i).1, p.2.2)) Q₀ := fun i ↦ hm_kl.comp (by fun_prop)
    rw [lintegral_finsetSum _ fun i _ ↦ hm_sum2 i]
    have hcoord : ∀ i : Fin n,
        (∫⁻ p, klDiv (pred ((p.1 i).1, p.2.2)) Q₀ ∂(ghostTrainModelMeasure μ alg)) =
          ∫⁻ xw, klDiv (pred xw) Q₀
            ∂((featureMarginal μ).prod (trainModelMeasure μ alg).snd) := fun i ↦ by
      have hmap : (ghostTrainModelMeasure μ alg).map (fun p ↦ ((p.1 i).1, p.2.2)) =
          (featureMarginal μ).prod (trainModelMeasure μ alg).snd := by
        rw [ghostTrainModelMeasure_def,
          show (fun p : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) ↦ ((p.1 i).1, p.2.2)) =
            Prod.map (fun s' : Fin n → X × Fin K ↦ (s' i).1) Prod.snd from rfl,
          ← Measure.map_prod_map _ _ (by fun_prop) measurable_snd, ← Measure.snd]
        congr 1
        rw [sampleMeasure_def, featureMarginal_def,
          show (fun s' : Fin n → X × Fin K ↦ (s' i).1) = Prod.fst ∘ Function.eval i from rfl,
          ← Measure.map_map measurable_fst (measurable_pi_apply i),
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq]
      rw [← hmap, lintegral_map hm_kl (by fun_prop)]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Joint law of `(X, W)` where `(S, W) ~ trainModelMeasure μ alg` and
`X ~ empiricalFeatureMeasure S`. -/
def empiricalFeatureModelMeasure (μ : Measure (X × Fin K))
    (alg : Kernel (Fin n → X × Fin K) W) : Measure (X × W) :=
  (trainModelMeasure μ alg).bind fun sw ↦ (empiricalFeatureMeasure sw.1).map fun x ↦ (x, sw.2)

theorem empiricalFeatureModelMeasure_def (μ : Measure (X × Fin K))
    (alg : Kernel (Fin n → X × Fin K) W) :
    empiricalFeatureModelMeasure μ alg = (trainModelMeasure μ alg).bind
      fun sw ↦ (empiricalFeatureMeasure sw.1).map fun x ↦ (x, sw.2) := by rfl

private lemma measurable_empiricalFeatureModelKernel :
    Measurable fun sw : (Fin n → X × Fin K) × W ↦
      (empiricalFeatureMeasure sw.1).map fun x ↦ (x, sw.2) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq : (fun sw : (Fin n → X × Fin K) × W ↦
      ((empiricalFeatureMeasure sw.1).map (fun x ↦ (x, sw.2))) S) =
      fun sw ↦ (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((sw.1 i).1, sw.2) := by
    ext sw
    rw [Measure.map_apply (by fun_prop) hS, empiricalFeatureMeasure_def, smul_apply, sum_apply,
      smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ (hS.preimage (by fun_prop))]
    rfl
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (measurable_const.indicator hS).comp (by fun_prop))

private lemma isProbabilityMeasure_empiricalFeatureModelMeasure (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (hn : 0 < n) : IsProbabilityMeasure (empiricalFeatureModelMeasure μ alg) := by
  refine ⟨?_⟩
  rw [empiricalFeatureModelMeasure_def,
    Measure.bind_apply MeasurableSet.univ measurable_empiricalFeatureModelKernel.aemeasurable]
  have h1 : ∀ sw : (Fin n → X × Fin K) × W,
      ((empiricalFeatureMeasure sw.1).map (fun x ↦ (x, sw.2))) Set.univ = 1 := fun sw ↦ by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      empiricalFeatureMeasure_def, smul_apply, sum_apply, smul_eq_mul]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]
  simp [h1]

/-- Empirical marginal distribution of $\hat{Y}$ induced by `empiricalFeatureModelMeasure μ alg` and
`pred`. -/
def empiricalPredMarginal (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) : Measure (Fin K) :=
  (empiricalFeatureModelMeasure μ alg ⊗ₘ pred).snd

theorem empiricalPredMarginal_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) :
    empiricalPredMarginal μ alg pred = (empiricalFeatureModelMeasure μ alg ⊗ₘ pred).snd := by rfl

/-- Empirical `(X, \hat{Y})` joint distribution obtained by marginalizing `W` out of
`empiricalFeatureModelMeasure μ alg ⊗ₘ pred`. -/
def empiricalFeaturePredMeasure (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) : Measure (X × Fin K) :=
  (empiricalFeatureModelMeasure μ alg ⊗ₘ pred).map (Prod.map Prod.fst id)

theorem empiricalFeaturePredMeasure_def (μ : Measure (X × Fin K))
    (alg : Kernel (Fin n → X × Fin K) W) (pred : Kernel (X × W) (Fin K)) :
    empiricalFeaturePredMeasure μ alg pred =
      (empiricalFeatureModelMeasure μ alg ⊗ₘ pred).map (Prod.map Prod.fst id) := by rfl

/-- Choosing `Q₀ = empiricalPredMarginal μ alg pred` identifies the first summand of
`integral_klDiv_constPiPrior_eq_add` with `n` times `mutualInfo` of the empirical
`((X, W), \hat{Y})` joint law. -/
theorem lintegral_empirical_klDiv_eq_mul_mutualInfo (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    (n : ℝ≥0∞) * (∫⁻ sw, (∫⁻ x, klDiv (pred (x, sw.2)) (empiricalPredMarginal μ alg pred)
        ∂(empiricalFeatureMeasure sw.1)) ∂(trainModelMeasure μ alg)) =
      (n : ℝ≥0∞) * mutualInfo (empiricalFeatureModelMeasure μ alg ⊗ₘ pred) := by
  let _ : IsProbabilityMeasure (empiricalFeatureModelMeasure μ alg) :=
    isProbabilityMeasure_empiricalFeatureModelMeasure μ alg hn
  let _ : IsProbabilityMeasure (empiricalPredMarginal μ alg pred) := by
    rw [empiricalPredMarginal_def]; infer_instance
  congr 1
  have hm_kl : Measurable fun xw : X × W ↦ klDiv (pred xw) (empiricalPredMarginal μ alg pred) :=
    Kernel.measurable_klDiv pred (Kernel.const (X × W) (empiricalPredMarginal μ alg pred))
  rw [mutualInfo_def, Measure.fst_compProd, ← empiricalPredMarginal_def,
    show (empiricalFeatureModelMeasure μ alg).prod (empiricalPredMarginal μ alg pred) =
      empiricalFeatureModelMeasure μ alg ⊗ₘ Kernel.const (X × W) (empiricalPredMarginal μ alg pred)
      from Measure.compProd_const.symm,
    TauCeti.klDiv_compProd_right]
  simp only [Kernel.const_apply]
  rw [empiricalFeatureModelMeasure_def,
    Measure.lintegral_bind measurable_empiricalFeatureModelKernel.aemeasurable hm_kl.aemeasurable]
  refine lintegral_congr fun sw ↦ ?_
  rw [lintegral_map hm_kl (by fun_prop)]

/-- Data-processing lower bound relating the empirical `(X, \hat{Y})` mutual information to the
first summand of `integral_klDiv_constPiPrior_eq_add` at `Q₀ = empiricalPredMarginal μ alg pred`. -/
theorem mul_mutualInfo_empiricalFeaturePredMeasure_le (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    (n : ℝ≥0∞) * mutualInfo (empiricalFeaturePredMeasure μ alg pred) ≤
      (n : ℝ≥0∞) * ∫⁻ sw, (∫⁻ x, klDiv (pred (x, sw.2)) (empiricalPredMarginal μ alg pred)
        ∂(empiricalFeatureMeasure sw.1)) ∂(trainModelMeasure μ alg) := by
  let _ : IsProbabilityMeasure (empiricalFeatureModelMeasure μ alg) :=
    isProbabilityMeasure_empiricalFeatureModelMeasure μ alg hn
  rw [lintegral_empirical_klDiv_eq_mul_mutualInfo μ alg pred hn, empiricalFeaturePredMeasure_def]
  exact mul_le_mul_right (mutualInfo_map_prodMap_le _ measurable_fst measurable_id) _

/-- For a fixed deterministic model `alg = Kernel.const _ (Measure.dirac w₀)`, the first summand
of `integral_klDiv_constPiPrior_eq_add` at `Q₀ = empiricalPredMarginal μ alg pred` equals `n`
times `mutualInfo (empiricalFeaturePredMeasure μ alg pred)`. -/
theorem lintegral_empirical_klDiv_const_alg_eq_mul_mutualInfo (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (w₀ : W) (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (hn : 0 < n) :
    let alg := Kernel.const (Fin n → X × Fin K) (Measure.dirac w₀)
    (n : ℝ≥0∞) * (∫⁻ sw, (∫⁻ x, klDiv (pred (x, sw.2)) (empiricalPredMarginal μ alg pred)
        ∂(empiricalFeatureMeasure sw.1)) ∂(trainModelMeasure μ alg)) =
      (n : ℝ≥0∞) * mutualInfo (empiricalFeaturePredMeasure μ alg pred) := by
  intro alg
  let _ : IsProbabilityMeasure (empiricalFeatureModelMeasure μ alg) :=
    isProbabilityMeasure_empiricalFeatureModelMeasure μ alg hn
  let _ : IsProbabilityMeasure (empiricalFeaturePredMeasure μ alg pred) := ⟨by
    rw [empiricalFeaturePredMeasure_def,
      Measure.map_apply (measurable_fst.prodMap measurable_id) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  refine le_antisymm ?_ (mul_mutualInfo_empiricalFeaturePredMeasure_le μ alg pred hn)
  rw [lintegral_empirical_klDiv_eq_mul_mutualInfo μ alg pred hn]
  refine mul_le_mul_right ?_ _
  have hrec : (empiricalFeaturePredMeasure μ alg pred).map
      (Prod.map (fun x : X ↦ (x, w₀)) id) = empiricalFeatureModelMeasure μ alg ⊗ₘ pred := by
    rw [empiricalFeaturePredMeasure_def,
      Measure.map_map (by fun_prop) (measurable_fst.prodMap measurable_id)]
    have hsupp : empiricalFeatureModelMeasure μ alg =
        ((sampleMeasure μ n).bind empiricalFeatureMeasure).map (fun x ↦ (x, w₀)) := by
      have htm : trainModelMeasure μ alg = (sampleMeasure μ n).map (fun s ↦ (s, w₀)) := by
        ext S hS
        rw [trainModelMeasure_def, Measure.compProd_apply hS, Measure.map_apply (by fun_prop) hS]
        have hpt_s : ∀ s : Fin n → X × Fin K,
            (alg s) (Prod.mk s ⁻¹' S) = ((fun s ↦ (s, w₀)) ⁻¹' S).indicator (fun _ ↦ 1) s :=
          fun s ↦ by
            have hs' : MeasurableSet (Prod.mk s ⁻¹' S) := measurable_prodMk_left hS
            change (Kernel.const (Fin n → X × Fin K) (Measure.dirac w₀) s) (Prod.mk s ⁻¹' S) = _
            rw [Kernel.const_apply, Measure.dirac_apply' w₀ hs']
            rfl
        simp_rw [hpt_s]
        rw [lintegral_indicator (hS.preimage (by fun_prop)), lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      have hm_emp : Measurable (empiricalFeatureMeasure : (Fin n → X × Fin K) → Measure X) := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        rw [show (fun s : Fin n → X × Fin K ↦ empiricalFeatureMeasure s A) =
            fun s ↦ (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s i).1 by
          ext s; rw [empiricalFeatureMeasure_def, smul_apply, sum_apply, smul_eq_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Measure.dirac_apply' _ hA]
        exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (measurable_const.indicator hA).comp (by fun_prop))
      rw [empiricalFeatureModelMeasure_def, htm,
        Measure.bind_map (by fun_prop) measurable_empiricalFeatureModelKernel.aemeasurable,
        Measure.map_bind hm_emp.aemeasurable (by fun_prop)]
    ext S hS
    have hm1 : Measurable (Prod.map (fun x : X ↦ (x, w₀)) (id : Fin K → Fin K) ∘
        Prod.map (Prod.fst : X × W → X) (id : Fin K → Fin K)) :=
      ((measurable_id.prodMk measurable_const).prodMap measurable_id).comp
        (measurable_fst.prodMap measurable_id)
    rw [Measure.map_apply hm1 hS, Measure.compProd_apply (hS.preimage hm1),
      Measure.compProd_apply hS, hsupp,
      lintegral_map (pred.measurable_kernel_prodMk_left (hS.preimage hm1)) (by fun_prop),
      lintegral_map (pred.measurable_kernel_prodMk_left hS) (by fun_prop)]
    rfl
  calc mutualInfo (empiricalFeatureModelMeasure μ alg ⊗ₘ pred)
      = mutualInfo ((empiricalFeaturePredMeasure μ alg pred).map
          (Prod.map (fun x : X ↦ (x, w₀)) id)) := by rw [hrec]
    _ ≤ mutualInfo (empiricalFeaturePredMeasure μ alg pred) :=
        mutualInfo_map_prodMap_le _ (measurable_id.prodMk measurable_const) measurable_id

private lemma pi_dirac_eq {m : ℕ} {α : Type*} [MeasurableSpace α] (u : Fin m → α) :
    (Measure.pi fun k : Fin m ↦ Measure.dirac (u k)) = Measure.dirac u := by
  refine Measure.pi_eq fun E hE ↦ ?_
  rw [Measure.dirac_apply' u (MeasurableSet.univ_pi hE)]
  by_cases hu : ∀ k : Fin m, u k ∈ E k
  · have hmem : u ∈ Set.univ.pi E := fun k _ ↦ hu k
    have h1 : ∀ k : Fin m, Measure.dirac (u k) (E k) = 1 := fun k ↦ by
      rw [Measure.dirac_apply' _ (hE k), Set.indicator_of_mem (hu k), Pi.one_apply]
    simp [Set.indicator_of_mem hmem, h1]
  · push Not at hu; rcases hu with ⟨k₀, hk₀⟩
    have hnot : u ∉ Set.univ.pi E := fun h ↦ hk₀ (h k₀ (Set.mem_univ k₀))
    rw [Set.indicator_of_notMem hnot]
    have hz : Measure.dirac (u k₀) (E k₀) = 0 := by
      rw [Measure.dirac_apply' _ (hE k₀), Set.indicator_of_notMem hk₀]
    exact (Finset.prod_eq_zero (Finset.mem_univ k₀) hz).symm

private lemma condMutualInfoJ_le_of_measurable_vc_cover
    (μ : Measure (X × Fin 2)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin 2) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin 2)) [IsMarkovKernel pred]
    (h : W → X → Fin 2) (hdet : ∀ x w, pred (x, w) = Measure.dirac (h w x))
    (suppSet : (Fin (2 * n) → X × Fin 2) → Finset (Fin (2 * n) → Fin 2))
    (hmeas_supp : ∀ f, MeasurableSet {z2n : Fin (2 * n) → X × Fin 2 | f ∈ suppSet z2n})
    (hne : ∀ z2n, (suppSet z2n).Nonempty)
    (hsym_supp : ∀ (perm : Equiv.Perm (Fin (2 * n))) (z2n f),
      f ∈ suppSet z2n ↔ permuteVec perm f ∈ suppSet (permuteVec perm z2n))
    (hcov : ∀ z2n w, (fun k : Fin (2 * n) ↦ h w (z2n k).1) ∈ suppSet z2n)
    {B : ℝ}
    (hcard : ∀ z2n, ((suppSet z2n).card : ℝ) ≤ Real.exp B) :
    condMutualInfoJ μ alg pred ≤ ENNReal.ofReal B := by
  classical
  let Q₁_fun : (Fin (2 * n) → X × Fin 2) → Measure (Fin (2 * n) → Fin 2) :=
    fun z2n ↦ uniformMixture (suppSet z2n) Measure.dirac
  have hQ₁_meas : Measurable Q₁_fun := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun z2n : Fin (2 * n) → X × Fin 2 ↦ Q₁_fun z2n S) =
        fun z2n ↦ ((suppSet z2n).card : ℝ≥0∞)⁻¹ * ∑ f : Fin (2 * n) → Fin 2,
          if f ∈ suppSet z2n then (Measure.dirac f S) else 0 := by
      ext z2n
      rw [show Q₁_fun z2n = uniformMixture (suppSet z2n) Measure.dirac from rfl,
        uniformMixture_apply, ← Finset.sum_filter (p := fun f ↦ f ∈ suppSet z2n)]
      congr 1; simp
    rw [heq]
    have hcard_meas : Measurable fun z2n : Fin (2 * n) → X × Fin 2 ↦
        ((suppSet z2n).card : ℝ≥0∞) := by
      have hcard_eq : (fun z2n : Fin (2 * n) → X × Fin 2 ↦ ((suppSet z2n).card : ℝ≥0∞)) =
          fun z2n ↦ ∑ f : Fin (2 * n) → Fin 2, if f ∈ suppSet z2n then (1 : ℝ≥0∞) else 0 := by
        ext z2n; simp
      rw [hcard_eq]
      exact Finset.measurable_sum _ fun f _ ↦
        Measurable.ite (hmeas_supp f) measurable_const measurable_const
    exact hcard_meas.inv.mul (Finset.measurable_sum _ fun f _ ↦
      Measurable.ite (hmeas_supp f) measurable_const measurable_const)
  let Q₁ : Kernel (Fin (2 * n) → X × Fin 2) (Fin (2 * n) → Fin 2) := ⟨Q₁_fun, hQ₁_meas⟩
  have : IsMarkovKernel Q₁ := ⟨fun z2n ↦ by
    change IsProbabilityMeasure (uniformMixture (suppSet z2n) Measure.dirac)
    exact isProbabilityMeasure_uniformMixture (hne z2n) fun _ _ ↦ inferInstance⟩
  have hQ₁_sym : IsTypeISymmetric Q₁ := by
    rw [isTypeISymmetric_def]
    intro perm _ z2n
    ext S hS
    change ((uniformMixture (suppSet z2n) Measure.dirac).map (permuteVec perm)) S =
      uniformMixture (suppSet (permuteVec perm z2n)) Measure.dirac S
    rw [Measure.map_apply (measurable_permuteVec perm) hS, uniformMixture_apply,
      uniformMixture_apply]
    have hcard_eq : (suppSet z2n).card = (suppSet (permuteVec perm z2n)).card := by
      refine Finset.card_bij (fun f _ ↦ permuteVec perm f)
        (fun f hf ↦ (hsym_supp perm z2n f).mp hf)
        (fun f₁ _ f₂ _ hf ↦ ?_)
        (fun g hg ↦ ⟨permuteVec perm⁻¹ g, ?_, permuteVec_self_inv perm g⟩)
      · ext k; exact congrArg Fin.val (by simpa [permuteVec_apply] using congrFun hf (perm⁻¹ k))
      · have h1 := (hsym_supp perm z2n (permuteVec perm⁻¹ g)).mpr
        rw [permuteVec_self_inv] at h1
        exact h1 hg
    rw [← hcard_eq]
    congr 1
    refine Finset.sum_bij (fun f _ ↦ permuteVec perm f)
      (fun f hf ↦ (hsym_supp perm z2n f).mp hf)
      (fun f₁ _ f₂ _ hf ↦ ?_)
      (fun g hg ↦ ⟨permuteVec perm⁻¹ g, ?_, permuteVec_self_inv perm g⟩)
      fun f _ ↦ ?_
    · ext k; exact congrArg Fin.val (by simpa [permuteVec_apply] using congrFun hf (perm⁻¹ k))
    · have h1 := (hsym_supp perm z2n (permuteVec perm⁻¹ g)).mpr
      rw [permuteVec_self_inv] at h1
      exact h1 hg
    · rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (measurable_permuteVec perm hS)]
      rfl
  refine (condMutualInfoJ_le_integral_data_klDiv μ alg pred Q₁ hQ₁_sym).trans ?_
  have hpt : ∀ p : (Fin n → X × Fin 2) × ((Fin n → X × Fin 2) × W),
      klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q₁ (concatVec p.2.1 p.1)) ≤ ENNReal.ofReal B := fun p ↦ by
    let z2n := concatVec p.2.1 p.1
    let P₀ := predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2)
    let f₀ : Fin (2 * n) → Fin 2 := fun k ↦ h p.2.2 (z2n k).1
    have hP₀ : P₀ = Measure.dirac f₀ := by
      have hvec : P₀ = Measure.pi fun k : Fin (2 * n) ↦ Measure.dirac (f₀ k) := by
        dsimp [P₀, f₀, z2n]; rw [predVecKernel_apply]
        congr 1; ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hdet]
      rw [hvec]; exact pi_dirac_eq f₀
    have hf₀ : f₀ ∈ suppSet z2n := hcov z2n p.2.2
    change klDiv P₀ (uniformMixture (suppSet z2n) Measure.dirac) ≤ ENNReal.ofReal B
    rw [hP₀]
    have h1 := klDiv_uniformMixture_self_le (P := fun f ↦ Measure.dirac f) hf₀
      (fun _ _ ↦ inferInstance)
    have hlog : Real.log ((suppSet z2n).card : ℝ) ≤ B :=
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hne z2n).card_pos)).mpr (hcard z2n)
    exact h1.trans (ENNReal.ofReal_le_ofReal hlog)
  exact (lintegral_mono hpt).trans_eq (by simp)

/-- Countable families of measurable sets have measurable trace-membership projections. -/
theorem measurableSet_mem_tupleTrace_of_countable {m : ℕ} {𝒞 : Set (Set X)}
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (s : Finset (Fin m)) :
    MeasurableSet {x : Fin m → X | s ∈ tupleTrace 𝒞 x} := by
  have hset : {x : Fin m → X | s ∈ tupleTrace 𝒞 x} =
      ⋃ C ∈ 𝒞, ⋂ k : Fin m, if k ∈ s then {x | x k ∈ C} else {x | x k ∉ C} := by
    ext x
    simp only [mem_ofPred_eq, mem_tupleTrace_iff, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨C, hC, hs⟩
      refine ⟨C, hC, fun k ↦ ?_⟩
      split_ifs with hks
      · exact (hs k).mp hks
      · exact fun hCmem ↦ hks ((hs k).mpr hCmem)
    · rintro ⟨C, hC, hkC⟩
      refine ⟨C, hC, fun k ↦ ?_⟩
      have h1 := hkC k
      split_ifs at h1 with hks
      · exact ⟨fun _ ↦ h1, fun _ ↦ hks⟩
      · exact ⟨fun h ↦ absurd h hks, fun h ↦ absurd h h1⟩
  rw [hset]
  refine MeasurableSet.biUnion hcount fun C hC ↦ MeasurableSet.iInter fun k ↦ ?_
  split_ifs
  · exact (hmeas C hC).preimage (measurable_pi_apply k)
  · exact (hmeas C hC).compl.preimage (measurable_pi_apply k)

/-- **VC-dimension bound** for deterministic binary classifiers: if `pred (x, w) = dirac (h w x)`
with `{x | h w x = 1} ∈ 𝒞`, `HasVCDimLe 𝒞 d` (`1 ≤ d`, `d ≤ 2 * n`), and trace membership in
`tupleTrace 𝒞` is measurable on `Fin (2 * n) → X`, then
`condMutualInfoJ μ alg pred ≤ ENNReal.ofReal (d * Real.log (2 * Real.exp 1 * n / d))`. -/
theorem condMutualInfoJ_le_vcDim_bound (μ : Measure (X × Fin 2)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin 2) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin 2)) [IsMarkovKernel pred]
    (h : W → X → Fin 2) (hdet : ∀ x w, pred (x, w) = Measure.dirac (h w x))
    {𝒞 : Set (Set X)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hmeas_trace : ∀ s : Finset (Fin (2 * n)),
      MeasurableSet {x2n : Fin (2 * n) → X | s ∈ tupleTrace 𝒞 x2n})
    (hmem : ∀ w, {x : X | h w x = 1} ∈ 𝒞)
    (hd : 1 ≤ d) (hdn : d ≤ 2 * n) :
    condMutualInfoJ μ alg pred ≤
      ENNReal.ofReal ((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ))) := by
  classical
  let toFin : Finset (Fin (2 * n)) → (Fin (2 * n) → Fin 2) := fun s k ↦ if k ∈ s then 1 else 0
  let suppSet : (Fin (2 * n) → X × Fin 2) → Finset (Fin (2 * n) → Fin 2) :=
    fun z2n ↦ (tupleTrace 𝒞 (fun k ↦ (z2n k).1)).image toFin
  have hne : ∀ z2n, (suppSet z2n).Nonempty := fun z2n ↦ by
    by_cases hW : Nonempty W
    · obtain ⟨w₀⟩ := hW
      refine ⟨toFin (Finset.univ.filter fun k ↦ (z2n k).1 ∈ {x | h w₀ x = 1}),
        Finset.mem_image_of_mem _ ?_⟩
      simpa using filter_mem_tupleTrace (hmem w₀) (fun k ↦ (z2n k).1)
    · exfalso
      have hn0 : (alg (firstHalf z2n)) Set.univ = 1 := measure_univ
      have hem : (Set.univ : Set W) = ∅ := Set.eq_empty_of_forall_notMem fun w _ ↦ hW ⟨w⟩
      rw [hem, measure_empty] at hn0
      exact zero_ne_one hn0
  have hmeas_supp : ∀ f, MeasurableSet {z2n : Fin (2 * n) → X × Fin 2 | f ∈ suppSet z2n} := by
    intro f
    let S_f : Finset (Fin (2 * n)) := Finset.univ.filter fun k ↦ f k = 1
    by_cases hf_eq : toFin S_f = f
    · have htoFin_eq : ∀ s : Finset (Fin (2 * n)), toFin s = f ↔ s = S_f := fun s ↦ by
        refine ⟨fun hsf ↦ ?_, fun hse ↦ hse ▸ hf_eq⟩
        ext k
        have hk := congrFun hsf k
        simp only [S_f, Finset.mem_filter, Finset.mem_univ, true_and, toFin] at hk ⊢
        split_ifs at hk with hks <;> simp [hks, ← hk]
      have hset : {z2n : Fin (2 * n) → X × Fin 2 | f ∈ suppSet z2n} =
          (fun z2n : Fin (2 * n) → X × Fin 2 ↦ fun k ↦ (z2n k).1) ⁻¹'
            {x2n : Fin (2 * n) → X | S_f ∈ tupleTrace 𝒞 x2n} := by
        ext z2n
        simp only [mem_ofPred_eq, mem_preimage, suppSet, Finset.mem_image, htoFin_eq,
          exists_eq_right]
      rw [hset]
      exact (hmeas_trace S_f).preimage
        (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k))
    · have hempty : {z2n : Fin (2 * n) → X × Fin 2 | f ∈ suppSet z2n} = ∅ := by
        ext z2n
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, suppSet, Finset.mem_image]
        rintro ⟨s, _, rfl⟩
        apply hf_eq
        ext k
        simp only [S_f, Finset.mem_filter, Finset.mem_univ, true_and, toFin]
        by_cases hks : k ∈ s <;> simp [hks]
      rw [hempty]
      exact MeasurableSet.empty
  have hsym_supp : ∀ (perm : Equiv.Perm (Fin (2 * n))) (z2n f),
      f ∈ suppSet z2n ↔ permuteVec perm f ∈ suppSet (permuteVec perm z2n) := fun perm z2n f ↦ by
    simp only [suppSet, Finset.mem_image, mem_tupleTrace_iff]
    constructor
    · rintro ⟨s, ⟨C, hC, hs⟩, rfl⟩
      refine ⟨s.map perm⁻¹.toEmbedding, ⟨C, hC, fun k ↦ ?_⟩, ?_⟩
      · simp only [Finset.mem_map, Equiv.coe_toEmbedding, permuteVec_apply]
        exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simpa using (hs a).mp ha,
          fun hk ↦ ⟨perm k, (hs (perm k)).mpr hk, by simp⟩⟩
      · ext k; simp only [toFin, Finset.mem_map, Equiv.coe_toEmbedding, permuteVec_apply]
        by_cases hk : perm k ∈ s
        · have hk' : ∃ a ∈ s, perm⁻¹ a = k := ⟨perm k, hk, by simp⟩
          rw [ite_eq_left hk', ite_eq_left hk]
        · have hk' : ¬ ∃ a ∈ s, perm⁻¹ a = k := by
            rintro ⟨a, ha, rfl⟩; exact hk (by simpa using ha)
          rw [ite_eq_right hk', ite_eq_right hk]
    · rintro ⟨s, ⟨C, hC, hs⟩, hsf⟩
      refine ⟨s.map perm.toEmbedding, ⟨C, hC, fun k ↦ ?_⟩, ?_⟩
      · simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simpa [permuteVec_apply] using (hs a).mp ha,
          fun hk ↦ ⟨perm⁻¹ k, (hs (perm⁻¹ k)).mpr (by simpa [permuteVec_apply] using hk), by simp⟩⟩
      · ext k
        have hfk := congrFun hsf (perm⁻¹ k)
        simp only [toFin, Finset.mem_map, Equiv.coe_toEmbedding, permuteVec_apply] at hfk ⊢
        by_cases hk : ∃ a ∈ s, perm a = k
        · obtain ⟨a, ha, rfl⟩ := hk
          have ha' : perm⁻¹ (perm a) ∈ s := by simpa using ha
          have h1 : (1 : Fin 2) = f (perm a) := by
            have := hfk
            rw [ite_eq_left ha'] at this
            simpa [show perm (perm⁻¹ (perm a)) = perm a from Equiv.apply_symm_apply _ _] using
              this
          rw [ite_eq_left ⟨a, ha, rfl⟩, h1]
        · have hk' : perm⁻¹ k ∉ s := fun hc ↦ hk ⟨perm⁻¹ k, hc, by simp⟩
          have h0 : (0 : Fin 2) = f k := by
            have := hfk
            rw [ite_eq_right hk'] at this
            simpa [show perm (perm⁻¹ k) = k from Equiv.apply_symm_apply _ _] using this
          rw [ite_eq_right hk, h0]
  have hcov : ∀ z2n w, (fun k : Fin (2 * n) ↦ h w (z2n k).1) ∈ suppSet z2n := fun z2n w ↦ by
    refine Finset.mem_image.mpr ⟨Finset.univ.filter fun k ↦ (z2n k).1 ∈ {x | h w x = 1},
      ?_, ?_⟩
    · simpa using filter_mem_tupleTrace (hmem w) (fun k ↦ (z2n k).1)
    · ext k; simp only [Finset.mem_filter, Finset.mem_univ, mem_ofPred_eq, true_and, toFin]
      split_ifs with h1
      · exact congrArg Fin.val h1.symm
      · have hw : h w (z2n k).1 = 0 ∨ h w (z2n k).1 = 1 := by omega
        rcases hw with h0 | h1'
        · exact congrArg Fin.val h0.symm
        · exact absurd h1' h1
  refine condMutualInfoJ_le_of_measurable_vc_cover μ alg pred h hdet suppSet hmeas_supp hne
    hsym_supp hcov fun z2n ↦ ?_
  calc ((suppSet z2n).card : ℝ)
      ≤ ((tupleTrace 𝒞 (fun k ↦ (z2n k).1)).card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ ≤ (growthFunction 𝒞 (2 * n) : ℝ) := by
        exact_mod_cast card_tupleTrace_le_growthFunction 𝒞 (fun k ↦ (z2n k).1)
    _ ≤ (Real.exp 1 * ((2 * n : ℕ) : ℝ) / (d : ℝ)) ^ d :=
        hvc.growthFunction_le_exp_mul_div_pow hd hdn
    _ = Real.exp ((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ))) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ 2 * n := hd.trans hdn
          exact Nat.cast_pos.mpr (by omega)
        have hpos_base : 0 < 2 * Real.exp 1 * (n : ℝ) / (d : ℝ) := by positivity
        rw [Real.exp_nat_mul, Real.exp_log hpos_base]
        push_cast; ring_nf

/-- In-expectation generalization bound of order $\sqrt{2 d \log(2 e n / d) / n}$ for
deterministic binary hypothesis classes of VC dimension `d` (`1 ≤ d ≤ 2 * n`) with measurable
trace projections. -/
theorem label_gen_bound_of_hasVCDimLe (μ : Measure (X × Fin 2)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin 2) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin 2)) [IsMarkovKernel pred] (hn : 0 < n)
    (h : W → X → Fin 2) (hdet : ∀ x w, pred (x, w) = Measure.dirac (h w x))
    {𝒞 : Set (Set X)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (hmeas_trace : ∀ s : Finset (Fin (2 * n)),
      MeasurableSet {x2n : Fin (2 * n) → X | s ∈ tupleTrace 𝒞 x2n})
    (hmem : ∀ w, {x : X | h w x = 1} ∈ 𝒞)
    (hd : 1 ≤ d) (hdn : d ≤ 2 * n) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * ((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ))) / (n : ℝ)) := by
  have h1 := label_gen_bound_typeI μ alg pred hn
  have hcmi := condMutualInfoJ_le_vcDim_bound μ alg pred h hdet hvc hmeas_trace hmem hd hdn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio : 1 ≤ 2 * Real.exp 1 * (n : ℝ) / (d : ℝ) := by
    rw [one_le_div hd_pos]
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hle : (d : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hdn
    nlinarith
  have hB_nn : 0 ≤ (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
    mul_nonneg hd_pos.le (Real.log_nonneg hratio)
  have htoReal : (condMutualInfoJ μ alg pred).toReal ≤
      (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
    (ENNReal.toReal_le_of_le_ofReal hB_nn hcmi)
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htoReal (by norm_num)) hn_pos.le

/-- One-dimensional threshold hypothesis on `[0, 1]` parametrized by `τ : unitInterval`:
predicts `1` iff `τ ≤ x`. -/
def thresholdHypothesis (τ x : unitInterval) : Fin 2 := if τ ≤ x then 1 else 0

theorem thresholdHypothesis_def (τ x : unitInterval) :
    thresholdHypothesis τ x = if τ ≤ x then 1 else 0 := by rfl

@[fun_prop]
private lemma measurable_thresholdHypothesis (τ : unitInterval) :
    Measurable (thresholdHypothesis τ) := by
  have hm : MeasurableSet {x : unitInterval | τ ≤ x} :=
    measurableSet_le measurable_const measurable_id
  rw [show thresholdHypothesis τ = fun x ↦ if τ ≤ x then (1 : Fin 2) else 0 by
    ext x; rw [thresholdHypothesis_def]]
  exact Measurable.ite hm measurable_const measurable_const

/-- Deterministic threshold Markov kernel `pred (x, τ) = dirac (thresholdHypothesis τ x)` on
`unitInterval × unitInterval`. -/
def thresholdPredKernel : Kernel (unitInterval × unitInterval) (Fin 2) where
  toFun p := Measure.dirac (thresholdHypothesis p.2 p.1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_
    have hm_set : MeasurableSet {p : unitInterval × unitInterval | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    rw [show (fun p : unitInterval × unitInterval ↦
        Measure.dirac (thresholdHypothesis p.2 p.1) S) =
        fun p ↦ if p.2 ≤ p.1 then (Measure.dirac (1 : Fin 2) S) else
          (Measure.dirac (0 : Fin 2) S) by
      ext p; rw [thresholdHypothesis_def]; split_ifs <;> simp]
    exact Measurable.ite hm_set measurable_const measurable_const

theorem thresholdPredKernel_apply (x τ : unitInterval) :
    thresholdPredKernel (x, τ) = Measure.dirac (thresholdHypothesis τ x) := by rfl

instance : IsMarkovKernel thresholdPredKernel := ⟨fun p ↦ by
  rw [thresholdPredKernel_apply]; infer_instance⟩

private def closedUpperRays : Set (Set unitInterval) := Set.range Set.Ici

private lemma threshold_range_eq_closedUpperRays :
    (Set.range fun τ : unitInterval ↦ {x : unitInterval | thresholdHypothesis τ x = 1}) =
      closedUpperRays := by
  ext C
  simp only [mem_range, closedUpperRays, thresholdHypothesis_def]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ, by ext x; simp [← hτ]⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨τ, by ext x; simp [← hτ]⟩⟩

private lemma measurableSet_mem_tupleTrace_closedUpperRays (m : ℕ) (s : Finset (Fin m)) :
    MeasurableSet {x : Fin m → unitInterval | s ∈ tupleTrace closedUpperRays x} := by
  by_cases hs : s = ∅
  · subst hs
    have hset : {x : Fin m → unitInterval | (∅ : Finset (Fin m)) ∈ tupleTrace closedUpperRays x} =
        ⋂ k : Fin m, {x : Fin m → unitInterval | x k < 1} := by
      ext x
      simp only [mem_ofPred_eq, mem_tupleTrace_iff, closedUpperRays, mem_range, mem_iInter]
      constructor
      · rintro ⟨C, ⟨τ, rfl⟩, hC⟩ k
        have hk_not : x k ∉ Set.Ici τ := fun hxk ↦ (Finset.notMem_empty k) ((hC k).mpr hxk)
        exact lt_of_lt_of_le (not_le.mp hk_not) (unitInterval.le_one τ)
      · intro hx
        refine ⟨Set.Ici (1 : unitInterval), ⟨1, rfl⟩, fun k ↦ ?_⟩
        simp only [Finset.notMem_empty, mem_Ici, false_iff, not_le]
        exact hx k
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt (measurable_pi_apply k) measurable_const
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have hset : {x : Fin m → unitInterval | s ∈ tupleTrace closedUpperRays x} =
        ⋂ k : Fin m, ⋂ j : Fin m,
          if k ∉ s ∧ j ∈ s then {x : Fin m → unitInterval | x k < x j} else Set.univ := by
      ext x
      simp only [mem_ofPred_eq, mem_tupleTrace_iff, closedUpperRays, mem_range, mem_iInter]
      constructor
      · rintro ⟨C, ⟨τ, rfl⟩, hC⟩ k j
        split_ifs with hkj
        · have hk_lt : x k < τ := not_le.mp fun hxk ↦ hkj.1 ((hC k).mpr hxk)
          have hj_le : τ ≤ x j := (hC j).mp hkj.2
          exact lt_of_lt_of_le hk_lt hj_le
        · trivial
      · intro hlt
        obtain ⟨j₀, hj₀, hj₀_min⟩ := s.exists_min_image x hne
        refine ⟨Set.Ici (x j₀), ⟨x j₀, rfl⟩, fun k ↦ ?_⟩
        constructor
        · intro hk
          exact hj₀_min k hk
        · intro hxk
          by_contra hk_not
          have hkj := hlt k j₀
          rw [ite_eq_left ⟨hk_not, hj₀⟩] at hkj
          exact not_lt.mpr hxk hkj
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j)
    · exact MeasurableSet.univ

/-- The threshold decision-set family
`Set.range (fun τ : unitInterval ↦ {x | thresholdHypothesis τ x = 1})` has VC dimension at most
`1` (`HasVCDimLe _ 1`) and cannot have VC dimension `0`. -/
theorem hasVCDimLe_range_thresholdHypothesis :
    HasVCDimLe (Set.range fun τ : unitInterval ↦ {x | thresholdHypothesis τ x = 1}) 1 ∧
      ¬ HasVCDimLe (Set.range fun τ : unitInterval ↦ {x | thresholdHypothesis τ x = 1}) 0 := by
  rw [threshold_range_eq_closedUpperRays]
  refine ⟨fun S hS hshat ↦ ?_, fun h0 ↦ ?_⟩
  · have hcard : S.card = 2 := hS
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    obtain ⟨C, ⟨τ, rfl⟩, hC⟩ := hshat (T := ({a} : Set unitInterval)) (by
      intro x hx; simp only [mem_singleton_iff] at hx; simpa [hx] using ha)
    have haC : a ∈ (S : Set unitInterval) ∩ Set.Ici τ := by rw [hC]; simp
    have hbC : b ∉ (S : Set unitInterval) ∩ Set.Ici τ := by
      rw [hC]; simp [hab.symm]
    exact hbC ⟨hb, (haC.2.trans hlt.le)⟩
  · have hshat : ShattersSet closedUpperRays (({0} : Finset unitInterval) : Set unitInterval) := by
      intro T hT
      have hT' : T ⊆ ({0} : Set unitInterval) := by simpa using hT
      rcases subset_singleton_iff_eq.mp hT' with rfl | rfl
      · refine ⟨Set.Ici 1, ⟨1, rfl⟩, ?_⟩
        ext x; simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_Ici,
          mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h1⟩
        exact absurd (Subtype.coe_le_coe.mp h1) (by norm_num)
      · refine ⟨Set.Ici 0, ⟨0, rfl⟩, ?_⟩
        ext x; simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_Ici]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ le_rfl⟩⟩
    exact h0 ({0} : Finset unitInterval) (by simp) hshat

/-- For any `τ* ∈ (0, 1)`, the `[0, 1]` threshold distribution `(X ~ unif, Y = 1_{X ≥ τ*})` has
exact mutual information `I(X; Y) = H(Y) = h_bin(τ*)`. -/
theorem mutualInfo_thresholdDataMeasure_eq_binEntropy (τstar : unitInterval)
    (h0 : 0 < (τstar : ℝ)) (h1 : (τstar : ℝ) < 1) :
    let μ := (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.univ : Set unitInterval)).map
      fun x : Fin 1 → unitInterval ↦ (x 0, thresholdHypothesis τstar (x 0))
    mutualInfo μ = ENNReal.ofReal (Real.binEntropy (τstar : ℝ)) := by
  intro μ
  let ν : Measure unitInterval := volume.restrict (Set.univ : Set unitInterval)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hν_map : (Measure.pi fun _ : Fin 1 ↦ ν).map (fun x : Fin 1 → unitInterval ↦ x 0) = ν :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0).map_eq
  have hf_meas : Measurable (thresholdHypothesis τstar) := measurable_thresholdHypothesis τstar
  have hμ_eq : μ = ν.map (fun x ↦ (x, thresholdHypothesis τstar x)) := by
    dsimp [μ]
    let g₁ : (Fin 1 → unitInterval) → unitInterval := fun x ↦ x 0
    let g₂ : unitInterval → unitInterval × Fin 2 := fun x ↦ (x, thresholdHypothesis τstar x)
    have hcomp :
        (fun x : Fin 1 → unitInterval ↦ (x 0, thresholdHypothesis τstar (x 0))) = g₂ ∘ g₁ :=
      rfl
    have hmeas_g2 : Measurable g₂ := measurable_id.prodMk hf_meas
    have hmeas_g1 : Measurable g₁ := measurable_pi_apply 0
    have hpi : (Measure.pi fun _ : Fin 1 ↦ (volume.restrict (Set.univ : Set unitInterval))) =
        Measure.pi fun _ : Fin 1 ↦ ν := rfl
    rw [hpi, hcomp, ← Measure.map_map hmeas_g2 hmeas_g1, hν_map]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [hμ_eq, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  have hfst : μ.fst = ν := by
    rw [hμ_eq]
    exact (Measure.fst_map_prodMk measurable_id hf_meas).trans Measure.map_id
  have hlt_meas : MeasurableSet {x : unitInterval | x < τstar} :=
    measurableSet_lt measurable_id measurable_const
  have hle_meas : MeasurableSet {x : unitInterval | τstar ≤ x} :=
    measurableSet_le measurable_const measurable_id
  have hν_lt : ν {x : unitInterval | x < τstar} = ENNReal.ofReal (τstar : ℝ) := by
    dsimp [ν]
    rw [Measure.restrict_univ, unitInterval.volume_def, Measure.comap_apply _ Subtype.coe_injective
      (fun s hs ↦ MeasurableSet.subtype_image measurableSet_Icc hs) _ hlt_meas]
    have himg : Subtype.val '' {x : unitInterval | x < τstar} = Set.Ico (0 : ℝ) τstar := by
      ext r
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, Set.mem_Icc, mem_Ico]
      constructor
      · rintro ⟨x, ⟨hx0, _⟩, hxt, rfl⟩; exact ⟨hx0, Subtype.coe_lt_coe.mpr hxt⟩
      · rintro ⟨hr0, hrt⟩
        exact ⟨r, ⟨hr0, hrt.le.trans τstar.2.2⟩, Subtype.coe_lt_coe.mp hrt, rfl⟩
    rw [himg, Real.volume_Ico, sub_zero]
  have hν_le : ν {x : unitInterval | τstar ≤ x} = ENNReal.ofReal (1 - (τstar : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_univ, unitInterval.volume_def, Measure.comap_apply _ Subtype.coe_injective
      (fun s hs ↦ MeasurableSet.subtype_image measurableSet_Icc hs) _ hle_meas]
    have himg : Subtype.val '' {x : unitInterval | τstar ≤ x} = Set.Icc (τstar : ℝ) 1 := by
      ext r
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, Set.mem_Icc, mem_Icc]
      constructor
      · rintro ⟨x, ⟨_, hx1⟩, htx, rfl⟩; exact ⟨Subtype.coe_le_coe.mpr htx, hx1⟩
      · rintro ⟨htr, hr1⟩
        exact ⟨r, ⟨τstar.2.1.trans htr, hr1⟩, Subtype.coe_le_coe.mp htr, rfl⟩
    rw [himg, Real.volume_Icc]
  have hsnd_zero : μ.snd {(0 : Fin 2)} = ENNReal.ofReal (τstar : ℝ) := by
    rw [Measure.snd_apply (measurableSet_singleton 0), hμ_eq,
      Measure.map_apply (by fun_prop) (measurable_snd (measurableSet_singleton 0))]
    have hpre : (fun x : unitInterval ↦ (x, thresholdHypothesis τstar x)) ⁻¹'
        (Prod.snd ⁻¹' {(0 : Fin 2)}) = {x : unitInterval | x < τstar} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, thresholdHypothesis_def]
      split_ifs with hle'
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hle' h.not_ge⟩
      · exact ⟨fun _ ↦ lt_of_not_ge hle', fun _ ↦ rfl⟩
    rw [hpre, hν_lt]
  have hsnd_one : μ.snd {(1 : Fin 2)} = ENNReal.ofReal (1 - (τstar : ℝ)) := by
    rw [Measure.snd_apply (measurableSet_singleton 1), hμ_eq,
      Measure.map_apply (by fun_prop) (measurable_snd (measurableSet_singleton 1))]
    have hpre : (fun x : unitInterval ↦ (x, thresholdHypothesis τstar x)) ⁻¹'
        (Prod.snd ⁻¹' {(1 : Fin 2)}) = {x : unitInterval | τstar ≤ x} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, thresholdHypothesis_def]
      split_ifs with hle'
      · exact ⟨fun _ ↦ hle', fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hle'⟩
    rw [hpre, hν_le]
  have hsnd_real_zero : μ.snd.real {(0 : Fin 2)} = (τstar : ℝ) := by
    rw [Measure.real, hsnd_zero, ENNReal.toReal_ofReal h0.le]
  have hsnd_real_one : μ.snd.real {(1 : Fin 2)} = 1 - (τstar : ℝ) := by
    rw [Measure.real, hsnd_one, ENNReal.toReal_ofReal (sub_pos.mpr h1).le]
  have hμ_comp : μ = ν ⊗ₘ Kernel.deterministic (thresholdHypothesis τstar) hf_meas := by
    rw [hμ_eq, Measure.compProd_deterministic hf_meas]
  have hprod_comp : μ.fst.prod μ.snd = ν ⊗ₘ Kernel.const unitInterval μ.snd := by
    rw [hfst, Measure.compProd_const]
  have hmi : mutualInfo μ =
      ∫⁻ x, klDiv (Measure.dirac (thresholdHypothesis τstar x)) μ.snd ∂ν := by
    rw [mutualInfo_def, show klDiv μ (μ.fst.prod μ.snd) =
      klDiv (ν ⊗ₘ Kernel.deterministic (thresholdHypothesis τstar) hf_meas)
        (ν ⊗ₘ Kernel.const unitInterval μ.snd) by rw [← hμ_comp, ← hprod_comp]]
    rw [TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.deterministic_apply, Kernel.const_apply]
  have hkl_eq :
      (fun x : unitInterval ↦ klDiv (Measure.dirac (thresholdHypothesis τstar x)) μ.snd) =
        fun x ↦
          Set.indicator {x : unitInterval | x < τstar}
            (fun _ ↦ ENNReal.ofReal (-Real.log (τstar : ℝ))) x +
          Set.indicator {x : unitInterval | τstar ≤ x}
            (fun _ ↦ ENNReal.ofReal (-Real.log (1 - (τstar : ℝ)))) x := by
    ext x
    by_cases hle' : τstar ≤ x
    · have hnot : ¬ (x < τstar) := hle'.not_gt
      simp only [Set.indicator_apply, mem_ofPred_eq, thresholdHypothesis_def,
        hle', hnot, ↓reduceIte, zero_add]
      rw [InformationTheory.klDiv_dirac_left (1 : Fin 2) μ.snd (by rw [hsnd_real_one]; linarith),
        hsnd_real_one, one_div, Real.log_inv]
    · have hlt' : x < τstar := lt_of_not_ge hle'
      simp only [Set.indicator_apply, mem_ofPred_eq, thresholdHypothesis_def,
        hle', hlt', ↓reduceIte, add_zero]
      rw [InformationTheory.klDiv_dirac_left (0 : Fin 2) μ.snd (by rw [hsnd_real_zero]; exact h0),
        hsnd_real_zero, one_div, Real.log_inv]
  rw [hmi, hkl_eq, lintegral_add_left (Measurable.indicator measurable_const hlt_meas)]
  rw [lintegral_indicator_const hlt_meas, lintegral_indicator_const hle_meas]
  rw [hν_lt, hν_le]
  have hlog0 : 0 ≤ -Real.log (τstar : ℝ) :=
    neg_nonneg.mpr (Real.log_nonpos h0.le h1.le)
  have hlog1 : 0 ≤ -Real.log (1 - (τstar : ℝ)) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr h1).le (sub_le_self 1 h0.le))
  rw [← ENNReal.ofReal_mul hlog0, ← ENNReal.ofReal_mul hlog1]
  rw [← ENNReal.ofReal_add (mul_nonneg hlog0 h0.le) (mul_nonneg hlog1 (sub_pos.mpr h1).le)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring_nf

/-- For any `τ* ∈ (0, 1)`, the `[0, 1]` threshold distribution `(X ~ unif, Y = 1_{X ≥ τ*})` has
strictly positive mutual information `I(X; Y) = H(Y) > 0`, while any `[0, 1]` threshold learner
achieves `condMutualInfoJ ≤ log(2 e n)` (yielding `O(√(log n / n))` generalization error via
`label_gen_bound_thresholdPredKernel`). -/
theorem mutualInfo_thresholdDataMeasure (τstar : unitInterval) (h0 : 0 < (τstar : ℝ))
    (h1 : (τstar : ℝ) < 1) :
    let μ := (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.univ : Set unitInterval)).map
      fun x : Fin 1 → unitInterval ↦ (x 0, thresholdHypothesis τstar (x 0))
    0 < mutualInfo μ := by
  intro μ
  rw [mutualInfo_thresholdDataMeasure_eq_binEntropy τstar h0 h1]
  exact ENNReal.ofReal_pos.mpr (Real.binEntropy_pos h0 h1)

/-- Vanishing $O(\sqrt{\log n / n})$ Type-I generalization bound for `thresholdPredKernel` on
`unitInterval` (with `pred (x, τ) = dirac (thresholdHypothesis τ x)`), without countability
assumptions on the parameter space `τ ∈ [0, 1]`. -/
theorem label_gen_bound_thresholdPredKernel (μ : Measure (unitInterval × Fin 2))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → unitInterval × Fin 2) unitInterval)
    [IsMarkovKernel alg] (hn : 0 < n) :
    ∫ sw, genError μ thresholdPredKernel sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * Real.log (2 * Real.exp 1 * (n : ℝ)) / (n : ℝ)) := by
  have hmeas_trace : ∀ s : Finset (Fin (2 * n)),
      MeasurableSet
        {x2n : Fin (2 * n) → unitInterval |
          s ∈ tupleTrace (Set.range fun τ : unitInterval ↦ {x | thresholdHypothesis τ x = 1})
            x2n} := by
    intro s
    rw [threshold_range_eq_closedUpperRays]
    exact measurableSet_mem_tupleTrace_closedUpperRays (2 * n) s
  have hbound := label_gen_bound_of_hasVCDimLe μ alg thresholdPredKernel hn thresholdHypothesis
    thresholdPredKernel_apply hasVCDimLe_range_thresholdHypothesis.1 hmeas_trace
    (fun τ ↦ ⟨τ, rfl⟩) le_rfl (by omega)
  simpa only [Nat.cast_one, one_mul, div_one] using hbound

end DataPriorsAndVCDim

end Papers.arxiv_2402_03254
