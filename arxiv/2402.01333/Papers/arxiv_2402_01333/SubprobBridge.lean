module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v2),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import PaperLib.Probability.Diffusion.FisherWrightProcess
public import PaperLib.Probability.FunctionalLimit.MeyerZheng
public import Papers.arxiv_2402_01333.Process

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Sub-Probability Space, Meyer–Zheng Continuity Bridge, and Initial-Value Limit

This module formalizes the sub-probability state space `SubprobMeasure` (`ℳ_{≤ 1}`), its
cemetery homeomorphism and Borel isomorphism to `ProbabilityMeasure (ℝ ⊕ Unit)`, the
`ℓ²`-to-`ℓ¹`-to-Lévy–Prokhorov Meyer–Zheng transfer for empirical sub-probability paths, and the
quenched weak initial-value bridge of *The Moran model with random resampling rates*
(`arXiv:2402.01333v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01333.SubprobMeasure`,
  `Papers.arxiv_2402_01333.polish_borel_subprobMeasure`,
  `Papers.arxiv_2402_01333.subprobHomeomorphSumProba`,
  `Papers.arxiv_2402_01333.subprobMeasurableEquivSumProba`.
* `Papers.arxiv_2402_01333.configSubprob`, `Papers.arxiv_2402_01333.moranSubprobProcess`,
  `Papers.arxiv_2402_01333.limitingSubprobOfScalar`,
  `Papers.arxiv_2402_01333.continuous_limitingSubprobOfScalar`.
* `Papers.arxiv_2402_01333.levyProkhorovDist_subprobToSumProba_le`,
  `Papers.arxiv_2402_01333.tsum_abs_sub_smul_rateWeight_le`,
  `Papers.arxiv_2402_01333.tendstoUniformlyOn_tsum_abs_of_lp2`,
  `Papers.arxiv_2402_01333.tendstoInDistribution_pseudopath_subprob_of_lp2`,
  `Papers.arxiv_2402_01333.tendstoInDistribution_pseudopath_moranSubprobProcess_of_lp2`.
* `Papers.arxiv_2402_01333.effectiveInitMass`, `Papers.arxiv_2402_01333.effectiveInitMassIcc`,
  `Papers.arxiv_2402_01333.effectiveInitMass_of_le_rateLaw`,
  `Papers.arxiv_2402_01333.effectiveInitMass_smul_rateLaw`,
  `Papers.arxiv_2402_01333.ae_tendsto_driftAlignedScalar_of_configMeasure_tendsto`,
  `Papers.arxiv_2402_01333.ae_tendsto_driftAlignedProcess_zero_of_init_tendsto`.

## Source correspondence & formalization notes

`main.tex`, Sections 1.3, 2.2, and 3.1. See
`Papers/arxiv_2402_01333/README.md` (`## Formalization Notes`) and `MainCounterexamples.lean` for
off-manifold `S(0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Sub-probability space `SubprobMeasure` and cemetery probability homeomorphism -/

section SubprobSpace

/-- Space `ℳ_{≤ 1}` of finite Borel sub-probability measures on `ℝ` (`μ.mass ≤ 1`). -/
abbrev SubprobMeasure : Type := {μ : FiniteMeasure ℝ // μ.mass ≤ 1}

/-- Continuity of the coercion `SubprobMeasure → FiniteMeasure ℝ`. -/
theorem continuous_subprobMeasure_val :
    Continuous (Subtype.val : SubprobMeasure → FiniteMeasure ℝ) := continuous_subtype_val

private lemma continuous_finiteMeasure_mass : Continuous (fun μ : FiniteMeasure ℝ ↦ μ.mass) :=
  FiniteMeasure.continuous_toMassAugmentedProbability.fst.congr
    FiniteMeasure.toMassAugmentedProbability_fst

/-- Continuity of `μ ↦ (μ.1.mass : ℝ)` on `SubprobMeasure`. -/
theorem continuous_subprobMeasure_mass_real :
    Continuous (fun μ : SubprobMeasure ↦ (μ.1.mass : ℝ)) :=
  NNReal.continuous_coe.comp (continuous_finiteMeasure_mass.comp continuous_subtype_val)

/-- Closedness of `{μ : FiniteMeasure ℝ | μ.mass ≤ 1}` in `FiniteMeasure ℝ`. -/
theorem isClosed_mass_le_one : IsClosed {μ : FiniteMeasure ℝ | μ.mass ≤ 1} :=
  isClosed_le continuous_finiteMeasure_mass continuous_const

/-- `SubprobMeasure` is a Polish space in the narrow topology. -/
scoped instance instPolishSpaceSubprobMeasure : PolishSpace SubprobMeasure :=
  isClosed_mass_le_one.polishSpace

/-- Polish, Borel, second-countable, and pseudometrizable synthesis on `SubprobMeasure`. -/
theorem polish_borel_subprobMeasure :
    PolishSpace SubprobMeasure ∧ BorelSpace SubprobMeasure ∧
      SecondCountableTopology SubprobMeasure ∧ PseudoMetrizableSpace SubprobMeasure :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma isProbabilityMeasure_subprobCemeteryRaw (μ : SubprobMeasure) :
    IsProbabilityMeasure ((μ.1 : Measure ℝ).map Sum.inl +
      ENNReal.ofReal (1 - (μ.1.mass : ℝ)) • Measure.dirac (Sum.inr ())) := ⟨by
  rw [add_apply, Measure.map_apply measurable_inl MeasurableSet.univ, preimage_univ, smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one, ← FiniteMeasure.ennreal_mass]
  have hm_le : (μ.1.mass : ℝ) ≤ 1 := mod_cast μ.2
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _)
    (sub_nonneg.mpr hm_le), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Map `μ : SubprobMeasure` to `ProbabilityMeasure (ℝ ⊕ Unit)` with cemetery mass `1 - μ(ℝ)`. -/
def subprobToSumProba (μ : SubprobMeasure) : ProbabilityMeasure (ℝ ⊕ Unit) :=
  ⟨(μ.1 : Measure ℝ).map Sum.inl +
      ENNReal.ofReal (1 - (μ.1.mass : ℝ)) • Measure.dirac (Sum.inr ()),
    isProbabilityMeasure_subprobCemeteryRaw μ⟩

/-- Underlying `Measure (ℝ ⊕ Unit)` of `subprobToSumProba μ`. -/
@[simp, grind =]
theorem toMeasure_subprobToSumProba (μ : SubprobMeasure) :
    (subprobToSumProba μ : Measure (ℝ ⊕ Unit)) = (μ.1 : Measure ℝ).map Sum.inl +
      ENNReal.ofReal (1 - (μ.1.mass : ℝ)) • Measure.dirac (Sum.inr ()) := by rfl

/-- Pull back `π : ProbabilityMeasure (ℝ ⊕ Unit)` along `Sum.inl` into `SubprobMeasure`. -/
def sumProbaToSubprob (π : ProbabilityMeasure (ℝ ⊕ Unit)) : SubprobMeasure :=
  ⟨π.toFiniteMeasure.comap Sum.inl,
    (FiniteMeasure.mass_comap_le Sum.inl π.toFiniteMeasure).trans_eq π.mass_toFiniteMeasure⟩

/-- Underlying `Measure ℝ` of `(sumProbaToSubprob π).1`. -/
@[simp, grind =]
theorem toMeasure_sumProbaToSubprob (π : ProbabilityMeasure (ℝ ⊕ Unit)) :
    ((sumProbaToSubprob π).1 : Measure ℝ) = (π : Measure (ℝ ⊕ Unit)).comap Sum.inl := by rfl

private lemma measurableEmbedding_inl_real : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ Unit) :=
  Topology.IsClosedEmbedding.inl.measurableEmbedding

private lemma sumProbaToSubprob_left_inv (μ : SubprobMeasure) :
    sumProbaToSubprob (subprobToSumProba μ) = μ := by
  apply Subtype.ext; apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq; intro s hs
  rw [toMeasure_sumProbaToSubprob, measurableEmbedding_inl_real.comap_apply,
    toMeasure_subprobToSumProba, add_apply,
    Measure.map_apply measurable_inl (measurableEmbedding_inl_real.measurableSet_image.mpr hs),
    preimage_image_eq s Sum.inl_injective, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableEmbedding_inl_real.measurableSet_image.mpr hs)]
  simp [show (Sum.inr () : ℝ ⊕ Unit) ∉ Sum.inl '' s by simp]

private lemma subprobToSumProba_right_inv (π : ProbabilityMeasure (ℝ ⊕ Unit)) :
    subprobToSumProba (sumProbaToSubprob π) = π := by
  apply ProbabilityMeasure.toMeasure_injective; ext B hB
  have h_inr : MeasurableSet ({Sum.inr ()} : Set (ℝ ⊕ Unit)) := isClosed_singleton.measurableSet
  have h_mass : (((sumProbaToSubprob π).1.mass : ℝ≥0) : ℝ≥0∞) =
      (π : Measure (ℝ ⊕ Unit)) (range Sum.inl) := by
    rw [FiniteMeasure.ennreal_mass, toMeasure_sumProbaToSubprob,
      measurableEmbedding_inl_real.comap_apply, image_univ]
  have h_disj : Disjoint (range (Sum.inl : ℝ → ℝ ⊕ Unit)) {Sum.inr ()} := by
    rw [disjoint_singleton_right]; simp
  have h_cem : ENNReal.ofReal (1 - ((sumProbaToSubprob π).1.mass : ℝ)) =
      (π : Measure (ℝ ⊕ Unit)) {Sum.inr ()} := by
    have hm_le : ((sumProbaToSubprob π).1.mass : ℝ) ≤ 1 := mod_cast (sumProbaToSubprob π).2
    refine (ENNReal.add_left_inj (measure_ne_top (π : Measure (ℝ ⊕ Unit)) (range Sum.inl))).mp ?_
    rw [add_comm, ← h_mass, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (sub_nonneg.mpr hm_le), add_sub_cancel,
      ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal, h_mass,
      add_comm ((π : Measure (ℝ ⊕ Unit)) {Sum.inr ()}), ← measure_union h_disj h_inr,
      show range (Sum.inl : ℝ → ℝ ⊕ Unit) ∪ {Sum.inr ()} = univ by ext (x | ⟨⟩) <;> simp,
      measure_univ]
  rw [toMeasure_subprobToSumProba, add_apply, Measure.map_apply measurable_inl hB,
    toMeasure_sumProbaToSubprob, measurableEmbedding_inl_real.comap_apply,
    image_preimage_eq_inter_range, smul_apply, smul_eq_mul, h_cem, Measure.dirac_apply' _ hB]
  conv_rhs => rw [show B = (B ∩ range Sum.inl) ∪ (B ∩ {Sum.inr ()}) by ext (x | ⟨⟩) <;> simp,
    measure_union (h_disj.mono inter_subset_right inter_subset_right) (hB.inter h_inr)]
  congr 1; by_cases hinr : (Sum.inr () : ℝ ⊕ Unit) ∈ B
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hinr)]; simp [hinr]
  · rw [show B ∩ {Sum.inr ()} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun z hz ↦ hinr (hz.2 ▸ hz.1)]; simp [hinr]

/-- Bochner integral against `subprobToSumProba μ` decomposes into `ℝ` plus cemetery mass. -/
theorem integral_subprobToSumProba (μ : SubprobMeasure) (g : (ℝ ⊕ Unit) →ᵇ ℝ) :
    ∫ z, g z ∂(subprobToSumProba μ : Measure (ℝ ⊕ Unit)) =
      (∫ x, g (Sum.inl x) ∂(μ.1 : Measure ℝ)) + (1 - (μ.1.mass : ℝ)) * g (Sum.inr ()) := by
  let m₁ : Measure (ℝ ⊕ Unit) := (μ.1 : Measure ℝ).map Sum.inl
  let m₂ : Measure (ℝ ⊕ Unit) := ENNReal.ofReal (1 - (μ.1.mass : ℝ)) • Measure.dirac (Sum.inr ())
  have hm_le : (μ.1.mass : ℝ) ≤ 1 := mod_cast μ.2
  have _ : IsFiniteMeasure m₂ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    exact ENNReal.ofReal_lt_top⟩
  rw [toMeasure_subprobToSumProba, integral_add_measure (g.integrable m₁) (g.integrable m₂),
    integral_map measurable_inl.aemeasurable g.continuous.aestronglyMeasurable,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hm_le),
    smul_eq_mul]

private lemma continuous_subprobToSumProba : Continuous subprobToSumProba := by
  rw [continuous_iff_continuousAt]; intro μ₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
  simp_rw [integral_subprobToSumProba]
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp continuous_subtype_val.continuousAt)
    (g.compContinuous ⟨Sum.inl, continuous_inl⟩)).add
    ((tendsto_const_nhds.sub continuous_subprobMeasure_mass_real.continuousAt).mul
      tendsto_const_nhds)

private lemma continuous_sumProbaToSubprob : Continuous sumProbaToSubprob := by
  rw [continuous_iff_continuousAt]; intro π₀
  rw [ContinuousAt, tendsto_subtype_rng, FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  let fExt : (ℝ ⊕ Unit) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨Sum.elim f (fun _ ↦ 0), f.continuous.sumElim continuous_const⟩ (2 * ‖f‖) fun z₁ z₂ ↦ by
      have hbd : ∀ z : ℝ ⊕ Unit, |Sum.elim (⇑f) (fun _ ↦ (0 : ℝ)) z| ≤ ‖f‖ := by
        rintro (x | ⟨⟩); · simpa only [Sum.elim_inl, Real.norm_eq_abs] using f.norm_coe_le_norm x
        · simp
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      constructor <;> linarith [abs_le.mp (hbd z₁), abs_le.mp (hbd z₂)]
  have hint_eq (π : ProbabilityMeasure (ℝ ⊕ Unit)) :
      ∫ x, f x ∂((sumProbaToSubprob π).1 : Measure ℝ) = ∫ z, fExt z ∂(π : Measure (ℝ ⊕ Unit)) := by
    have h := integral_subprobToSumProba (sumProbaToSubprob π) fExt
    rw [subprobToSumProba_right_inv π] at h
    change _ = (∫ x, f x ∂((sumProbaToSubprob π).1 : Measure ℝ)) + _ * 0 at h
    linarith
  simp_rw [hint_eq]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) fExt

/-- Canonical homeomorphism `ℳ_{≤ 1} ≃ₜ ProbabilityMeasure (ℝ ⊕ Unit)`. -/
def subprobHomeomorphSumProba : SubprobMeasure ≃ₜ ProbabilityMeasure (ℝ ⊕ Unit) where
  toFun := subprobToSumProba
  invFun := sumProbaToSubprob
  left_inv := sumProbaToSubprob_left_inv
  right_inv := subprobToSumProba_right_inv
  continuous_toFun := continuous_subprobToSumProba
  continuous_invFun := continuous_sumProbaToSubprob

/-- Borel measurability of `subprobHomeomorphSumProba`. -/
theorem measurable_subprobHomeomorphSumProba : Measurable subprobHomeomorphSumProba :=
  subprobHomeomorphSumProba.continuous.measurable

/-- Borel measurability of `subprobHomeomorphSumProba.symm`. -/
theorem measurable_subprobHomeomorphSumProba_symm : Measurable subprobHomeomorphSumProba.symm :=
  subprobHomeomorphSumProba.symm.continuous.measurable

/-- Canonical Borel measurable equivalence `SubprobMeasure ≃ᵐ ProbabilityMeasure (ℝ ⊕ Unit)`. -/
def subprobMeasurableEquivSumProba : SubprobMeasure ≃ᵐ ProbabilityMeasure (ℝ ⊕ Unit) where
  toEquiv := subprobHomeomorphSumProba.toEquiv
  measurable_toFun := measurable_subprobHomeomorphSumProba
  measurable_invFun := measurable_subprobHomeomorphSumProba_symm

end SubprobSpace

/-! ### 2. Sub-probability Moran process and limiting scalar-manifold embedding -/

section MoranSubprobProcess

/-- Total mass of `subprobFromWeights r w hw_nn hw_sum` equals `Real.toNNReal (∑' k, w k)`. -/
theorem mass_subprobFromWeights (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) :
    (subprobFromWeights r w hw_nn hw_sum).mass = Real.toNNReal (∑' k, w k) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, subprobFromWeights_apply _ _ _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]; rfl

/-- Package `subprobFromWeights` as a `SubprobMeasure` whenever `∑' k, w k ≤ 1`. -/
def subprobFromWeightsSubprob (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_le : ∑' k, w k ≤ 1) : SubprobMeasure :=
  ⟨subprobFromWeights r w hw_nn hw_sum, by
    rw [mass_subprobFromWeights]; exact Real.toNNReal_le_one.mpr hw_le⟩

/-- Coercion of `subprobFromWeightsSubprob` to `FiniteMeasure ℝ`. -/
@[simp, grind =]
theorem val_subprobFromWeightsSubprob (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_le : ∑' k, w k ≤ 1) :
    (subprobFromWeightsSubprob r w hw_nn hw_sum hw_le : FiniteMeasure ℝ) =
      subprobFromWeights r w hw_nn hw_sum := by rfl

/-- Empirical sub-probability measure `Y^N(σ)` packaged in `SubprobMeasure`. -/
def configSubprob (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) : SubprobMeasure :=
  ⟨configMeasure N R σ, by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_one]
    exact configMeasure_univ_le_one N R σ⟩

/-- Coercion of `configSubprob N R σ` to `FiniteMeasure ℝ`. -/
@[simp, grind =]
theorem val_configSubprob (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    (configSubprob N R σ : FiniteMeasure ℝ) = configMeasure N R σ := by rfl

/-- Identification of `configSubprob N R σ` with `subprobFromWeightsSubprob` on `configCoord`. -/
theorem configSubprob_eq_subprobFromWeights {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (σ : MoranConfig N) :
    configSubprob N R σ =
      subprobFromWeightsSubprob r (configCoord r N R σ) (configCoord_nonneg r N R σ)
        (summable_configCoord hr_inj N R σ) (by
          rw [tsum_eq_sum fun k hk ↦ configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hk]
          exact sum_configCoord_activeSupport_le_one hr_inj hR σ) := by
  apply Subtype.ext; rw [val_configSubprob, val_subprobFromWeightsSubprob,
    configMeasure_eq_subprobFromWeights_configCoord hr_inj hR σ]

/-- Empirical sub-probability process `Y^N(t)` valued in `SubprobMeasure`. -/
def moranSubprobProcess (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : SubprobMeasure :=
  configSubprob N R (moranPath N t ω)

/-- Definitional expansion of `moranSubprobProcess`. -/
theorem moranSubprobProcess_def (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranSubprobProcess N R t ω = configSubprob N R (moranPath N t ω) := by rfl

/-- Coercion of `moranSubprobProcess` to `FiniteMeasure ℝ` is `moranMeasureProcess`. -/
@[simp, grind =]
theorem val_moranSubprobProcess (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    (moranSubprobProcess N R t ω : FiniteMeasure ℝ) = moranMeasureProcess N R t ω := by
  rw [moranSubprobProcess_def, val_configSubprob, moranMeasureProcess_def]

/-- Evaluation of `moranSubprobProcess` at `t = 0`. -/
@[simp, grind =]
theorem moranSubprobProcess_zero (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranSubprobProcess N R 0 ω = configSubprob N R (ω.2 0) := by
  rw [moranSubprobProcess_def, moranPath_zero]

/-- Joint Borel measurability of `(t, ω) ↦ moranSubprobProcess N R t ω`. -/
theorem measurable_moranSubprobProcess (N : ℕ) (R : ℕ → ℝ) :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦
      moranSubprobProcess N R p.1 p.2) := by
  simp_rw [moranSubprobProcess_def]
  exact (Measurable.of_discrete (f := configSubprob N R)).comp (measurable_moranPath N)

/-- Fixed-time measurability of `ω ↦ moranSubprobProcess N R t ω`. -/
theorem measurable_moranSubprobProcess_eval (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0) :
    Measurable (moranSubprobProcess N R t) :=
  (Measurable.of_discrete (f := configSubprob N R)).comp (measurable_moranPath_eval N t)

/-- Every sample path of `moranSubprobProcess` is càdlàg in `SubprobMeasure`. -/
theorem isCadlag_moranSubprobProcess (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ moranSubprobProcess N R t ω) := by
  simpa only [moranSubprobProcess_def] using isCadlag_comp_moranPath N (configSubprob N R) ω

/-- Total mass of `rateLawFiniteMeasure μ r` equals `1`. -/
@[simp, grind =]
theorem mass_rateLawFiniteMeasure (μ : PMF ℕ) (r : ℕ → ℝ) :
    (rateLawFiniteMeasure μ r).mass = 1 := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, toMeasure_rateLawFiniteMeasure, measure_univ, ENNReal.coe_one]

/-- Limiting submanifold embedding `s ↦ s • P` from `unitInterval` into `SubprobMeasure`. -/
def limitingSubprobOfScalar (μ : PMF ℕ) (r : ℕ → ℝ) (s : unitInterval) : SubprobMeasure :=
  ⟨Real.toNNReal (s : ℝ) • rateLawFiniteMeasure μ r, by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_smul,
      toMeasure_rateLawFiniteMeasure, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one, ENNReal.coe_one]
    exact ENNReal.ofReal_le_one.mpr s.2.2⟩

/-- Definitional expansion of `limitingSubprobOfScalar`. -/
theorem limitingSubprobOfScalar_def (μ : PMF ℕ) (r : ℕ → ℝ) (s : unitInterval) :
    (limitingSubprobOfScalar μ r s : FiniteMeasure ℝ) =
      Real.toNNReal (s : ℝ) • rateLawFiniteMeasure μ r := by rfl

/-- Coercion of `limitingSubprobOfScalar μ r s` to `Measure ℝ`. -/
@[simp, grind =]
theorem toMeasure_limitingSubprobOfScalar (μ : PMF ℕ) (r : ℕ → ℝ) (s : unitInterval) :
    ((limitingSubprobOfScalar μ r s : FiniteMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (s : ℝ) • rateLaw μ r := by
  rw [limitingSubprobOfScalar_def, FiniteMeasure.toMeasure_smul, toMeasure_rateLawFiniteMeasure]
  ext A _; simp [ENNReal.ofReal]

/-- Exact mass `(limitingSubprobOfScalar μ r s).1.mass = Real.toNNReal (s : ℝ)`. -/
@[simp, grind =]
theorem mass_limitingSubprobOfScalar (μ : PMF ℕ) (r : ℕ → ℝ) (s : unitInterval) :
    (limitingSubprobOfScalar μ r s).1.mass = Real.toNNReal (s : ℝ) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, toMeasure_limitingSubprobOfScalar, smul_apply, measure_univ,
    smul_eq_mul, mul_one]; rfl

/-- Identification of `limitingSubprobOfScalar μ r s` with `subprobFromWeightsSubprob`. -/
theorem limitingSubprobOfScalar_eq_subprobFromWeights (μ : PMF ℕ) (r : ℕ → ℝ) (s : unitInterval) :
    limitingSubprobOfScalar μ r s =
      subprobFromWeightsSubprob r (fun k ↦ (s : ℝ) * (μ k).toReal)
        (fun _ ↦ mul_nonneg s.2.1 ENNReal.toReal_nonneg)
        (((ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable).mul_left (s : ℝ)) (by
          have hp : HasSum (fun k ↦ (μ k).toReal) 1 := by
            have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
            rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe,
              ENNReal.toReal_one] at h
          rw [tsum_mul_left, hp.tsum_eq, mul_one]; exact s.2.2) := by
  apply Subtype.ext; rw [val_subprobFromWeightsSubprob, subprobFromWeights_smul_rateLaw μ r s.2.1,
    limitingSubprobOfScalar_def]

/-- Continuity of `limitingSubprobOfScalar μ r : unitInterval → SubprobMeasure`. -/
@[fun_prop]
theorem continuous_limitingSubprobOfScalar (μ : PMF ℕ) (r : ℕ → ℝ) :
    Continuous (limitingSubprobOfScalar μ r) := by
  rw [continuous_iff_continuousAt]; intro s₀
  rw [ContinuousAt, tendsto_subtype_rng, FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hint (s : unitInterval) :
      ∫ x, f x ∂((limitingSubprobOfScalar μ r s : FiniteMeasure ℝ) : Measure ℝ) =
        (s : ℝ) * ∫ x, f x ∂(rateLaw μ r) := by
    rw [toMeasure_limitingSubprobOfScalar, integral_smul_measure, ENNReal.toReal_ofReal s.2.1,
      smul_eq_mul]
  simp_rw [hint]; exact continuous_subtype_val.continuousAt.mul tendsto_const_nhds

end MoranSubprobProcess

/-! ### 3. Total-variation / Lévy–Prokhorov bounds, `ℓ²`-to-`ℓ¹` tightness, and MZ transfer -/

section LevyProkhorovAndTightnessBridge

/-- Compatible pseudometric on `ℝ ⊕ Unit` scoped to `Papers.arxiv_2402_01333`. -/
scoped instance instPseudoMetricSpaceRealSumUnit : PseudoMetricSpace (ℝ ⊕ Unit) :=
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ℝ ⊕ Unit)

/-- Setwise total-variation bound between discrete cemetery-augmented sub-probabilities. -/
theorem subprobToSumProba_subprobFromWeights_le (r : ℕ → ℝ)
    {w₁ w₂ : ℕ → ℝ} (hw₁_nn : ∀ k, 0 ≤ w₁ k) (hw₁_sum : Summable w₁) (hw₁_le : ∑' k, w₁ k ≤ 1)
    (hw₂_nn : ∀ k, 0 ≤ w₂ k) (hw₂_sum : Summable w₂) (hw₂_le : ∑' k, w₂ k ≤ 1)
    {B : Set (ℝ ⊕ Unit)} (hB : MeasurableSet B) :
    (subprobToSumProba (subprobFromWeightsSubprob r w₁ hw₁_nn hw₁_sum hw₁_le) :
        Measure (ℝ ⊕ Unit)) B ≤
      (subprobToSumProba (subprobFromWeightsSubprob r w₂ hw₂_nn hw₂_sum hw₂_le) :
        Measure (ℝ ⊕ Unit)) B + ENNReal.ofReal (∑' k, |w₁ k - w₂ k|) := by
  classical
  set A : Set ℝ := Sum.inl ⁻¹' B
  have hA : MeasurableSet A := measurable_inl hB
  have hdiff_sum : Summable (fun k ↦ |w₁ k - w₂ k|) := (hw₁_sum.sub hw₂_sum).abs
  have hdiff_nn : 0 ≤ ∑' k, |w₁ k - w₂ k| := tsum_nonneg fun _ ↦ abs_nonneg _
  have hin_sum (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_s : Summable w) :
      Summable (fun k ↦ if r k ∈ A then w k else 0) :=
    hw_s.of_nonneg_of_le (fun k ↦ by split_ifs; exacts [hw_nn k, le_rfl])
      (fun k ↦ by split_ifs; exacts [le_rfl, hw_nn k])
  have hout_sum (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_s : Summable w) :
      Summable (fun k ↦ if r k ∈ A then 0 else w k) :=
    hw_s.of_nonneg_of_le (fun k ↦ by split_ifs; exacts [le_rfl, hw_nn k])
      (fun k ↦ by split_ifs; exacts [hw_nn k, le_rfl])
  have hmap_eq (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_s : Summable w) :
      ((subprobFromWeights r w hw_nn hw_s : Measure ℝ).map Sum.inl) B =
        ENNReal.ofReal (∑' k, if r k ∈ A then w k else 0) := by
    rw [Measure.map_apply measurable_inl hB, subprobFromWeights_apply _ _ _ _ hA,
      tsum_congr (fun k ↦ show ENNReal.ofReal (w k) * A.indicator 1 (r k) =
        ENNReal.ofReal (if r k ∈ A then w k else 0) by by_cases hk : r k ∈ A <;> simp [hk]),
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs; exacts [hw_nn k, le_rfl])
        (hin_sum w hw_nn hw_s)]
  have hmass_real (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_s : Summable w) :
      ((subprobFromWeights r w hw_nn hw_s).mass : ℝ) = ∑' k, w k := by
    rw [mass_subprobFromWeights]; exact Real.coe_toNNReal _ (tsum_nonneg hw_nn)
  rw [toMeasure_subprobToSumProba, toMeasure_subprobToSumProba, add_apply, add_apply,
    val_subprobFromWeightsSubprob, val_subprobFromWeightsSubprob, hmap_eq w₁ hw₁_nn hw₁_sum,
    hmap_eq w₂ hw₂_nn hw₂_sum, hmass_real w₁ hw₁_nn hw₁_sum, hmass_real w₂ hw₂_nn hw₂_sum,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hB]
  by_cases hinr : (Sum.inr () : ℝ ⊕ Unit) ∈ B
  · simp only [indicator_of_mem hinr, Pi.one_apply, mul_one]
    have hcomb (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_s : Summable w) (hw_l : ∑' k, w k ≤ 1) :
        ENNReal.ofReal (∑' k, if r k ∈ A then w k else 0) + ENNReal.ofReal (1 - ∑' k, w k) =
          ENNReal.ofReal (1 - ∑' k, if r k ∈ A then 0 else w k) := by
      rw [← ENNReal.ofReal_add (tsum_nonneg fun k ↦ by split_ifs; exacts [hw_nn k, le_rfl])
        (sub_nonneg.mpr hw_l)]; congr 1
      have hsp := (Summable.tsum_add (hin_sum w hw_nn hw_s) (hout_sum w hw_nn hw_s)).symm.trans
        (tsum_congr fun k ↦ show (if r k ∈ A then w k else 0) + (if r k ∈ A then 0 else w k) = w k
          by split_ifs <;> simp)
      linarith
    have hle1 : (∑' k, if r k ∈ A then 0 else w₂ k) ≤ 1 := by
      refine ((hout_sum w₂ hw₂_nn hw₂_sum).tsum_le_tsum (fun k ↦ ?_) hw₂_sum).trans hw₂_le
      split_ifs; exacts [hw₂_nn k, le_rfl]
    rw [hcomb w₁ hw₁_nn hw₁_sum hw₁_le, hcomb w₂ hw₂_nn hw₂_sum hw₂_le,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hle1) hdiff_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt_out (k : ℕ) : (if r k ∈ A then 0 else w₂ k) - (if r k ∈ A then 0 else w₁ k) ≤
        |w₁ k - w₂ k| := by
      split_ifs
      · simp
      · linarith [neg_abs_le (w₁ k - w₂ k)]
    have hts := ((hout_sum w₂ hw₂_nn hw₂_sum).sub (hout_sum w₁ hw₁_nn hw₁_sum)).tsum_le_tsum
      hpt_out hdiff_sum
    rw [Summable.tsum_sub (hout_sum w₂ hw₂_nn hw₂_sum) (hout_sum w₁ hw₁_nn hw₁_sum)] at hts
    linarith
  · simp only [indicator_of_notMem hinr, mul_zero, add_zero]
    rw [← ENNReal.ofReal_add (tsum_nonneg fun k ↦ by split_ifs; exacts [hw₂_nn k, le_rfl]) hdiff_nn]
    have hpt_in (k : ℕ) : (if r k ∈ A then w₁ k else 0) ≤
        (if r k ∈ A then w₂ k else 0) + |w₁ k - w₂ k| := by
      split_ifs
      · linarith [le_abs_self (w₁ k - w₂ k)]
      · simp
    exact ENNReal.ofReal_le_ofReal (((hin_sum w₁ hw₁_nn hw₁_sum).tsum_le_tsum hpt_in
      ((hin_sum w₂ hw₂_nn hw₂_sum).add hdiff_sum)).trans_eq
      (Summable.tsum_add (hin_sum w₂ hw₂_nn hw₂_sum) hdiff_sum))

/-- Lévy–Prokhorov distance bound `levyProkhorovDist π₁ π₂ ≤ ∑' k, |w₁ k - w₂ k|`. -/
theorem levyProkhorovDist_subprobToSumProba_le (r : ℕ → ℝ)
    {w₁ w₂ : ℕ → ℝ} (hw₁_nn : ∀ k, 0 ≤ w₁ k) (hw₁_sum : Summable w₁) (hw₁_le : ∑' k, w₁ k ≤ 1)
    (hw₂_nn : ∀ k, 0 ≤ w₂ k) (hw₂_sum : Summable w₂) (hw₂_le : ∑' k, w₂ k ≤ 1) :
    levyProkhorovDist
      (subprobToSumProba (subprobFromWeightsSubprob r w₁ hw₁_nn hw₁_sum hw₁_le) :
        Measure (ℝ ⊕ Unit))
      (subprobToSumProba (subprobFromWeightsSubprob r w₂ hw₂_nn hw₂_sum hw₂_le) :
        Measure (ℝ ⊕ Unit)) ≤ ∑' k, |w₁ k - w₂ k| := by
  have hδ_nn : 0 ≤ ∑' k, |w₁ k - w₂ k| := tsum_nonneg fun _ ↦ abs_nonneg _
  refine levyProkhorovDist_le_of_forall_le _ _ hδ_nn fun ε B hε hB ↦
    (subprobToSumProba_subprobFromWeights_le r hw₁_nn hw₁_sum hw₁_le hw₂_nn hw₂_sum hw₂_le hB).trans
      (add_le_add (measure_mono (Metric.self_subset_thickening (lt_of_le_of_lt hδ_nn hε) B))
        (ENNReal.ofReal_le_ofReal hε.le))

private lemma sum_abs_range_le_sqrt_mul_sqrt (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, |a k| ≤
      Real.sqrt (K : ℝ) * Real.sqrt (∑ k ∈ Finset.range K, (a k) ^ 2) := by
  have h0 : 0 ≤ ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, (|a j| - |a k|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, (|a j| - |a k|) ^ 2) =
      2 * ((K : ℝ) * (∑ k ∈ Finset.range K, (a k) ^ 2) - (∑ k ∈ Finset.range K, |a k|) ^ 2) := by
    have hpt (j k : ℕ) : (|a j| - |a k|) ^ 2 = (a j) ^ 2 - 2 * (|a j| * |a k|) + (a k) ^ 2 := by
      linarith [sub_sq |a j| |a k|, sq_abs (a j), sq_abs (a k)]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg K)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma tsum_nat_add_eq_subtype_ge (f : ℕ → ℝ) (K : ℕ) :
    (∑' m : ℕ, f (m + K)) = ∑' k : {k : ℕ // K ≤ k}, f k.1 :=
  Equiv.tsum_eq ⟨fun m ↦ ⟨m + K, Nat.le_add_left K m⟩, fun k ↦ k.1 - K,
    fun m ↦ Nat.add_sub_cancel m K, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
    (fun k : {k : ℕ // K ≤ k} ↦ f k.1)

/-- **`ℓ²`-to-`ℓ¹` tightness bound on `0 ≤ w k ≤ empWeight r N R k`**. -/
theorem tsum_abs_sub_smul_rateWeight_le (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k ∧ w k ≤ empWeight r N R k)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    ∑' k, |w k - s * (μ k).toReal| ≤
      Real.sqrt (K : ℝ) * Real.sqrt (∑' k, (w k - s * (μ k).toReal) ^ 2) +
        (∑' k, |empWeight r N R k - (μ k).toReal|) +
        2 * ∑' k : {k : ℕ // K ≤ k}, (μ k.1).toReal := by
  have hemp_sum : Summable (empWeight r N R) :=
    summable_of_ne_finset_zero (s := activeSupport r N R) fun k hk ↦
      empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk
  have hw_sum : Summable w := hemp_sum.of_nonneg_of_le (fun k ↦ (hw k).1) (fun k ↦ (hw k).2)
  have hμ_sum : Summable (fun k ↦ (μ k).toReal) :=
    (ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable
  have hl1_sum : Summable (fun k ↦ |w k - s * (μ k).toReal|) := (hw_sum.sub (hμ_sum.mul_left s)).abs
  have hemp_diff_sum : Summable (fun k ↦ |empWeight r N R k - (μ k).toReal|) :=
    (hemp_sum.sub hμ_sum).abs
  have hl2_sum : Summable (fun k ↦ (w k - s * (μ k).toReal) ^ 2) := by
    refine (hl1_sum.mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hw1 : w k ≤ 1 := (hw k).2.trans (empWeight_le_one r N R k)
    have hμ1 : (μ k).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one k)
    have habs : |w k - s * (μ k).toReal| ≤ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hw k).1, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ENNReal.toReal_nonneg]
      nlinarith [hs.2, (ENNReal.toReal_nonneg : 0 ≤ (μ k).toReal)])
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  rw [← Summable.sum_add_tsum_nat_add K hl1_sum]
  have hhead := (sum_abs_range_le_sqrt_mul_sqrt (fun k ↦ w k - s * (μ k).toReal) K).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hl2_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_nonneg _))
  have hpt (m : ℕ) : |w (m + K) - s * (μ (m + K)).toReal| ≤
      |empWeight r N R (m + K) - (μ (m + K)).toReal| + 2 * (μ (m + K)).toReal := by
    have h1 := (abs_sub (w (m + K)) (s * (μ (m + K)).toReal)).trans_eq (by
      rw [abs_of_nonneg (hw _).1, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ENNReal.toReal_nonneg])
    linarith [(hw (m + K)).2, le_abs_self (empWeight r N R (m + K) - (μ (m + K)).toReal),
      mul_le_of_le_one_left (ENNReal.toReal_nonneg : 0 ≤ (μ (m + K)).toReal) hs.2]
  have hs_t1 := (summable_nat_add_iff K).mpr hemp_diff_sum
  have hs_t2 := (summable_nat_add_iff K).mpr hμ_sum
  have hts := ((summable_nat_add_iff K).mpr hl1_sum).tsum_le_tsum hpt (hs_t1.add (hs_t2.mul_left 2))
  rw [Summable.tsum_add hs_t1 (hs_t2.mul_left 2), tsum_mul_left,
    tsum_nat_add_eq_subtype_ge (fun k ↦ (μ k).toReal) K] at hts
  have hdrop : (∑' m : ℕ, |empWeight r N R (m + K) - (μ (m + K)).toReal|) ≤
      ∑' k, |empWeight r N R k - (μ k).toReal| := by
    rw [← Summable.sum_add_tsum_nat_add K hemp_diff_sum]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  linarith

private lemma integrable_l1_configCoord (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {σ : Ω → MoranConfig N} (hσ : Measurable σ)
    {s : Ω → unitInterval} (hs : Measurable s) :
    Integrable (fun ω ↦ ∑' k, |configCoord r N R (σ ω) k - (s ω : ℝ) * (μ k).toReal|) P := by
  have hμ_has : HasSum (fun k ↦ (μ k).toReal) 1 := by
    have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h
  have hc : Continuous (fun p : MoranConfig N × unitInterval ↦
      ∑' k, |configCoord r N R p.1 k - (p.2 : ℝ) * (μ k).toReal|) := by
    refine continuous_prod_of_discrete_left.mpr fun τ ↦
      continuous_tsum (fun k ↦ by fun_prop) ((summable_configCoord hr_inj N R τ).add
        hμ_has.summable) fun k u ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (configCoord_nonneg r N R τ k), abs_mul, abs_of_nonneg u.2.1,
      abs_of_nonneg ENNReal.toReal_nonneg]
    linarith [mul_le_of_le_one_left (ENNReal.toReal_nonneg : 0 ≤ (μ k).toReal) u.2.2]
  refine Integrable.of_bound (hc.measurable.comp (hσ.prodMk hs)).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
  have hw_sum := summable_configCoord hr_inj N R (σ ω)
  have hpt (k : ℕ) : |configCoord r N R (σ ω) k - (s ω : ℝ) * (μ k).toReal| ≤
      configCoord r N R (σ ω) k + (μ k).toReal := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (configCoord_nonneg r N R _ k), abs_mul, abs_of_nonneg (s ω).2.1,
      abs_of_nonneg ENNReal.toReal_nonneg]
    linarith [mul_le_of_le_one_left (ENNReal.toReal_nonneg : 0 ≤ (μ k).toReal) (s ω).2.2])
  calc ∑' k, |configCoord r N R (σ ω) k - (s ω : ℝ) * (μ k).toReal|
      ≤ (∑' k, configCoord r N R (σ ω) k) + ∑' k, (μ k).toReal :=
        ((hw_sum.sub (hμ_has.summable.mul_left _)).abs.tsum_le_tsum hpt
          (hw_sum.add hμ_has.summable)).trans_eq (Summable.tsum_add hw_sum hμ_has.summable)
    _ ≤ 1 + 1 := add_le_add (by
        rw [tsum_eq_sum fun k hk ↦ configCoord_eq_zero_of_not_mem_activeSupport hr_inj (σ ω) hk]
        exact sum_configCoord_activeSupport_le_one hr_inj hR (σ ω)) hμ_has.tsum_eq.le
    _ = 2 := by norm_num

/-- **Uniform-on-compacts `ℓ²`-to-`ℓ¹` expectation bridge**. -/
theorem tendstoUniformlyOn_tsum_abs_of_lp2 (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {R : ℕ → ℝ} (hR_range : ∀ i, R i ∈ Set.range r)
    (hl1_emp : Tendsto (fun N ↦ ∑' k, |empWeight r N R k - (μ k).toReal|) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {σ_N : ∀ N, ℝ≥0 → Ω N → MoranConfig N} (hσ : ∀ N, Measurable (Function.uncurry (σ_N N)))
    {s_N : ∀ N, ℝ≥0 → Ω N → unitInterval} (hs : ∀ N, Measurable (Function.uncurry (s_N N)))
    {C : Set ℝ≥0}
    (hlp2 : TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp hr_inj N R (σ_N N t ω) -
      (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(P N)) (fun _ ↦ 0) atTop C) :
    TendstoUniformlyOn (fun N t ↦ ∫ ω, (∑' k, |configCoord r N R (σ_N N t ω) k -
      (s_N N t ω : ℝ) * (μ k).toReal|) ∂(P N)) (fun _ ↦ 0) atTop C := by
  rw [Metric.tendstoUniformlyOn_iff] at hlp2 ⊢; intro ε hε
  have hμ_has : HasSum (fun k ↦ (μ k).toReal) 1 := by
    have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h
  have htail_tend : Tendsto (fun K : ℕ ↦ 2 * ∑' k : {k : ℕ // K ≤ k}, (μ k.1).toReal)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ 1 - ∑ k ∈ Finset.range K, (μ k).toReal) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hμ_has.tendsto_sum_nat
    have h2 : (fun K : ℕ ↦ 2 * ∑' k : {k : ℕ // K ≤ k}, (μ k.1).toReal) =
        fun K : ℕ ↦ 2 * (1 - ∑ k ∈ Finset.range K, (μ k).toReal) := funext fun K ↦ by
      rw [← tsum_nat_add_eq_subtype_ge (fun k ↦ (μ k).toReal) K]
      have hsp := Summable.sum_add_tsum_nat_add K hμ_has.summable
      rw [hμ_has.tsum_eq] at hsp; congr 1; linarith
    simpa only [h2, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
  obtain ⟨K, hK⟩ := (htail_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3))).exists
  filter_upwards [hl1_emp.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)),
    hlp2 _ (div_pos (by linarith : 0 < ε / 3) (by positivity : 0 < Real.sqrt (K : ℝ) + 1))]
    with N hN_emp hN_lp2 t htC
  have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
  have hσ_t : Measurable (σ_N N t) := (hσ N).comp (measurable_const.prodMk measurable_id)
  have hs_t : Measurable (s_N N t) := (hs N).comp (measurable_const.prodMk measurable_id)
  have hint_l1 := integrable_l1_configCoord μ hr_inj hR_N (P N) hσ_t hs_t
  have hc_lp2 : Continuous (fun p : MoranConfig N × unitInterval ↦
      ‖configCoordLp hr_inj N R p.1 - (p.2 : ℝ) • rateWeightLp μ‖) :=
    continuous_prod_of_discrete_left.mpr fun σ ↦
      continuous_norm.comp
        ((continuous_const (y := configCoordLp hr_inj N R σ)).sub
          ((continuous_subtype_val : Continuous fun s : unitInterval ↦ (s : ℝ)).smul
            (continuous_const (y := rateWeightLp μ))))
  have hint_lp2 : Integrable (fun ω ↦ ‖configCoordLp hr_inj N R (σ_N N t ω) -
      (s_N N t ω : ℝ) • rateWeightLp μ‖) (P N) :=
    Integrable.of_bound (hc_lp2.measurable.comp (hσ_t.prodMk hs_t)).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans (by
          have h1 := norm_configCoordLp_le_one hr_inj hR_N (σ_N N t ω)
          have h2 : ‖(s_N N t ω : ℝ) • rateWeightLp μ‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (s_N N t ω).2.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (s_N N t ω).2.2).trans
              (norm_rateWeightLp_le_one μ)
          linarith))
  set B_c : ℝ := (∑' k, |empWeight r N R k - (μ k).toReal|) +
    2 * ∑' k : {k : ℕ // K ≤ k}, (μ k.1).toReal
  have hpt_bd (ω : Ω N) : (∑' k, |configCoord r N R (σ_N N t ω) k -
      (s_N N t ω : ℝ) * (μ k).toReal|) ≤ Real.sqrt (K : ℝ) *
      ‖configCoordLp hr_inj N R (σ_N N t ω) - (s_N N t ω : ℝ) • rateWeightLp μ‖ + B_c := by
    have hnorm_eq : Real.sqrt (∑' k, (configCoord r N R (σ_N N t ω) k -
        (s_N N t ω : ℝ) * (μ k).toReal) ^ 2) =
        ‖configCoordLp hr_inj N R (σ_N N t ω) - (s_N N t ω : ℝ) • rateWeightLp μ‖ := by
      rw [lp2_norm_eq_sqrt]; congr 1
      refine tsum_congr fun k ↦ ?_
      have hcoord : (configCoordLp hr_inj N R (σ_N N t ω) -
          (s_N N t ω : ℝ) • rateWeightLp μ) k =
          configCoord r N R (σ_N N t ω) k - (s_N N t ω : ℝ) * (μ k).toReal := by
        rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          configCoordLp_apply, rateWeightLp_apply]
      rw [hcoord]
    have hle := tsum_abs_sub_smul_rateWeight_le μ hr_inj N R
      (fun k ↦ ⟨configCoord_nonneg r N R (σ_N N t ω) k,
        configCoord_le_empWeight r N R (σ_N N t ω) k⟩) (s_N N t ω).2 K
    rw [hnorm_eq, add_assoc] at hle; exact hle
  have hint_le : ∫ ω, (∑' k, |configCoord r N R (σ_N N t ω) k -
      (s_N N t ω : ℝ) * (μ k).toReal|) ∂(P N) ≤ Real.sqrt (K : ℝ) *
      (∫ ω, ‖configCoordLp hr_inj N R (σ_N N t ω) - (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(P N)) +
      B_c := by
    have hrhs_int := (hint_lp2.const_mul (Real.sqrt (K : ℝ))).add (integrable_const B_c)
    have hmono := integral_mono hint_l1 hrhs_int fun ω ↦ show _ ≤
      Real.sqrt (K : ℝ) *
        ‖configCoordLp hr_inj N R (σ_N N t ω) - (s_N N t ω : ℝ) • rateWeightLp μ‖ + B_c
      from hpt_bd ω
    have heq_rhs : ∫ ω, (Real.sqrt (K : ℝ) *
        ‖configCoordLp hr_inj N R (σ_N N t ω) - (s_N N t ω : ℝ) • rateWeightLp μ‖ + B_c) ∂(P N) =
      Real.sqrt (K : ℝ) *
        (∫ ω, ‖configCoordLp hr_inj N R (σ_N N t ω) - (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(P N)) +
      B_c := by
      rw [integral_add (hint_lp2.const_mul (Real.sqrt (K : ℝ))) (integrable_const B_c),
        integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul]
    exact hmono.trans_eq heq_rhs
  have hlp2_lt := hN_lp2 t htC
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    at hlp2_lt
  have hhead_lt : Real.sqrt (K : ℝ) * ∫ ω, ‖configCoordLp hr_inj N R (σ_N N t ω) -
      (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(P N) < ε / 3 :=
    (mul_le_mul_of_nonneg_right (by linarith : Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) + 1)
      (integral_nonneg fun _ ↦ norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hlp2_lt (by positivity)).trans_eq
        (mul_div_cancel₀ (ε / 3) (by positivity)))
  rw [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)]
  dsimp only [B_c] at hint_le; linarith

/-- **Meyer–Zheng `SubprobMeasure` transfer from `ℓ²` convergence on compacts in `(0, ∞)`**. -/
theorem tendstoInDistribution_pseudopath_subprob_of_lp2 (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) {R : ℕ → ℝ} (hR_range : ∀ i, R i ∈ Set.range r)
    (hl1_emp : Tendsto (fun N ↦ ∑' k, |empWeight r N R k - (μ k).toReal|) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ_N : ∀ N, ℝ≥0 → Ω N → MoranConfig N} (hσ : ∀ N, Measurable (Function.uncurry (σ_N N)))
    {s_N : ∀ N, ℝ≥0 → Ω N → unitInterval} (hs : ∀ N, Measurable (Function.uncurry (s_N N)))
    {Z : ℝ≥0 → Ω' → unitInterval} (hZ : Measurable (Function.uncurry Z))
    (hlp2 : ∀ {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
      TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp hr_inj N R (σ_N N t ω) -
        (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(P N)) (fun _ ↦ 0) atTop K)
    (hMZ_s : TendstoInDistribution
      (fun N ω ↦ pseudopath (s_N N · ω)
        ((hs N).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop (fun ω' ↦ pseudopath (Z · ω')
        (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable) P P') :
    TendstoInDistribution
      (fun N ω ↦ pseudopath (fun t ↦ configSubprob N R (σ_N N t ω))
        (((Measurable.of_discrete (f := configSubprob N R)).comp (hσ N)).comp
          (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r (Z t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp hZ).comp
          (measurable_id.prodMk measurable_const)).aemeasurable) P P' := by
  let eLP : SubprobMeasure ≃ₜ LevyProkhorov (ProbabilityMeasure (ℝ ⊕ Unit)) :=
    subprobHomeomorphSumProba.trans (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ ⊕ Unit))
  let _ : MeasurableSpace (LevyProkhorov (ProbabilityMeasure (ℝ ⊕ Unit))) := borel _
  have _ : BorelSpace (LevyProkhorov (ProbabilityMeasure (ℝ ⊕ Unit))) := ⟨rfl⟩
  have _ : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure (ℝ ⊕ Unit))) :=
    eLP.symm.isInducing.secondCountableTopology
  let XLP (N : ℕ) (t : ℝ≥0) (ω : Ω N) := eLP (configSubprob N R (σ_N N t ω))
  let YLP (N : ℕ) (t : ℝ≥0) (ω : Ω N) := eLP (limitingSubprobOfScalar μ r (s_N N t ω))
  let ZLP (t : ℝ≥0) (ω' : Ω') := eLP (limitingSubprobOfScalar μ r (Z t ω'))
  have hXLP : ∀ N, Measurable (Function.uncurry (XLP N)) := fun N ↦
    eLP.continuous.measurable.comp ((Measurable.of_discrete (f := configSubprob N R)).comp (hσ N))
  have hYLP : ∀ N, Measurable (Function.uncurry (YLP N)) := fun N ↦
    (eLP.continuous.comp (continuous_limitingSubprobOfScalar μ r)).measurable.comp (hs N)
  have hZLP : Measurable (Function.uncurry ZLP) :=
    (eLP.continuous.comp (continuous_limitingSubprobOfScalar μ r)).measurable.comp hZ
  have hYZ := tendstoInDistribution_pseudopath_comp
    (fun N ω ↦ ((hs N).comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (fun ω' ↦ (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (eLP.continuous.comp (continuous_limitingSubprobOfScalar μ r)) hMZ_s
  have hdist_zero : Tendsto
      (fun N ↦ ∫ ω, (∫ t, min (dist (XLP N t ω) (YLP N t ω)) 1 ∂expNNRealMeasure) ∂(P N))
      atTop (𝓝 0) := by
    let d (N : ℕ) (t : ℝ≥0) (ω : Ω N) : ℝ := min (dist (XLP N t ω) (YLP N t ω)) 1
    have hd_meas : ∀ N, Measurable (Function.uncurry (d N)) := fun N ↦
      (continuous_dist.measurable.comp ((hXLP N).prodMk (hYLP N))).min measurable_const
    have hd_bd : ∀ N t ω, 0 ≤ d N t ω ∧ d N t ω ≤ 1 := fun _ _ _ ↦
      ⟨le_min dist_nonneg zero_le_one, min_le_right _ _⟩
    refine tendsto_integral_expNNRealMeasure_of_tendstoUniformlyOn_Icc hd_meas hd_bd
      fun a b ha _ ε hε ↦ ?_
    have hl1_K := tendstoUniformlyOn_tsum_abs_of_lp2 μ hr_inj hR_range hl1_emp hσ hs
      (hlp2 (K := Set.Icc a b) isCompact_Icc fun _ ht ↦ lt_of_lt_of_le ha ht.1)
    rw [Metric.tendstoUniformlyOn_iff] at hl1_K
    filter_upwards [hl1_K ε hε] with N hN t ht
    have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
    have hint_d : Integrable (fun ω ↦ d N t ω) (P N) := Integrable.of_bound
      (((hd_meas N).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_bd N t ω).1]; exact (hd_bd N t ω).2)
    have hσ_Nt : Measurable (σ_N N t) := (hσ N).comp (measurable_const.prodMk measurable_id)
    have hs_Nt : Measurable (s_N N t) := (hs N).comp (measurable_const.prodMk measurable_id)
    have hint_l1 := integrable_l1_configCoord μ hr_inj hR_N (P N) hσ_Nt hs_Nt
    have hlt := hN t ht
    rw [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)] at hlt
    refine (integral_mono hint_d hint_l1 fun ω ↦ (min_le_left _ _).trans ?_).trans_lt hlt
    change levyProkhorovDist
      (subprobToSumProba (configSubprob N R (σ_N N t ω)) : Measure (ℝ ⊕ Unit))
      (subprobToSumProba (limitingSubprobOfScalar μ r (s_N N t ω)) : Measure (ℝ ⊕ Unit)) ≤ _
    rw [configSubprob_eq_subprobFromWeights hr_inj hR_N (σ_N N t ω),
      limitingSubprobOfScalar_eq_subprobFromWeights μ r (s_N N t ω)]
    exact levyProkhorovDist_subprobToSumProba_le r _ _ _ _ _ _
  refine (tendstoInDistribution_pseudopath_comp
    (fun N ω ↦ ((hXLP N).comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (fun ω' ↦ (hZLP.comp (measurable_id.prodMk measurable_const)).aemeasurable)
    eLP.symm.continuous
    (tendstoInDistribution_pseudopath_of_integral_dist_tendsto_zero
      hXLP hYLP hZLP hdist_zero hYZ)).congr
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ pseudopath_congr_ae _ _
      (Filter.Eventually.of_forall fun _ ↦ eLP.symm_apply_apply _))
    (Filter.Eventually.of_forall fun _ ↦ pseudopath_congr_ae _ _
      (Filter.Eventually.of_forall fun _ ↦ eLP.symm_apply_apply _))

/-- **Meyer–Zheng `moranSubprobProcess` specialization** on `moranLaw N R (μ₀ N)`. -/
theorem tendstoInDistribution_pseudopath_moranSubprobProcess_of_lp2 (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) {R : ℕ → ℝ} (hR_range : ∀ i, R i ∈ Set.range r)
    (hl1_emp : Tendsto (fun N ↦ ∑' k, |empWeight r N R k - (μ k).toReal|) atTop (𝓝 0))
    (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N))]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {s_N : ∀ N, ℝ≥0 → ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) → unitInterval}
    (hs : ∀ N, Measurable (Function.uncurry (s_N N)))
    {Z : ℝ≥0 → Ω' → unitInterval} (hZ : Measurable (Function.uncurry Z))
    (hlp2 : ∀ {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
      TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
        (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N))) (fun _ ↦ 0) atTop K)
    (hMZ_s : TendstoInDistribution
      (fun N ω ↦ pseudopath (s_N N · ω)
        ((hs N).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop (fun ω' ↦ pseudopath (Z · ω')
        (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      (fun N ↦ moranLaw N R (μ₀ N)) P') :
    TendstoInDistribution
      (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
        (measurable_moranSubprobProcess N R
          |>.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r (Z t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp hZ).comp
          (measurable_id.prodMk measurable_const)).aemeasurable)
      (fun N ↦ moranLaw N R (μ₀ N)) P' :=
  (tendstoInDistribution_pseudopath_subprob_of_lp2 μ hr_inj hR_range hl1_emp
    (σ_N := moranPath) measurable_moranPath hs hZ hlp2 hMZ_s).congr
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ pseudopath_congr_ae _ _
      (Filter.Eventually.of_forall fun t ↦ (moranSubprobProcess_def N R t ω).symm))
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- **`FiniteMeasure ℝ` corollary** of `tendstoInDistribution_pseudopath_moranSubprobProcess_of_lp2`
obtained by pushing forward along `Subtype.val : SubprobMeasure → FiniteMeasure ℝ`. -/
theorem tendstoInDistribution_pseudopath_moranMeasureProcess_of_lp2 (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) {R : ℕ → ℝ} (hR_range : ∀ i, R i ∈ Set.range r)
    (hl1_emp : Tendsto (fun N ↦ ∑' k, |empWeight r N R k - (μ k).toReal|) atTop (𝓝 0))
    (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N))]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {s_N : ∀ N, ℝ≥0 → ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) → unitInterval}
    (hs : ∀ N, Measurable (Function.uncurry (s_N N)))
    {Z : ℝ≥0 → Ω' → unitInterval} (hZ : Measurable (Function.uncurry Z))
    (hlp2 : ∀ {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
      TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
        (s_N N t ω : ℝ) • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N))) (fun _ ↦ 0) atTop K)
    (hMZ_s : TendstoInDistribution
      (fun N ω ↦ pseudopath (s_N N · ω)
        ((hs N).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop (fun ω' ↦ pseudopath (Z · ω')
        (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      (fun N ↦ moranLaw N R (μ₀ N)) P') :
    TendstoInDistribution
      (fun N ω ↦ pseudopath (moranMeasureProcess N R · ω)
        (measurable_moranMeasureProcess N R
          |>.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop (fun ω' ↦ pseudopath (fun t ↦ (limitingSubprobOfScalar μ r (Z t ω') : FiniteMeasure ℝ))
        ((continuous_subprobMeasure_val.measurable.comp
          ((continuous_limitingSubprobOfScalar μ r).measurable.comp hZ)).comp
          (measurable_id.prodMk measurable_const)).aemeasurable)
      (fun N ↦ moranLaw N R (μ₀ N)) P' :=
  (tendstoInDistribution_pseudopath_comp
    (fun _ _ ↦ (measurable_moranSubprobProcess _ R
      |>.comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (fun _ ↦ (((continuous_limitingSubprobOfScalar μ r).measurable.comp hZ).comp
      (measurable_id.prodMk measurable_const)).aemeasurable)
    continuous_subprobMeasure_val
    (tendstoInDistribution_pseudopath_moranSubprobProcess_of_lp2 μ hr_inj hR_range hl1_emp μ₀ hs
      hZ hlp2 hMZ_s)).congr
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ pseudopath_congr_ae _ _
      (Filter.Eventually.of_forall fun t ↦ val_moranSubprobProcess N R t ω))
    (Filter.Eventually.of_forall fun _ ↦ pseudopath_congr_ae _ _
      (Filter.Eventually.of_forall fun _ ↦ rfl))

end LevyProkhorovAndTightnessBridge

/-! ### 4. Effective initial drift-aligned mass and weak initial-value bridge -/

section EffectiveInitMassAndInitialBridge

/-- Effective initial drift-aligned mass `D ∫_{(0, ∞)} x⁻¹ dν(x)`, clamped to `[0, 1]`. -/
def effectiveInitMass (μ : PMF ℕ) (r : ℕ → ℝ) (ν : FiniteMeasure ℝ) : ℝ :=
  max 0 (min 1 (diffusionConst μ r * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)))

/-- Definitional expansion of `effectiveInitMass`. -/
theorem effectiveInitMass_def (μ : PMF ℕ) (r : ℕ → ℝ) (ν : FiniteMeasure ℝ) :
    effectiveInitMass μ r ν =
      max 0 (min 1 (diffusionConst μ r * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ))) := by rfl

/-- `effectiveInitMass μ r ν` always belongs to `[0, 1]`. -/
theorem effectiveInitMass_mem_Icc (μ : PMF ℕ) (r : ℕ → ℝ) (ν : FiniteMeasure ℝ) :
    effectiveInitMass μ r ν ∈ Set.Icc (0 : ℝ) 1 := by
  rw [effectiveInitMass_def]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `effectiveInitMass μ r ν` packaged as an element of `unitInterval`. -/
def effectiveInitMassIcc (μ : PMF ℕ) (r : ℕ → ℝ) (ν : FiniteMeasure ℝ) : unitInterval :=
  ⟨effectiveInitMass μ r ν, effectiveInitMass_mem_Icc μ r ν⟩

/-- Coercion of `effectiveInitMassIcc` to `ℝ`. -/
@[simp, grind =]
theorem coe_effectiveInitMassIcc (μ : PMF ℕ) (r : ℕ → ℝ) (ν : FiniteMeasure ℝ) :
    (effectiveInitMassIcc μ r ν : ℝ) = effectiveInitMass μ r ν := by rfl

private lemma rateLaw_compl_Ioi_zero (μ : PMF ℕ) {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) :
    rateLaw μ r (Set.Ioi (0 : ℝ))ᶜ = 0 :=
  (prob_compl_eq_zero_iff measurableSet_Ioi).mpr (rateLaw_apply_Ioi_zero μ hr_pos)

private lemma restrict_Ioi_of_le_rateLaw {μ : PMF ℕ} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    {ρ : Measure ℝ} (hle : ρ ≤ rateLaw μ r) : ρ.restrict (Set.Ioi (0 : ℝ)) = ρ :=
  Measure.restrict_eq_self_of_ae_mem <| ae_iff.mpr <|
    le_antisymm ((hle (Set.Ioi (0 : ℝ))ᶜ).trans_eq (rateLaw_compl_Ioi_zero μ hr_pos)) zero_le

private lemma integrable_inv_rateLaw {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    Integrable (fun x : ℝ ↦ x⁻¹) (rateLaw μ r) ∧
      ∫ x, x⁻¹ ∂(rateLaw μ r) = invDiffusionConst μ r := by
  obtain ⟨hr_pos, _, hsum, _⟩ := assumptionOne_iff.mp h
  have hint := integrable_rateLaw_of_summable μ r (f := fun x ↦ x⁻¹)
    measurable_inv.aestronglyMeasurable
    (hsum.congr fun k ↦ by rw [abs_of_pos (inv_pos.mpr (hr_pos k))])
  exact ⟨hint, (integral_rateLaw μ r hint).trans (invDiffusionConst_def μ r).symm⟩

/-- Under `AssumptionOne μ r`, any finite measure `ν ≤ rateLaw μ r` integrates `x⁻¹` on `(0, ∞)`.
-/
theorem integrableOn_inv_Ioi_of_le_rateLaw {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r)
    {ν : FiniteMeasure ℝ} (hle : (ν : Measure ℝ) ≤ rateLaw μ r) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi (0 : ℝ)) (ν : Measure ℝ) :=
  (integrable_inv_rateLaw h).1.mono_measure <|
    (Measure.restrict_mono subset_rfl hle).trans_eq
      (restrict_Ioi_of_le_rateLaw (assumptionOne_iff.mp h).1 le_rfl)

/-- Under `AssumptionOne μ r` and `(ν : Measure ℝ) ≤ rateLaw μ r`,
`diffusionConst μ r * ∫ x in Set.Ioi 0, x⁻¹ ∂ν ∈ [0, 1]`. -/
theorem mul_setIntegral_inv_mem_Icc_of_le_rateLaw {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r)
    {ν : FiniteMeasure ℝ} (hle : (ν : Measure ℝ) ≤ rateLaw μ r) :
    diffusionConst μ r * (∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hr_pos := (assumptionOne_iff.mp h).1
  have hD_pos := diffusionConst_pos h
  obtain ⟨hint_rate, hval_rate⟩ := integrable_inv_rateLaw h
  have hle_rest : (ν : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) ≤ rateLaw μ r :=
    (Measure.restrict_mono subset_rfl hle).trans_eq (restrict_Ioi_of_le_rateLaw hr_pos le_rfl)
  have hae_nn : 0 ≤ᵐ[rateLaw μ r] fun x : ℝ ↦ x⁻¹ := by
    filter_upwards [ae_mem_range_rateLaw μ r] with x ⟨k, hk⟩
    exact inv_nonneg.mpr (hk ▸ (hr_pos k).le)
  have hint_le : (∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)) ≤ invDiffusionConst μ r :=
    (integral_mono_measure hle_rest hae_nn hint_rate).trans_eq hval_rate
  refine ⟨mul_nonneg hD_pos.le
    (setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ inv_nonneg.mpr (mem_Ioi.mp hx).le), ?_⟩
  calc diffusionConst μ r * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)
      ≤ diffusionConst μ r * invDiffusionConst μ r := mul_le_mul_of_nonneg_left hint_le hD_pos.le
    _ = 1 := by rw [diffusionConst_def]; exact inv_mul_cancel₀ (invDiffusionConst_pos h).ne'

/-- When `(ν : Measure ℝ) ≤ rateLaw μ r`, `effectiveInitMass μ r ν = D ∫_{(0, ∞)} x⁻¹ dν`. -/
theorem effectiveInitMass_of_le_rateLaw {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r)
    {ν : FiniteMeasure ℝ} (hle : (ν : Measure ℝ) ≤ rateLaw μ r) :
    effectiveInitMass μ r ν =
      diffusionConst μ r * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ) := by
  obtain ⟨h0, h1⟩ := mul_setIntegral_inv_mem_Icc_of_le_rateLaw h hle
  rw [effectiveInitMass_def, min_eq_right h1, max_eq_right h0]

/-- **On-manifold initial-value agreement**: for `ν = Real.toNNReal s₀ • rateLawFiniteMeasure μ r`
with `s₀ ∈ [0, 1]`, `effectiveInitMass μ r ν = s₀ = (ν : Measure ℝ).real (Set.Ioi 0)`. -/
theorem effectiveInitMass_smul_rateLaw {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    effectiveInitMass μ r (Real.toNNReal s₀ • rateLawFiniteMeasure μ r) = s₀ ∧
      ((Real.toNNReal s₀ • rateLawFiniteMeasure μ r : FiniteMeasure ℝ) : Measure ℝ).real
        (Set.Ioi 0) = s₀ := by
  have hr_pos := (assumptionOne_iff.mp h).1
  let ν : FiniteMeasure ℝ := Real.toNNReal s₀ • rateLawFiniteMeasure μ r
  have hν_meas : (ν : Measure ℝ) = ENNReal.ofReal s₀ • rateLaw μ r := by
    rw [FiniteMeasure.toMeasure_smul, toMeasure_rateLawFiniteMeasure]; ext A _
    simp [ENNReal.ofReal]
  have hle : (ν : Measure ℝ) ≤ rateLaw μ r := Measure.le_iff.mpr fun A _ ↦ by
    rw [hν_meas, smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hs₀.2)
  obtain ⟨_, hval_rate⟩ := integrable_inv_rateLaw h
  refine ⟨?_, ?_⟩
  · rw [effectiveInitMass_of_le_rateLaw h hle, restrict_Ioi_of_le_rateLaw hr_pos hle, hν_meas,
      integral_smul_measure, ENNReal.toReal_ofReal hs₀.1, smul_eq_mul, hval_rate,
      diffusionConst_def]
    field_simp [(invDiffusionConst_pos h).ne']
  · rw [Measure.real, hν_meas, smul_apply, smul_eq_mul, rateLaw_apply_Ioi_zero μ hr_pos, mul_one,
      ENNReal.toReal_ofReal hs₀.1]

private lemma measure_le_of_forall_bcf_integral_le {ν₁ ν₂ : FiniteMeasure ℝ}
    (h : ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) →
      ∫ x, g x ∂(ν₁ : Measure ℝ) ≤ ∫ x, g x ∂(ν₂ : Measure ℝ)) :
    (ν₁ : Measure ℝ) ≤ (ν₂ : Measure ℝ) := by
  have hclosed {F : Set ℝ} (hF : IsClosed F) : (ν₁ : Measure ℝ) F ≤ (ν₂ : Measure ℝ) F := by
    let gSeq : ℕ → (ℝ →ᵇ ℝ) := fun n ↦ BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ (hF.apprSeq n x : ℝ), NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩ 2
      fun x y ↦ by
        dsimp only [ContinuousMap.coe_mk]
        have hx1 : (hF.apprSeq n x : ℝ) ≤ 1 :=
          mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have hy1 : (hF.apprSeq n y : ℝ) ≤ 1 :=
          mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n y
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [NNReal.coe_nonneg (hF.apprSeq n x),
          NNReal.coe_nonneg (hF.apprSeq n y)]
    have hlim (ρ : FiniteMeasure ℝ) :
        Tendsto (fun n ↦ ∫ x, gSeq n x ∂(ρ : Measure ℝ)) atTop (𝓝 ((ρ : Measure ℝ).real F)) := by
      rw [(integral_indicator_one hF.measurableSet).symm]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (gSeq n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
      · change ‖((hF.apprSeq n x : ℝ≥0) : ℝ)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
      · have hpt := NNReal.continuous_coe.continuousAt.tendsto.comp
          (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF) x)
        refine hpt.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans ?_
        by_cases hx : x ∈ F <;> simp [hx]
    have hreal_le := le_of_tendsto_of_tendsto (hlim ν₁) (hlim ν₂)
      (Filter.Eventually.of_forall fun n ↦ h (gSeq n) fun x ↦ NNReal.coe_nonneg (hF.apprSeq n x))
    rw [Measure.real, Measure.real] at hreal_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν₁ : Measure ℝ) F),
      ← ENNReal.ofReal_toReal (measure_ne_top (ν₂ : Measure ℝ) F)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [hA.measure_eq_iSup_isCompact (ν₁ : Measure ℝ)]
  exact iSup₂_le fun K hKA ↦ iSup_le fun hK ↦ (hclosed hK.isClosed).trans (measure_mono hKA)

private def truncInvBCF {ε : ℝ} (hε : 0 < ε) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ (max x ε)⁻¹,
      (continuous_id.max continuous_const).inv₀ fun x ↦ (lt_of_lt_of_le hε (le_max_right x ε)).ne'⟩
    (2 * ε⁻¹) fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ (max x ε)⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hε (le_max_right x ε)).le
      have hy0 : 0 ≤ (max y ε)⁻¹ := inv_nonneg.mpr (lt_of_lt_of_le hε (le_max_right y ε)).le
      constructor <;> linarith [inv_anti₀ hε (le_max_right x ε), inv_anti₀ hε (le_max_right y ε)]

private lemma truncInvBCF_apply {ε : ℝ} (hε : 0 < ε) (x : ℝ) : truncInvBCF hε x = (max x ε)⁻¹ := rfl

private lemma abs_sum_configCoord_div_rate_sub_truncInvBCF_le {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r)
    (σ : MoranConfig N) {ε : ℝ} (hε : 0 < ε) :
    |(∑ k ∈ activeSupport r N R, configCoord r N R σ k / r k) -
        ∫ x, truncInvBCF hε x ∂(configMeasure N R σ : Measure ℝ)| ≤
      (∑' k, |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹|) +
        ∑' k, if r k < ε then (μ k).toReal * (r k)⁻¹ else 0 := by
  classical
  obtain ⟨hr_pos, hr_inj, hsum_inv, _⟩ := assumptionOne_iff.mp h
  have hdiff_sum : Summable (fun k ↦ |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹|) :=
    ((summable_of_ne_finset_zero (s := activeSupport r N R) fun k hk ↦ by
      rw [empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk, zero_mul]).sub hsum_inv).abs
  have htail_sum : Summable (fun k ↦ if r k < ε then (μ k).toReal * (r k)⁻¹ else 0) :=
    hsum_inv.of_nonneg_of_le
      (fun k ↦ by split_ifs; exacts
        [mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le), le_rfl])
      (fun k ↦ by split_ifs; exacts
        [le_rfl, mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le)])
  rw [configMeasure_eq_subprobFromWeights_configCoord hr_inj hR σ,
    integral_subprobFromWeights _ _ _ _ (truncInvBCF hε),
    tsum_eq_sum fun k hk ↦ by
      rw [configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hk, zero_mul],
    ← Finset.sum_sub_distrib, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by
      rw [truncInvBCF_apply, div_eq_mul_inv, ← mul_sub]
      exact mul_nonneg (configCoord_nonneg r N R σ k)
        (sub_nonneg.mpr (inv_anti₀ (hr_pos k) (le_max_left (r k) ε))))]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (((hdiff_sum.add htail_sum).sum_le_tsum _ fun k _ ↦ add_nonneg (abs_nonneg _)
      (by split_ifs; exacts [mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le),
        le_rfl])).trans_eq (Summable.tsum_add hdiff_sum htail_sum))
  rw [truncInvBCF_apply, div_eq_mul_inv, ← mul_sub]
  by_cases hlt : r k < ε
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
    have h1 : configCoord r N R σ k * ((r k)⁻¹ - (max (r k) ε)⁻¹) ≤ empWeight r N R k * (r k)⁻¹ :=
      (mul_le_mul_of_nonneg_left
        (sub_le_self _ (inv_nonneg.mpr (lt_of_lt_of_le hε (le_max_right (r k) ε)).le))
        (configCoord_nonneg r N R σ k)).trans
        (mul_le_mul_of_nonneg_right (configCoord_le_empWeight r N R σ k)
          (inv_nonneg.mpr (hr_pos k).le))
    linarith [le_abs_self (empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹)]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt, max_eq_left (not_lt.mp hlt), sub_self,
      mul_zero, add_zero]
    exact abs_nonneg _

private lemma abs_setIntegral_inv_sub_truncInvBCF_le {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) {ν : FiniteMeasure ℝ} (hle : (ν : Measure ℝ) ≤ rateLaw μ r)
    {ε : ℝ} (hε : 0 < ε) :
    |(∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)) -
        ∫ x, truncInvBCF hε x ∂(ν : Measure ℝ)| ≤
      ∑' k, if r k < ε then (μ k).toReal * (r k)⁻¹ else 0 := by
  classical
  have hr_pos := (assumptionOne_iff.mp h).1
  have hrest_ν := restrict_Ioi_of_le_rateLaw hr_pos hle
  have hint_ν : Integrable (fun x : ℝ ↦ x⁻¹) (ν : Measure ℝ) := by
    have hi := integrableOn_inv_Ioi_of_le_rateLaw h hle; rwa [IntegrableOn, hrest_ν] at hi
  have hint_rate := (integrable_inv_rateLaw h).1
  have hae_pos_ν : ∀ᵐ x ∂(ν : Measure ℝ), 0 < x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Set.Ioi (0 : ℝ))ᶜ from rfl]
    exact le_antisymm ((hle (Set.Ioi (0 : ℝ))ᶜ).trans_eq (rateLaw_compl_Ioi_zero μ hr_pos)) zero_le
  have hae_pos_rate : ∀ᵐ x ∂(rateLaw μ r), 0 < x := by
    filter_upwards [ae_mem_range_rateLaw μ r] with x ⟨k, hk⟩ using hk ▸ hr_pos k
  rw [hrest_ν, ← integral_sub hint_ν ((truncInvBCF hε).integrable _),
    abs_of_nonneg (integral_nonneg_of_ae (by
      filter_upwards [hae_pos_ν] with x hx using sub_nonneg.mpr (inv_anti₀ hx (le_max_left x ε))))]
  have hmono := integral_mono_measure hle
    (by filter_upwards [hae_pos_rate] with x hx using
      sub_nonneg.mpr (inv_anti₀ hx (le_max_left x ε)))
    (hint_rate.sub ((truncInvBCF hε).integrable _))
  let ind : ℝ → ℝ := (Set.Iio ε).indicator (fun x ↦ x⁻¹)
  have hind_int : Integrable ind (rateLaw μ r) := hint_rate.indicator measurableSet_Iio
  refine hmono.trans ((integral_mono_ae (hint_rate.sub ((truncInvBCF hε).integrable _)) hind_int
    ?_).trans_eq ?_)
  · filter_upwards [hae_pos_rate] with x _
    dsimp only [Pi.sub_apply, ind]; rw [truncInvBCF_apply]
    by_cases hlt : x < ε
    · rw [indicator_of_mem hlt]
      exact sub_le_self _ (inv_nonneg.mpr (lt_of_lt_of_le hε (le_max_right x ε)).le)
    · rw [indicator_of_notMem hlt, max_eq_left (not_lt.mp hlt), sub_self]
  · rw [integral_rateLaw μ r hind_int]
    exact tsum_congr fun k ↦ by dsimp only [ind]; by_cases hk : r k < ε <;> simp [hk]

private lemma exists_small_tail_inv_rate {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, (∑' k, if r k < ε then (μ k).toReal * (r k)⁻¹ else 0) < η := by
  classical
  obtain ⟨hr_pos, _, hsum_inv, _⟩ := assumptionOne_iff.mp h
  have htail : Tendsto (fun K : ℕ ↦ (∑' k, (μ k).toReal * (r k)⁻¹) -
      ∑ k ∈ Finset.range K, (μ k).toReal * (r k)⁻¹) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k, (μ k).toReal * (r k)⁻¹)).sub hsum_inv.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := (htail.eventually (gt_mem_nhds hη)).exists
  let ε : ℝ := if hne : (Finset.range K).Nonempty then (Finset.range K).inf' hne r else 1
  have hε : 0 < ε := by
    dsimp only [ε]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hr_pos k
    · exact zero_lt_one
  refine ⟨ε, hε, lt_of_le_of_lt ?_ hK⟩
  have hf_nn (k : ℕ) : 0 ≤ (μ k).toReal * (r k)⁻¹ :=
    mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le)
  have hs_if : Summable (fun k ↦ if r k < ε then (μ k).toReal * (r k)⁻¹ else 0) :=
    hsum_inv.of_nonneg_of_le (fun k ↦ by split_ifs; exacts [hf_nn k, le_rfl])
      (fun k ↦ by split_ifs; exacts [le_rfl, hf_nn k])
  rw [← Summable.sum_add_tsum_nat_add K hs_if, Finset.sum_eq_zero (fun k hk ↦
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (by
      dsimp only [ε]; rw [dite_eq_left ⟨k, hk⟩]; exact Finset.inf'_le r hk))), zero_add]
  have hsp := Summable.sum_add_tsum_nat_add K hsum_inv
  have hle := ((summable_nat_add_iff K).mpr hs_if).tsum_le_tsum
    (fun m ↦ by split_ifs; exacts [le_rfl, hf_nn (m + K)]) ((summable_nat_add_iff K).mpr hsum_inv)
  linarith

private lemma integrable_init_moranLaw {N : ℕ} {P : Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N))}
    [IsProbabilityMeasure P] (φ : MoranConfig N → ℝ) :
    Integrable (fun ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N) ↦ φ (ω.2 0)) P := by
  have hm : Measurable (fun ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N) ↦ φ (ω.2 0)) :=
    (Measurable.of_discrete (f := φ)).comp ((measurable_pi_apply 0).comp measurable_snd)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : MoranConfig N ↦ ‖φ σ‖)
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun _ ↦ Finset.le_sup' (fun σ ↦ ‖φ σ‖) (Finset.mem_univ _))

/-- **Quenched weak initial convergence (general random initial laws)**. -/
theorem ae_tendsto_driftAlignedProcess_zero_of_init_tendsto {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        (ν : FiniteMeasure ℝ),
        (∀ g : ℝ →ᵇ ℝ, Tendsto
          (fun N ↦ ∫ ω, |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
            ∫ x, g x ∂(ν : Measure ℝ)| ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0)) →
        ((ν : Measure ℝ) ≤ rateLaw μ r) ∧
          Tendsto (fun N ↦ ∫ ω, |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν|
            ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) ∧
          ∀ f : C(unitInterval, ℝ), Tendsto
            (fun N ↦ ∫ ω, f ⟨max 0 (min 1 (driftAlignedProcess r N R 0 ω)),
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ ∂(moranLaw N R (μ₀ N)))
            atTop (𝓝 (f (effectiveInitMassIcc μ r ν))) := by
  obtain ⟨hr_pos, hr_inj, _, _⟩ := assumptionOne_iff.mp h
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empDiffusionConst h,
    ae_tendsto_l1_empWeight μ hr_inj, ae_tendsto_l1_empWeight_div_rate h] with
    R hR_range hDN hl1_emp hl1_inv
  intro μ₀ _ ν hinit
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
  have _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
    isProbabilityMeasure_moranLaw (fun i _ ↦ hR_nn i) (μ₀ N)
  have hν_le : (ν : Measure ℝ) ≤ rateLaw μ r := by
    rw [← toMeasure_rateLawFiniteMeasure]
    refine measure_le_of_forall_bcf_integral_le fun g hg_nn ↦ ?_
    have hint_lhs (N : ℕ) : Integrable
        (fun ω ↦ ∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ)) (moranLaw N R (μ₀ N)) :=
      (integrable_init_moranLaw fun σ ↦ ∫ x, g x ∂(configMeasure N R σ : Measure ℝ)).congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [moranMeasureProcess_zero])
    have hmean_tend : Tendsto
        (fun N ↦ ∫ ω, (∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ)) ∂(moranLaw N R (μ₀ N)))
        atTop (𝓝 (∫ x, g x ∂(ν : Measure ℝ))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hinit g)) ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, show (∫ x, g x ∂(ν : Measure ℝ)) =
        ∫ _ω, (∫ x, g x ∂(ν : Measure ℝ)) ∂(moranLaw N R (μ₀ N)) by simp,
        ← integral_sub (hint_lhs N) (integrable_const _)]
      exact abs_integral_le_integral_abs.trans_lt (by
        simpa only [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hN₀ N hN)
    have hemp_sum (N : ℕ) : Summable (empWeight r N R) :=
      summable_of_ne_finset_zero (s := activeSupport r N R) fun k hk ↦
        empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk
    have hemp_tend : Tendsto
        (fun N ↦ ∫ x, g x ∂(subprobFromWeights r (empWeight r N R) (empWeight_nonneg r N R)
          (hemp_sum N) : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(rateLaw μ r))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hl1_emp) (ε / (‖g‖ + 1))
        (div_pos hε (by positivity))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, ← toMeasure_rateLawFiniteMeasure, ← subprobFromWeights_rateLaw μ r]
      have hbd := abs_integral_subprobFromWeights_sub_le r (empWeight_nonneg r N R) (hemp_sum N)
        (fun _ ↦ ENNReal.toReal_nonneg) (ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable g
      have hlt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hlt
      exact hbd.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : ‖g‖ ≤ ‖g‖ + 1)
        (tsum_nonneg fun _ ↦ abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))))
    rw [toMeasure_rateLawFiniteMeasure]
    refine le_of_tendsto_of_tendsto hmean_tend hemp_tend (Filter.Eventually.of_forall fun N ↦ ?_)
    refine (integral_mono (hint_lhs N)
      (integrable_const (∫ x, g x ∂(subprobFromWeights r (empWeight r N R)
        (empWeight_nonneg r N R) (hemp_sum N) : Measure ℝ)))
      fun ω ↦ ?_).trans_eq (by simp)
    rw [moranMeasureProcess_zero, configMeasure_eq_subprobFromWeights_configCoord hr_inj
      (fun i _ ↦ hR_range i) (ω.2 0),
      integral_subprobFromWeights r _ _ (summable_configCoord hr_inj N R (ω.2 0)) g,
      integral_subprobFromWeights r (empWeight r N R) (empWeight_nonneg r N R) (hemp_sum N) g]
    have hsum1 : Summable (fun k ↦ configCoord r N R (ω.2 0) k * g (r k)) :=
      ((summable_configCoord hr_inj N R (ω.2 0)).mul_right ‖g‖).of_nonneg_of_le
        (fun k ↦ mul_nonneg (configCoord_nonneg r N R _ k) (hg_nn (r k)))
        (fun k ↦ mul_le_mul_of_nonneg_left (g.apply_le_norm (r k)) (configCoord_nonneg r N R _ k))
    have hsum2 : Summable (fun k ↦ empWeight r N R k * g (r k)) :=
      ((hemp_sum N).mul_right ‖g‖).of_nonneg_of_le
        (fun k ↦ mul_nonneg (empWeight_nonneg r N R k) (hg_nn (r k)))
        (fun k ↦ mul_le_mul_of_nonneg_left (g.apply_le_norm (r k)) (empWeight_nonneg r N R k))
    exact hsum1.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (configCoord_le_empWeight r N R _ k) (hg_nn (r k))) hsum2
  have hsum_tend : Tendsto
      (fun N ↦ ∫ ω, |(∑ k ∈ activeSupport r N R, configCoord r N R (ω.2 0) k / r k) -
        ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)| ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨ε, hε, htail_ε⟩ := exists_small_tail_inv_rate h (by linarith : 0 < δ / 4)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hl1_inv) (δ / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hinit (truncInvBCF hε))) (δ / 4) (by linarith)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have h1 := hN₁ N (le_of_max_le_left hN)
    have h2 := hN₂ N (le_of_max_le_right hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h2
    set C_err : ℝ := (∑' k, |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹|) +
      2 * ∑' k, if r k < ε then (μ k).toReal * (r k)⁻¹ else 0
    have hpt (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
        |(∑ k ∈ activeSupport r N R, configCoord r N R (ω.2 0) k / r k) -
            ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)| ≤ C_err +
          |∫ x, truncInvBCF hε x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
            ∫ x, truncInvBCF hε x ∂(ν : Measure ℝ)| := by
      have ha := abs_sum_configCoord_div_rate_sub_truncInvBCF_le h (fun i _ ↦ hR_range i) (ω.2 0) hε
      have hb := abs_setIntegral_inv_sub_truncInvBCF_le h hν_le hε
      rw [moranMeasureProcess_zero]; dsimp only [C_err]
      linarith [abs_sub_le (∑ k ∈ activeSupport r N R, configCoord r N R (ω.2 0) k / r k)
        (∫ x, truncInvBCF hε x ∂(configMeasure N R (ω.2 0) : Measure ℝ))
        (∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)),
        abs_sub_le (∫ x, truncInvBCF hε x ∂(configMeasure N R (ω.2 0) : Measure ℝ))
        (∫ x, truncInvBCF hε x ∂(ν : Measure ℝ)) (∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)),
        abs_sub_comm (∫ x, truncInvBCF hε x ∂(ν : Measure ℝ))
          (∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ))]
    have hint_lhs := integrable_init_moranLaw (P := moranLaw N R (μ₀ N)) fun σ ↦
      |(∑ k ∈ activeSupport r N R, configCoord r N R σ k / r k) -
        ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)|
    have hint_mid : Integrable
        (fun ω ↦ |∫ x, truncInvBCF hε x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
          ∫ x, truncInvBCF hε x ∂(ν : Measure ℝ)|) (moranLaw N R (μ₀ N)) :=
      (integrable_init_moranLaw fun σ ↦
        |∫ x, truncInvBCF hε x ∂(configMeasure N R σ : Measure ℝ) -
          ∫ x, truncInvBCF hε x ∂(ν : Measure ℝ)|).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [moranMeasureProcess_zero])
    have hint_le := (integral_mono hint_lhs ((integrable_const C_err).add hint_mid)
      (fun ω ↦ show _ ≤ (fun _ ↦ C_err) ω + _ from hpt ω)).trans_eq (by
      change (∫ ω, (fun _ ↦ C_err) ω +
        (fun ω' ↦ |∫ x, truncInvBCF hε x ∂(moranMeasureProcess N R 0 ω' : Measure ℝ) -
          ∫ x, truncInvBCF hε x ∂(ν : Measure ℝ)|) ω ∂(moranLaw N R (μ₀ N))) = _
      rw [integral_add (integrable_const C_err) hint_mid, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    dsimp only [C_err] at hint_le; linarith
  have hdrift_tend : Tendsto
      (fun N ↦ ∫ ω, |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν|
        ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) := by
    rw [effectiveInitMass_of_le_rateLaw h hν_le]
    set Iν : ℝ := ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν : Measure ℝ)
    have hsubD : Tendsto (fun N ↦ |empDiffusionConst r N R - diffusionConst μ r|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hDN.sub_const (diffusionConst μ r)).abs
    have hrhs : Tendsto (fun N ↦ empDiffusionConst r N R *
        (∫ ω, |(∑ k ∈ activeSupport r N R, configCoord r N R (ω.2 0) k / r k) - Iν|
          ∂(moranLaw N R (μ₀ N))) +
        |empDiffusionConst r N R - diffusionConst μ r| * |Iν|) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, add_zero] using (hDN.mul hsum_tend).add (hsubD.mul_const |Iν|)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun N ↦ ?_) hrhs
    have hint1 : Integrable (fun ω ↦ |driftAlignedProcess r N R 0 ω - diffusionConst μ r * Iν|)
        (moranLaw N R (μ₀ N)) :=
      (integrable_init_moranLaw fun σ ↦
        |driftAlignedScalar r N R (configCoord r N R σ) - diffusionConst μ r * Iν|).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [driftAlignedProcess_zero])
    have hint2 := integrable_init_moranLaw (P := moranLaw N R (μ₀ N)) fun σ ↦
      |(∑ k ∈ activeSupport r N R, configCoord r N R σ k / r k) - Iν|
    set C_D : ℝ := |empDiffusionConst r N R - diffusionConst μ r| * |Iν|
    refine (integral_mono hint1
      ((hint2.const_mul (empDiffusionConst r N R)).add (integrable_const C_D))
      fun ω ↦ ?_).trans_eq ?_
    · change _ ≤ empDiffusionConst r N R * _ + C_D
      rw [driftAlignedProcess_zero, driftAlignedScalar_def, show empDiffusionConst r N R *
        (∑ k ∈ activeSupport r N R, configCoord r N R (ω.2 0) k / r k) - diffusionConst μ r * Iν =
        empDiffusionConst r N R * ((∑ k ∈ activeSupport r N R, configCoord r N R (ω.2 0) k / r k) -
          Iν) + (empDiffusionConst r N R - diffusionConst μ r) * Iν by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (empDiffusionConst_nonneg (fun k ↦ (hr_pos k).le) N R), abs_mul]
    · dsimp only [Pi.add_apply]
      rw [integral_add (hint2.const_mul _) (integrable_const C_D), integral_const_mul,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  refine ⟨hν_le, hdrift_tend, fun f ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  have hM : ∀ s : unitInterval, |f s| ≤ ‖f‖ := fun s ↦ by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f s
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdrift_tend) ((ε / 2) * δ / (2 * ‖f‖ + 1))
    (div_pos (mul_pos (half_pos hε) hδ) (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let uN (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : unitInterval :=
    ⟨max 0 (min 1 (driftAlignedProcess r N R 0 ω)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hint_f : Integrable (fun ω ↦ f (uN ω)) (moranLaw N R (μ₀ N)) :=
    (integrable_init_moranLaw fun σ ↦ f ⟨max 0 (min 1 (driftAlignedScalar r N R
      (configCoord r N R σ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [uN, driftAlignedProcess_zero])
  have hint_abs : Integrable (fun ω ↦ |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν|)
      (moranLaw N R (μ₀ N)) :=
    (integrable_init_moranLaw fun σ ↦
      |driftAlignedScalar r N R (configCoord r N R σ) - effectiveInitMass μ r ν|).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [driftAlignedProcess_zero])
  have hpt_f (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
      |f (uN ω) - f (effectiveInitMassIcc μ r ν)| ≤ ε / 2 +
        ((2 * ‖f‖ + 1) / δ) * |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν| := by
    have hdist_u : dist (uN ω) (effectiveInitMassIcc μ r ν) ≤
        |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν| := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_effectiveInitMassIcc]; dsimp only [uN]
      have heff := effectiveInitMass_mem_Icc μ r ν
      rw [abs_le]; constructor <;>
        cases le_total 1 (driftAlignedProcess r N R 0 ω) <;>
        cases le_total 0 (min 1 (driftAlignedProcess r N R 0 ω)) <;>
        simp_all only [min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
        linarith [heff.1, heff.2,
          le_abs_self (driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν),
          neg_abs_le (driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν)]
    by_cases hlt_δ : dist (uN ω) (effectiveInitMassIcc μ r ν) < δ
    · have hc := huc hlt_δ; rw [Real.dist_eq] at hc
      linarith [show 0 ≤ ((2 * ‖f‖ + 1) / δ) *
        |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν| by positivity]
    · have h1 : 1 ≤ |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν| / δ :=
        (one_le_div hδ).mpr ((not_lt.mp hlt_δ).trans hdist_u)
      have hmul : 2 * ‖f‖ + 1 ≤ ((2 * ‖f‖ + 1) / δ) *
          |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν| :=
        (mul_one (2 * ‖f‖ + 1)).symm.trans_le
          ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
      linarith [abs_sub (f (uN ω)) (f (effectiveInitMassIcc μ r ν)),
        hM (uN ω), hM (effectiveInitMassIcc μ r ν)]
  have hdiff_int :
      dist (∫ ω, f (uN ω) ∂(moranLaw N R (μ₀ N))) (f (effectiveInitMassIcc μ r ν)) =
        |∫ ω, (f (uN ω) - f (effectiveInitMassIcc μ r ν)) ∂(moranLaw N R (μ₀ N))| := by
    rw [Real.dist_eq, integral_sub hint_f (integrable_const _), integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
  rw [hdiff_int]
  have hint_bd := (abs_integral_le_integral_abs.trans
    (integral_mono (Integrable.sub hint_f (integrable_const _)).abs
      ((integrable_const (ε / 2)).add (hint_abs.const_mul ((2 * ‖f‖ + 1) / δ)))
      (fun ω ↦ show |f (uN ω) - f (effectiveInitMassIcc μ r ν)| ≤
        (fun _ ↦ ε / 2) ω + ((2 * ‖f‖ + 1) / δ) *
          |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν| from hpt_f ω))).trans_eq (by
    change (∫ ω, (fun _ ↦ ε / 2) ω +
      (fun ω' ↦ ((2 * ‖f‖ + 1) / δ) *
        |driftAlignedProcess r N R 0 ω' - effectiveInitMass μ r ν|) ω ∂(moranLaw N R (μ₀ N))) = _
    rw [integral_add (integrable_const _) (hint_abs.const_mul _), integral_const,
      integral_const_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_smul])
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
  have hprod_lt : ((2 * ‖f‖ + 1) / δ) *
      (∫ ω, |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν|
        ∂(moranLaw N R (μ₀ N))) < ε / 2 :=
    (mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq
      (by field_simp [hδ.ne', (show (0 : ℝ) < 2 * ‖f‖ + 1 by positivity).ne'])
  exact hint_bd.trans_lt ((add_lt_add_of_le_of_lt le_rfl hprod_lt).trans_eq (add_halves ε))

/-- **Deterministic initial configurations specialization** of initial drift-aligned convergence.
-/
theorem ae_tendsto_driftAlignedScalar_of_configMeasure_tendsto {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (σ₀ : ∀ N, MoranConfig N) (ν : FiniteMeasure ℝ),
        Tendsto (fun N ↦ configMeasure N R (σ₀ N)) atTop (𝓝 ν) →
        ((ν : Measure ℝ) ≤ rateLaw μ r) ∧
          Tendsto (fun N ↦ driftAlignedScalar r N R (configCoord r N R (σ₀ N)))
            atTop (𝓝 (effectiveInitMass μ r ν)) := by
  have hr_pos := (assumptionOne_iff.mp h).1
  filter_upwards [ae_mem_range_disorderLaw μ r,
    ae_tendsto_driftAlignedProcess_zero_of_init_tendsto h] with R hR_range hgen σ₀ ν htend
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
  have hdirac_eval (N : ℕ) (φ : MoranConfig N → ℝ) :
      ∫ ω, φ (ω.2 0) ∂(moranLaw N R (Measure.dirac (σ₀ N))) = φ (σ₀ N) := by
    have h1 := integral_uniformizedCTMC_eq_exp_smul_mulVec (moranGenerator N R)
      (isMarkovGenerator_moranGenerator (fun i _ ↦ hR_nn i)) (σ₀ N) 0 φ
    simpa only [moranLaw_of_nonneg (fun i _ ↦ hR_nn i), uniformizedCTMCLawDirac_def,
      uniformizedCTMC_zero, NNReal.coe_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
      using h1
  have hinit : ∀ g : ℝ →ᵇ ℝ, Tendsto
      (fun N ↦ ∫ ω, |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
        ∫ x, g x ∂(ν : Measure ℝ)| ∂(moranLaw N R (Measure.dirac (σ₀ N)))) atTop (𝓝 0) := fun g ↦ by
    have heq (N : ℕ) : (∫ ω, |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
        ∫ x, g x ∂(ν : Measure ℝ)| ∂(moranLaw N R (Measure.dirac (σ₀ N)))) =
        |(∫ x, g x ∂(configMeasure N R (σ₀ N) : Measure ℝ)) - ∫ x, g x ∂(ν : Measure ℝ)| := by
      simp_rw [moranMeasureProcess_zero]
      exact hdirac_eval N (fun σ ↦ |(∫ x, g x ∂(configMeasure N R σ : Measure ℝ)) -
        ∫ x, g x ∂(ν : Measure ℝ)|)
    simp_rw [heq]
    simpa only [sub_self, abs_zero] using
      (((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp htend) g).sub_const
        (∫ x, g x ∂(ν : Measure ℝ))).abs
  obtain ⟨hν_le, hdrift, _⟩ := hgen (fun N ↦ Measure.dirac (σ₀ N)) ν hinit
  have heq_d (N : ℕ) : (∫ ω, |driftAlignedProcess r N R 0 ω - effectiveInitMass μ r ν|
      ∂(moranLaw N R (Measure.dirac (σ₀ N)))) =
      |driftAlignedScalar r N R (configCoord r N R (σ₀ N)) - effectiveInitMass μ r ν| := by
    simp_rw [driftAlignedProcess_zero]
    exact hdirac_eval N (fun σ ↦
      |driftAlignedScalar r N R (configCoord r N R σ) - effectiveInitMass μ r ν|)
  simp_rw [heq_d] at hdrift
  refine ⟨hν_le, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdrift) ε hε
  exact ⟨N₀, fun N hN ↦ by simpa only [Real.dist_eq, sub_zero, abs_abs] using hN₀ N hN⟩

/-- Bridge from weak convergence in distribution `moranMeasureProcess N R 0 → ν` (deterministic
limit in `FiniteMeasure ℝ`) to bounded-continuous `L¹` expectation convergence. -/
theorem tendsto_abs_integral_moranMeasure_zero_of_tendstoInDistribution (R : ℕ → ℝ)
    (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N))]
    (ν : FiniteMeasure ℝ)
    (hdist : TendstoInDistribution (fun N ω ↦ moranMeasureProcess N R 0 ω) atTop
      (fun _ : Unit ↦ ν) (fun N ↦ moranLaw N R (μ₀ N)) (Measure.dirac ()))
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ ω, |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
      ∫ x, g x ∂(ν : Measure ℝ)| ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) := by
  set C : ℝ := ‖g‖ + |∫ x, g x ∂(ν : Measure ℝ)|
  have hcont_int : Continuous (fun ρ : FiniteMeasure ℝ ↦ ∫ x, g x ∂(ρ : Measure ℝ)) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) g
  let Φ : FiniteMeasure ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun ρ ↦ min |∫ x, g x ∂(ρ : Measure ℝ) - ∫ x, g x ∂(ν : Measure ℝ)| C,
      ((hcont_int.sub continuous_const).abs).min continuous_const⟩ (2 * C) fun ρ₁ ρ₂ ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      have hC0 : 0 ≤ C := add_nonneg (norm_nonneg g) (abs_nonneg _)
      constructor <;> linarith [le_min (abs_nonneg (∫ x, g x ∂(ρ₁ : Measure ℝ) -
        ∫ x, g x ∂(ν : Measure ℝ))) hC0, le_min (abs_nonneg (∫ x, g x ∂(ρ₂ : Measure ℝ) -
        ∫ x, g x ∂(ν : Measure ℝ))) hC0, min_le_right |∫ x, g x ∂(ρ₁ : Measure ℝ) -
        ∫ x, g x ∂(ν : Measure ℝ)| C, min_le_right |∫ x, g x ∂(ρ₂ : Measure ℝ) -
        ∫ x, g x ∂(ν : Measure ℝ)| C]
  have hΦ_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdist.tendsto) Φ
  have hdirac_prob : IsProbabilityMeasure ((Measure.dirac () : Measure Unit).map (fun _ ↦ ν)) :=
    ⟨by rw [Measure.map_apply measurable_const MeasurableSet.univ]; simp⟩
  have hΦ_rhs : ∫ z, Φ z ∂((⟨(Measure.dirac () : Measure Unit).map (fun _ ↦ ν),
      hdirac_prob⟩ : ProbabilityMeasure (FiniteMeasure ℝ)) : Measure (FiniteMeasure ℝ)) = 0 := by
    rw [show ((⟨(Measure.dirac () : Measure Unit).map (fun _ ↦ ν),
        hdirac_prob⟩ : ProbabilityMeasure (FiniteMeasure ℝ)) : Measure (FiniteMeasure ℝ)) =
      (Measure.dirac () : Measure Unit).map (fun _ ↦ ν) from rfl,
      integral_map aemeasurable_const Φ.continuous.aestronglyMeasurable, integral_dirac]
    change min |∫ x, g x ∂(ν : Measure ℝ) - ∫ x, g x ∂(ν : Measure ℝ)| C = 0
    simp only [sub_self, abs_zero]
    exact min_eq_left (add_nonneg (norm_nonneg g) (abs_nonneg _))
  have hΦ_tend' : Tendsto (fun i ↦ ∫ z, Φ z ∂(moranLaw i R (μ₀ i)).map
      (fun ω ↦ moranMeasureProcess i R 0 ω)) atTop (𝓝 0) := by
    rw [← hΦ_rhs]
    refine hΦ_tend.congr' (Eventually.of_forall fun i ↦ ?_)
    congr 1
  refine hΦ_tend'.congr fun N ↦ ?_
  rw [integral_map (measurable_moranMeasureProcess_eval N R 0).aemeasurable
    Φ.continuous.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change min |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
    ∫ x, g x ∂(ν : Measure ℝ)| C = _
  refine min_eq_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
  have hbd : |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ)| ≤
      ‖g‖ * (moranMeasureProcess N R 0 ω : Measure ℝ).real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (g.integrable _).norm (integrable_const ‖g‖)
        fun x ↦ g.norm_coe_le_norm x).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
  have huniv_le : (moranMeasureProcess N R 0 ω : Measure ℝ).real Set.univ ≤ 1 := by
    rw [Measure.real, moranMeasureProcess_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using configMeasure_univ_le_one N R (ω.2 0))
  exact hbd.trans (mul_le_of_le_one_right (norm_nonneg g) huniv_le)

end EffectiveInitMassAndInitialBridge

end Papers.arxiv_2402_01333
