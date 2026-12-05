module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Przybyłowicz, Michał Sobieraj, "On
   the randomized Euler scheme for SDEs with integral-form drift", arXiv:2405.20481,
   https://arxiv.org/abs/2405.20481. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_20481.Scheme

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Genuine-Carrier Non-Vacuity Witness and Case-1 Counterexamples for `arXiv:2405.20481`

This module constructs a concrete probability-space witness for the filtered Brownian motion and
independent randomization array assumptions of Przybyłowicz and Sobieraj (arXiv:2405.20481),
together with Case-1 counterexamples demonstrating that the literal coefficient class
`InClassF μ L K p H b` (which imposes only global Lipschitz continuity of `b` without bounding
`‖b 0‖ ≤ K`) does not admit uniform constants in Lemma 1 (`lemma_finite_val`), Lemma 2
(`lemma_error`), or Theorem 1 part (E4) (`thm_upper_bound`). All results in this module are proved
under standard Lean axioms.

## Main declarations

- `rademacherMeasure`, `witnessP`, `witnessW`, `witnessFiltration`, `witnessXiArr`, together with
  `_def`/`_apply` API lemmas, `witness_isIndepBrownian`, `witness_isFilteredIndepPreBrownian`,
  `witness_ae_continuous`, `witness_randomizationSetup`, and `exists_randomizationSetup_witness`.
- `counterexample_lemma_finite_val_unbounded_b0`: disproof of a uniform `L^2` moment bound over
  the literal class `InClassF` (Lemma 1 without `‖b 0‖ ≤ K`).
- `counterexample_lemma_error_unbounded_b0`: disproof of a uniform `L^2` comparison bound between
  the standard and randomized Euler schemes over the literal class `InClassF` (Lemma 2 without
  `‖b 0‖ ≤ K`).
- `counterexample_thm_E4_unbounded_b0`: disproof of a uniform `L^2` strong error bound over the
  literal class `InClassF` (Theorem 1 (E4) without `‖b 0‖ ≤ K`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti.Probability
open scoped NNReal ENNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_20481

/-! ### 1. Rademacher Measure and Genuine Probability-Space Witness -/

section WitnessSpace

/-- Symmetric Rademacher probability measure `(1 / 2) δ₁ + (1 / 2) δ₋₁` on `ℝ`. -/
def rademacherMeasure : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ))

/-- Definitional unfolding of `rademacherMeasure`. -/
theorem rademacherMeasure_def :
    rademacherMeasure =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := by
  unfold rademacherMeasure
  rfl

/-- `rademacherMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureRademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  rw [rademacherMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, ENNReal.add_halves]

/-- Almost every point under `rademacherMeasure` equals `1` or `-1`. -/
theorem rademacherMeasure_ae_eq_one_or_neg_one :
    ∀ᵐ t ∂rademacherMeasure, t = 1 ∨ t = -1 := by
  rw [ae_iff, rademacherMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
  simp

/-- Integration formula against `rademacherMeasure`. -/
theorem integral_rademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ t, f t ∂rademacherMeasure = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f (-1) := by
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure hhalf_ne_top
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)).smul_measure hhalf_ne_top
  rw [rademacherMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, hhalf_toReal]

/-- Canonical product probability measure on `(Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)`
combining a `1`-dimensional Wiener path measure with an infinite i.i.d. array of Rademacher
random variables. -/
def witnessP : Measure ((Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) :=
  (piGluedWienerMeasure (Fin 1)).prod (Measure.infinitePi fun _ : ℕ × ℕ ↦ rademacherMeasure)

/-- Definitional unfolding of `witnessP`. -/
theorem witnessP_def :
    witnessP =
      (piGluedWienerMeasure (Fin 1)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ ↦ rademacherMeasure) := by
  unfold witnessP
  rfl

/-- `witnessP` is a probability measure. -/
instance instIsProbabilityMeasureWitnessP : IsProbabilityMeasure witnessP := by
  rw [witnessP_def]
  infer_instance

/-- Canonical `1`-dimensional Brownian motion coordinate on the witness product space. -/
def witnessW (j : Fin 1) (t : ℝ≥0)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) : ℝ :=
  piGluedWienerProcess (Fin 1) j t ω.1

/-- Definitional unfolding of `witnessW`. -/
theorem witnessW_def :
    witnessW = fun (j : Fin 1) (t : ℝ≥0)
      (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) ↦
        piGluedWienerProcess (Fin 1) j t ω.1 := by
  unfold witnessW
  rfl

/-- Pointwise evaluation formula for `witnessW`. -/
@[simp]
theorem witnessW_apply (j : Fin 1) (t : ℝ≥0)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) :
    witnessW j t ω = piGluedWienerProcess (Fin 1) j t ω.1 := by
  unfold witnessW
  rfl

/-- Strong measurability of the fixed-time vector `ω ↦ (j ↦ witnessW j u ω)`. -/
theorem stronglyMeasurable_witnessW_vec (u : ℝ≥0) :
    StronglyMeasurable
      (fun (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) (j : Fin 1) ↦
        witnessW j u ω) := by
  refine (Measurable.of_eval fun j ↦ ?_).stronglyMeasurable
  simp_rw [witnessW_apply, piGluedWienerProcess_apply]
  exact (measurable_gluedWienerProcess u).comp ((measurable_pi_apply j).comp measurable_fst)

/-- Joint natural filtration of `witnessW` on the witness product space. -/
def witnessFiltration :
    Filtration ℝ≥0
      (inferInstance : MeasurableSpace ((Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ))) :=
  Filtration.natural (fun u ω j ↦ witnessW j u ω) stronglyMeasurable_witnessW_vec

/-- Definitional unfolding of `witnessFiltration`. -/
theorem witnessFiltration_def :
    witnessFiltration =
      Filtration.natural (fun u ω j ↦ witnessW j u ω) stronglyMeasurable_witnessW_vec := by
  unfold witnessFiltration
  rfl

/-- Canonical `ℕ × ℕ`-indexed array of i.i.d. Rademacher variables on the witness product space. -/
def witnessXiArr (k j : ℕ)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) : ℝ :=
  ω.2 (k, j)

/-- Definitional unfolding of `witnessXiArr`. -/
theorem witnessXiArr_def :
    witnessXiArr = fun (k j : ℕ)
      (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) ↦ ω.2 (k, j) := by
  unfold witnessXiArr
  rfl

/-- Pointwise evaluation formula for `witnessXiArr`. -/
@[simp]
theorem witnessXiArr_apply (k j : ℕ)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) :
    witnessXiArr k j ω = ω.2 (k, j) := by
  unfold witnessXiArr
  rfl

private lemma measurePreserving_fst_witnessP :
    MeasurePreserving Prod.fst witnessP (piGluedWienerMeasure (Fin 1)) := by
  rw [witnessP_def]
  exact measurePreserving_fst

private lemma measurePreserving_snd_witnessP :
    MeasurePreserving Prod.snd witnessP
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ rademacherMeasure) := by
  rw [witnessP_def]
  exact measurePreserving_snd

private lemma iIndepFun_comp_measurePreserving {ι Ω₁ Ω₂ : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {g : Ω₁ → Ω₂} {f : ∀ i, Ω₂ → β i}
    (hg : MeasurePreserving g P₁ P₂) (hmf : ∀ i, Measurable (f i)) (hf : iIndepFun f P₂) :
    iIndepFun (fun i ω ↦ f i (g ω)) P₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hpre_i (i : ι) : (fun ω ↦ f i (g ω)) ⁻¹' sets i = g ⁻¹' (f i ⁻¹' sets i) := rfl
  have hpre_inter :
      (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i) = g ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω
    simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ hmf i (hsets i hi)
  rw [hpre_inter, hg.measure_preimage hmeas_inter.nullMeasurableSet, hf S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hmeas_i : MeasurableSet (f i ⁻¹' sets i) := hmf i (hsets i hi)
  rw [hpre_i i, hg.measure_preimage hmeas_i.nullMeasurableSet]

/-- `witnessW` is a `1`-dimensional independent Brownian motion under `witnessP`. -/
theorem witness_isIndepBrownian : IsIndepBrownian witnessW witnessP := by
  have hbase := isIndepBrownian_piGluedWienerProcess (Fin 1)
  have hmp := measurePreserving_fst_witnessP
  refine ⟨⟨inferInstance, fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · refine ⟨fun I ↦ ?_⟩
    have hlaw := ((hbase.toIsIndepPreBrownian.coord i).hasLaw I).comp hmp.hasLaw
    simpa [Function.comp_def, witnessW_apply] using hlaw
  · have hmf : ∀ i : Fin 1,
        Measurable (fun (y : Fin 1 → ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦
          piGluedWienerProcess (Fin 1) i t y) := fun i ↦ by
      refine Measurable.of_eval fun t ↦ ?_
      simp_rw [piGluedWienerProcess_apply]
      exact (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)
    have hind := iIndepFun_comp_measurePreserving hmp hmf hbase.toIsIndepPreBrownian.iIndepFun
    simpa only [witnessW_apply] using hind
  · exact Eventually.of_forall fun ω ↦ by
      simpa only [witnessW_apply, piGluedWienerProcess_apply] using
        continuous_gluedWienerProcess (ω.1 i)

/-- `witnessW` is a filtered independent pre-Brownian motion relative to `witnessFiltration`
under `witnessP`. -/
theorem witness_isFilteredIndepPreBrownian :
    IsFilteredIndepPreBrownian witnessFiltration witnessW witnessP := by
  rw [witnessFiltration_def]
  exact witness_isIndepBrownian.toIsIndepPreBrownian.isFilteredIndepPreBrownian_natural
    stronglyMeasurable_witnessW_vec

/-- Every coordinate of `witnessW` has continuous sample paths `witnessP`-almost surely. -/
theorem witness_ae_continuous :
    ∀ j : Fin 1, ∀ᵐ ω ∂witnessP, Continuous (fun t ↦ witnessW j t ω) :=
  witness_isIndepBrownian.ae_continuous

/-- Pointwise vanishing of `witnessW` at time `0`. -/
theorem witnessW_zero (j : Fin 1)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) :
    witnessW j 0 ω = 0 := by
  rw [witnessW_apply, piGluedWienerProcess_apply, gluedWienerProcess_zero]

private lemma indep_comap_snd_fst_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    Indep (MeasurableSpace.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω₁ × Ω₂ → Ω₁) inferInstance) (P₁.prod P₂) := by
  rw [Indep_iff]
  rintro _ _ ⟨B, hB, rfl⟩ ⟨A, hA, rfl⟩
  have h1 : Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A = A ×ˢ B := by
    ext ⟨x, y⟩
    simp [and_comm]
  have h2 : Prod.snd ⁻¹' B = (Set.univ : Set Ω₁) ×ˢ B := by
    ext ⟨x, y⟩
    simp
  have h3 : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Ω₂) := by
    ext ⟨x, y⟩
    simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, one_mul, mul_one, mul_comm]

/-- `witnessXiArr` satisfies `RandomizationSetup` relative to `witnessFiltration`, `witnessP`, and
`rademacherMeasure`. -/
theorem witness_randomizationSetup :
    RandomizationSetup witnessFiltration witnessP rademacherMeasure witnessXiArr where
  measurable k j := by
    rw [witnessXiArr_def]
    exact (measurable_pi_apply (k, j)).comp measurable_snd
  map_eq k j := by
    have hcomp : witnessXiArr k j = (Function.eval (k, j)) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (k, j)) measurable_snd,
      measurePreserving_snd_witnessP.map_eq, Measure.infinitePi_map_eval]
  iIndepFun := by
    have hbase :
        iIndepFun (fun (p : ℕ × ℕ) (y : ℕ × ℕ → ℝ) ↦ y p)
          (Measure.infinitePi fun _ : ℕ × ℕ ↦ rademacherMeasure) :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hind := iIndepFun_comp_measurePreserving measurePreserving_snd_witnessP
      (fun p ↦ measurable_pi_apply p) hbase
    have hfun : (fun p : ℕ × ℕ ↦ witnessXiArr p.1 p.2) = fun p ω ↦ ω.2 p := by
      funext p ω
      exact witnessXiArr_apply p.1 p.2 ω
    rw [hfun]
    exact hind
  indep_filtration := by
    have hbase :
        Indep (MeasurableSpace.comap Prod.snd inferInstance)
          (MeasurableSpace.comap Prod.fst inferInstance) witnessP := by
      rw [witnessP_def]
      exact indep_comap_snd_fst_prod _ _
    have hleft :
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (witnessXiArr p.1 p.2) inferInstance) ≤
          MeasurableSpace.comap Prod.snd inferInstance := by
      refine iSup_le fun p ↦ ?_
      have hcomp : witnessXiArr p.1 p.2 = (Function.eval p) ∘ Prod.snd := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply p).comap_le
    have hright :
        (⨆ t : ℝ≥0, witnessFiltration t) ≤
          MeasurableSpace.comap Prod.fst inferInstance := by
      refine iSup_le fun t ↦ ?_
      rw [witnessFiltration_def, Filtration.natural_eq_comap]
      let g : (Fin 1 → ℕ → C(unitInterval, ℝ)) → (Set.Iic t → Fin 1 → ℝ) :=
        fun y s j ↦ piGluedWienerProcess (Fin 1) j s.1 y
      have hg_meas : Measurable g := by
        refine Measurable.of_eval fun s ↦ Measurable.of_eval fun j ↦ ?_
        change Measurable fun y : Fin 1 → ℕ → C(unitInterval, ℝ) ↦
          piGluedWienerProcess (Fin 1) j s.1 y
        simp_rw [piGluedWienerProcess_apply]
        exact (measurable_gluedWienerProcess s.1).comp (measurable_pi_apply j)
      have hcomp :
          (fun ω (s : Set.Iic t) j ↦ witnessW j s.1 ω) = g ∘ Prod.fst := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hg_meas.comap_le
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hbase hleft) hright

/-- Genuine-carrier non-vacuity witness: there exists a filtered probability space carrying a
continuous `1`-dimensional filtered Brownian motion and an independent i.i.d. Rademacher
randomization array. -/
theorem exists_randomizationSetup_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 1 → ℝ≥0 → Ω → ℝ)
      (τ : Type) (mτ : MeasurableSpace τ) (μ : @Measure τ mτ)
      (ξArr : ℕ → ℕ → Ω → τ),
      @IsProbabilityMeasure Ω mΩ P ∧
      @IsProbabilityMeasure τ mτ μ ∧
      @IsFilteredIndepPreBrownian (Fin 1) Ω mΩ ℱ W P ∧
      (∀ j : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      @RandomizationSetup Ω τ mΩ mτ ℱ P μ ξArr :=
  ⟨(Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ), inferInstance, witnessP,
    witnessFiltration, witnessW, ℝ, inferInstance, rademacherMeasure, witnessXiArr,
    inferInstance, inferInstance, witness_isFilteredIndepPreBrownian,
    witness_ae_continuous, witness_randomizationSetup⟩

private lemma integral_sq_witnessW (t : ℝ≥0) :
    ∫ ω, (witnessW 0 t ω) ^ 2 ∂witnessP = (t : ℝ) := by
  have h1 := witness_isIndepBrownian.toIsIndepPreBrownian.integral_squaredBesselProcess 0 t
  have hcard : (Fintype.card (Fin 1) : ℝ) = 1 := by simp
  have hsq : ∀ ω, squaredBesselProcess 0 witnessW t ω = (witnessW 0 t ω) ^ 2 := fun ω ↦ by
    rw [squaredBesselProcess_apply]
    simp
  simp only [hsq, norm_zero, zero_pow two_ne_zero, zero_add, hcard, one_mul] at h1
  exact h1

private lemma norm_sq_euclidean_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_rpow_two_euclidean_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ (2 : ℝ) = (v.ofLp 0) ^ 2 := by
  rw [Real.rpow_two, norm_sq_euclidean_fin_one]

end WitnessSpace

/-! ### 2. Case-1 Counterexample 1: Literal Lemma 1 (`lemma_finite_val`) -/

section CounterexampleLemma1

private def ceConstDiff (lam : ℝ) :
    EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma ceConstDiff_inLip (lam : ℝ) : InLip 1 (ceConstDiff lam) := by
  rw [inLip_iff]
  intro x y
  simp [ceConstDiff]

private lemma zero_inClassA_rademacher :
    InClassA rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1))) where
  measurable := measurable_const
  origin_integrable := by
    have h0 : (fun _ : ℝ ↦ ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ (2 : ℝ)) = 0 := by
      ext t; simp
    rw [h0]
    exact integrable_zero _ _ _
  origin_moment_le := by
    simp
  ae_lipschitz := Eventually.of_forall fun _ x y ↦ by
    simp [norm_nonneg]

private lemma integral_rpow_norm_randomizedEulerCont_ce1 (lam : ℝ) :
    ∫ ω,
      ‖randomizedEulerCont
          (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (ceConstDiff lam) witnessXiArr 1 (multidimUniformMesh 1 1) 1
          witnessW 0 1 ω‖ ^ (2 : ℝ) ∂witnessP =
      lam ^ 2 := by
  have hmesh_mono : MonotoneOn (multidimUniformMesh 1 1) (Set.Iic 1) :=
    (monotone_multidimUniformMesh 1 1).monotoneOn _
  have hmesh1 : multidimUniformMesh 1 1 1 = 1 :=
    multidimUniformMesh_last 1 one_ne_zero
  have heval : ∀ ω,
      ‖randomizedEulerCont
          (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
          (ceConstDiff lam) witnessXiArr 1 (multidimUniformMesh 1 1) 1
          witnessW 0 1 ω‖ ^ (2 : ℝ) =
        lam ^ 2 * (witnessW 0 1 ω) ^ 2 := fun ω ↦ by
    have hmesh_eq := randomizedEulerCont_mesh
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (ceConstDiff lam) witnessXiArr 1 hmesh_mono le_rfl witnessW 0 ω
    rw [hmesh1] at hmesh_eq
    rw [hmesh_eq, randomizedEulerGrid_succ, randomizedEulerGrid_zero, randomizedEulerStep_apply,
      randomizedEulerDrift_apply, norm_rpow_two_euclidean_fin_one]
    simp only [Finset.sum_const_zero, smul_zero, add_zero, zero_add, ceConstDiff,
      hmesh1, multidimUniformMesh_zero, witnessW_zero, sub_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    ring
  simp_rw [heval]
  rw [integral_const_mul, integral_sq_witnessW 1, NNReal.coe_one, mul_one]

/-- Case-1 counterexample to literal Lemma 1 (`lemma_finite_val`): under the literal class
`InClassF` without an origin bound `‖b 0‖ ≤ K`, there is no uniform `L^2` moment bound for the
continuous randomized Euler scheme over all `(H, b) ∈ InClassF`. -/
theorem counterexample_lemma_finite_val_unbounded_b0 :
    ¬ ∃ C : ℝ, ∀ (H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (b : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
        InClassF rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2 H b →
        ∀ (n M : ℕ), 0 < n → 0 < M → ∀ t : ℝ≥0, t ≤ 1 →
          ∫ ω, ‖randomizedEulerCont H b witnessXiArr M (multidimUniformMesh 1 n) n
            witnessW 0 t ω‖ ^ (2 : ℝ) ∂witnessP ≤ C := by
  rintro ⟨C, hC⟩
  let lam : ℝ := max 0 C + 1
  have hF :
      InClassF rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2
        (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (ceConstDiff lam) :=
    inClassF_iff.mpr ⟨zero_inClassA_rademacher, ceConstDiff_inLip lam⟩
  have hle := hC _ _ hF 1 1 one_pos one_pos 1 le_rfl
  rw [integral_rpow_norm_randomizedEulerCont_ce1 lam] at hle
  have hlam : C < lam := lt_of_le_of_lt (le_max_right 0 C) (lt_add_one _)
  have hlam1 : 1 ≤ lam := by
    have : (0 : ℝ) ≤ max 0 C := le_max_left 0 C
    linarith
  have hsq : lam ≤ lam ^ 2 := by nlinarith
  linarith

end CounterexampleLemma1

/-! ### 3. Case-1 Counterexample 2: Literal Lemma 2 and Literal Theorem 1 (E4) -/

section CounterexampleLemma2AndThmE4

private def ceClamp (t : ℝ) : ℝ :=
  max (-1 : ℝ) (min 1 t)

private lemma abs_ceClamp_le_one (t : ℝ) : |ceClamp t| ≤ 1 := by
  rw [ceClamp, abs_le]
  constructor
  · exact le_max_left (-1) (min 1 t)
  · exact max_le (by norm_num) (min_le_left 1 t)

private lemma ceClamp_one : ceClamp 1 = 1 := by
  norm_num [ceClamp]

private lemma ceClamp_neg_one : ceClamp (-1) = -1 := by
  norm_num [ceClamp]

private def ceKernel (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ceClamp t • x

private lemma ceKernel_inClassA :
    InClassA rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2 ceKernel where
  measurable := by
    have hclamp : Continuous ceClamp :=
      continuous_const.max (continuous_const.min continuous_id)
    exact ((hclamp.comp continuous_fst).smul continuous_snd).measurable
  origin_integrable := by
    have h0 : (fun t : ℝ ↦ ‖ceKernel t 0‖ ^ (2 : ℝ)) = 0 := by
      ext t; simp [ceKernel]
    rw [h0]
    exact integrable_zero _ _ _
  origin_moment_le := by
    simp [ceKernel]
  ae_lipschitz := Eventually.of_forall fun t x y ↦ by
    change ‖ceClamp t • x - ceClamp t • y‖ ≤ 1 * ‖x - y‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_ceClamp_le_one t) (norm_nonneg _)

private lemma driftOf_ceKernel (x : EuclideanSpace ℝ (Fin 1)) :
    driftOf rademacherMeasure ceKernel x = 0 := by
  rw [driftOf_apply, integral_rademacherMeasure]
  simp only [ceKernel, ceClamp_one, ceClamp_neg_one, one_smul, neg_one_smul, smul_neg,
    add_neg_cancel]

private def ceExactSol (lam : ℝ) (t : ℝ≥0)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ lam * witnessW 0 t ω

private lemma ceExactSol_isMultidimItoSDESolution (lam : ℝ) :
    IsMultidimItoSDESolution witnessFiltration witnessW witnessP
      witness_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
      (driftOf rademacherMeasure ceKernel)
      (fun j x ↦ matrixColVec (ceConstDiff lam x) j)
      (ceExactSol lam) (fun _ ↦ 0) := by
  rw [isMultidimItoSDESolution_iff, isVectorMultiItoProcess_iff]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [isMultiItoProcess_iff]
  have hW0 := witness_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal 0
  have hW0_cont := witness_ae_continuous 0
  have hX_adapted : StronglyAdapted witnessFiltration (fun t ω ↦ lam * witnessW 0 t ω) := fun t ↦
    ((hW0.adapted t).stronglyMeasurable).const_mul lam
  have hX_cont_all :
      ∀ ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ),
        Continuous (fun t ↦ lam * witnessW 0 t ω) := fun ω ↦
    continuous_const.mul (by
      simpa only [witnessW_apply, piGluedWienerProcess_apply] using
        continuous_gluedWienerProcess (ω.1 0))
  have hdrift_zero :
      (fun s ω ↦ (driftOf rademacherMeasure ceKernel (ceExactSol lam s ω)).ofLp 0) =
        fun _ _ ↦ (0 : ℝ) := by
    funext s ω
    rw [driftOf_ceKernel]
    rfl
  have hdiff_const (j : Fin 1) :
      (fun s ω ↦ (matrixColVec (ceConstDiff lam (ceExactSol lam s ω)) j).ofLp 0) =
        fun _ _ ↦ lam := by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    funext s ω
    simp [ceConstDiff]
  refine ⟨stronglyMeasurable_const, memLp_const 0,
    hX_adapted.isStronglyPredictable_of_continuous hX_cont_all,
    Eventually.of_forall hX_cont_all,
    fun t ↦ ((hW0.hasLaw_eval t).memLp (memLp_id_gaussianReal' 2 (by simp))).const_mul lam,
    ?_, ?_, ?_⟩
  · rw [hdrift_zero]
    exact TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  · intro j
    rw [hdiff_const j]
    exact TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const lam⟩
  · intro t
    have hindist := hW0.itoIntegral_const_indist hW0_cont
      (ξ := fun _ ↦ lam) stronglyMeasurable_const (memLp_const lam)
    have hae_t :
        hW0.itoIntegral (fun _ _ ↦ lam) t =ᵐ[witnessP]
          fun ω ↦ lam * (witnessW 0 t ω - witnessW 0 0 ω) := by
      filter_upwards [hindist] with ω hω
      exact hω t
    filter_upwards [hae_t] with ω hω
    have hdrift_s :
        (fun s ↦ (driftOf rademacherMeasure ceKernel (ceExactSol lam s ω)).ofLp 0) =
          fun _ ↦ (0 : ℝ) := by
      funext s
      rw [driftOf_ceKernel]
      rfl
    have hdiff_0 :
        (fun s ω' ↦ (matrixColVec (ceConstDiff lam (ceExactSol lam s ω')) 0).ofLp 0) =
          fun _ _ ↦ lam :=
      hdiff_const 0
    change (ceExactSol lam t ω).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 +
        (∫ s in Set.Ioc 0 t, (driftOf rademacherMeasure ceKernel (ceExactSol lam s ω)).ofLp 0
          ∂TauCeti.nnvolume) +
        ∑ j : Fin 1,
          (witness_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (matrixColVec (ceConstDiff lam (ceExactSol lam s ω')) j).ofLp 0) t ω
    rw [Fin.sum_univ_one, hdrift_s, hdiff_0, integral_zero, hω, witnessW_zero, sub_zero]
    simp [ceExactSol]

private lemma matrixEulerGrid_ce2_eq (lam : ℝ)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) :
    matrixEulerGrid (driftOf rademacherMeasure ceKernel) (ceConstDiff lam)
        (multidimUniformMesh 1 2) witnessW (fun _ ↦ 0) 2 ω =
      ceExactSol lam 1 ω := by
  have hmesh2 : multidimUniformMesh 1 2 2 = 1 :=
    multidimUniformMesh_last 1 (by norm_num)
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [matrixEulerGrid_succ, matrixEulerGrid_zero, matrixEulerStep_apply,
    driftOf_ceKernel, smul_zero, add_zero, zero_add, ceConstDiff, ceExactSol,
    multidimUniformMesh_zero, hmesh2, witnessW_zero, sub_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, PiLp.add_apply]
  ring

private lemma sub_randomizedEulerGrid_ce2_eq (lam : ℝ)
    (ω : (Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) :
    ceExactSol lam 1 ω -
        randomizedEulerGrid ceKernel (ceConstDiff lam) witnessXiArr 1
          (multidimUniformMesh 1 2) witnessW 0 2 ω =
      WithLp.toLp 2 fun _ : Fin 1 ↦
        -((1 / 2 : ℝ) * ceClamp (witnessXiArr 1 0 ω) * (lam * witnessW 0 (1 / 2 : ℝ≥0) ω)) := by
  have hmesh1 : multidimUniformMesh 1 2 1 = (1 / 2 : ℝ≥0) := by
    simp [multidimUniformMesh_apply]
  have hmesh2 : multidimUniformMesh 1 2 2 = 1 :=
    multidimUniformMesh_last 1 (by norm_num)
  have hdt : ((1 : ℝ≥0) : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [randomizedEulerGrid_succ, randomizedEulerGrid_zero, randomizedEulerStep_apply,
    randomizedEulerDrift_apply, ceKernel, ceConstDiff, ceExactSol,
    multidimUniformMesh_zero, hmesh1, hmesh2, witnessW_zero, sub_zero,
    Finset.range_one, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul, smul_zero,
    add_zero, zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    hdt]
  ring

private lemma ae_sq_ceClamp_witnessXiArr_one_zero :
    ∀ᵐ ω ∂witnessP, (ceClamp (witnessXiArr 1 0 ω)) ^ 2 = 1 := by
  have hmap : witnessP.map (witnessXiArr 1 0) = rademacherMeasure :=
    witness_randomizationSetup.map_eq 1 0
  have hmeas : Measurable (witnessXiArr 1 0) :=
    witness_randomizationSetup.measurable 1 0
  have hae : ∀ᵐ ω ∂witnessP, witnessXiArr 1 0 ω ∈ ({(1 : ℝ), -1} : Set ℝ) := by
    have hrad : ∀ᵐ t ∂rademacherMeasure, t ∈ ({(1 : ℝ), -1} : Set ℝ) := by
      simpa using rademacherMeasure_ae_eq_one_or_neg_one
    rw [← hmap, ae_map_iff hmeas.aemeasurable (by measurability)] at hrad
    exact hrad
  filter_upwards [hae] with ω hω
  rcases hω with h1 | hm1
  · rw [h1, ceClamp_one, one_pow]
  · rw [Set.mem_singleton_iff.mp hm1, ceClamp_neg_one]; norm_num

private lemma LpNorm_sub_randomizedEulerGrid_ce2 (lam : ℝ) :
    LpNorm witnessP 2
      (fun ω ↦ ceExactSol lam 1 ω -
        randomizedEulerGrid ceKernel (ceConstDiff lam) witnessXiArr 1
          (multidimUniformMesh 1 2) witnessW 0 2 ω) =
      |lam| / Real.sqrt 8 := by
  rw [LpNorm_def]
  have hint_ae :
      (fun ω ↦
        ‖ceExactSol lam 1 ω -
          randomizedEulerGrid ceKernel (ceConstDiff lam) witnessXiArr 1
            (multidimUniformMesh 1 2) witnessW 0 2 ω‖ ^ (2 : ℝ)) =ᵐ[witnessP]
        fun ω ↦ (lam ^ 2 / 4) * (witnessW 0 (1 / 2 : ℝ≥0) ω) ^ 2 := by
    filter_upwards [ae_sq_ceClamp_witnessXiArr_one_zero] with ω hclamp
    rw [sub_randomizedEulerGrid_ce2_eq lam ω, norm_rpow_two_euclidean_fin_one]
    dsimp only
    calc
      (-((1 / 2 : ℝ) * ceClamp (witnessXiArr 1 0 ω) * (lam * witnessW 0 (1 / 2 : ℝ≥0) ω))) ^ 2
          = (lam ^ 2 / 4) * (ceClamp (witnessXiArr 1 0 ω)) ^ 2 *
              (witnessW 0 (1 / 2 : ℝ≥0) ω) ^ 2 := by ring
      _ = (lam ^ 2 / 4) * (witnessW 0 (1 / 2 : ℝ≥0) ω) ^ 2 := by
        rw [hclamp, mul_one]
  rw [integral_congr_ae hint_ae, integral_const_mul, integral_sq_witnessW (1 / 2 : ℝ≥0)]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hcoe, show lam ^ 2 / 4 * (1 / 2 : ℝ) = lam ^ 2 / 8 by ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (sq_nonneg lam), Real.sqrt_sq_eq_abs]

/-- Case-1 counterexample to literal Lemma 2 (`lemma_error`): under the literal class `InClassF`
without an origin bound `‖b 0‖ ≤ K`, there is no uniform constant `C` bounding
`‖X_n^E(T) - X_{n,M}^{RE}(T)‖_2 ≤ C M^{-1/2}` over all `(H, b) ∈ InClassF`. -/
theorem counterexample_lemma_error_unbounded_b0 :
    ¬ ∃ C : ℝ, ∀ (H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (b : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
        InClassF rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2 H b →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm witnessP 2
            (fun ω ↦ matrixEulerGrid (driftOf rademacherMeasure H) b
                (multidimUniformMesh 1 n) witnessW (fun _ ↦ 0) n ω -
              randomizedEulerGrid H b witnessXiArr M (multidimUniformMesh 1 n)
                witnessW 0 n ω) ≤
            C * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  let lam : ℝ := (max 0 C + 1) * Real.sqrt 8
  have hF : InClassF rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2 ceKernel (ceConstDiff lam) :=
    inClassF_iff.mpr ⟨ceKernel_inClassA, ceConstDiff_inLip lam⟩
  have hle := hC ceKernel (ceConstDiff lam) hF 2 1 (by norm_num) one_pos
  have heq :
      (fun ω ↦ matrixEulerGrid (driftOf rademacherMeasure ceKernel) (ceConstDiff lam)
          (multidimUniformMesh 1 2) witnessW (fun _ ↦ 0) 2 ω -
        randomizedEulerGrid ceKernel (ceConstDiff lam) witnessXiArr 1
          (multidimUniformMesh 1 2) witnessW 0 2 ω) =
        fun ω ↦ ceExactSol lam 1 ω -
          randomizedEulerGrid ceKernel (ceConstDiff lam) witnessXiArr 1
            (multidimUniformMesh 1 2) witnessW 0 2 ω := by
    funext ω
    rw [matrixEulerGrid_ce2_eq]
  rw [heq, LpNorm_sub_randomizedEulerGrid_ce2 lam] at hle
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  have hsqrt_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_nn : 0 ≤ lam := by positivity
  rw [abs_of_nonneg hlam_nn, mul_div_cancel_right₀ _ hsqrt_pos.ne'] at hle
  have hmax : C ≤ max 0 C := le_max_right 0 C
  linarith

/-- Case-1 counterexample to literal Theorem 1 part (E4) (`thm_upper_bound`): under the literal
class `InClassF` without an origin bound `‖b 0‖ ≤ K`, there is no uniform constant `C` bounding
`‖X(T) - X_{n,M}^{RE}(T)‖_2 ≤ C (n^{-1/2} + M^{-1/2})` over all `(H, b) ∈ InClassF`. -/
theorem counterexample_thm_E4_unbounded_b0 :
    ¬ ∃ C : ℝ, ∀ (H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (b : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
        (X : ℝ≥0 → ((Fin 1 → ℕ → C(unitInterval, ℝ)) × (ℕ × ℕ → ℝ)) →
          EuclideanSpace ℝ (Fin 1)),
        InClassF rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2 H b →
        IsMultidimItoSDESolution witnessFiltration witnessW witnessP
          witness_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
          (driftOf rademacherMeasure H) (fun j x ↦ matrixColVec (b x) j) X (fun _ ↦ 0) →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm witnessP 2
            (fun ω ↦ X 1 ω -
              randomizedEulerGrid H b witnessXiArr M (multidimUniformMesh 1 n)
                witnessW 0 n ω) ≤
            C * ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rintro ⟨C, hC⟩
  let lam : ℝ := (2 * max 0 C + 1) * Real.sqrt 8
  have hF : InClassF rademacherMeasure (fun _ ↦ (1 : ℝ)) 1 2 ceKernel (ceConstDiff lam) :=
    inClassF_iff.mpr ⟨ceKernel_inClassA, ceConstDiff_inLip lam⟩
  have hsol := ceExactSol_isMultidimItoSDESolution lam
  have hle := hC ceKernel (ceConstDiff lam) (ceExactSol lam) hF hsol 2 1 (by norm_num) one_pos
  rw [LpNorm_sub_randomizedEulerGrid_ce2 lam] at hle
  have hsqrt_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_nn : 0 ≤ lam := by positivity
  rw [abs_of_nonneg hlam_nn, mul_div_cancel_right₀ _ hsqrt_pos.ne'] at hle
  have hpow_le : ((2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    have h2 : ((2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have hge : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
      exact Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
    simp only [Nat.cast_one, Real.one_rpow]
    linarith
  have hpow_nn : 0 ≤ ((2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    positivity
  have hC_le :
      C * (((2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        2 * max 0 C := by
    calc
      C * (((2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ max 0 C * (((2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 C) hpow_nn
      _ ≤ max 0 C * 2 := mul_le_mul_of_nonneg_left hpow_le (le_max_left 0 C)
      _ = 2 * max 0 C := by ring
  linarith

end CounterexampleLemma2AndThmE4

end Papers.arxiv_2405_20481

end
