module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08468.ContrastFunctions
public import Papers.arxiv_2401_08468.ScoreFunctional

import PaperLib.Probability.Gaussian.GaussianCharacterization.CramerDecomposition
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Determinacy

/-!
# Contrast Properties and Multivariate Gaussian Characterizations for CHF and CGF

Verification of the contrast axioms (`HasContrastProperties`) for characteristic-function (CHF)
and cumulant-generating-function (CGF) contrast functionals, non-Gaussian domain witnesses,
multivariate Gaussian vanishing, and zero-contrast characterizations for noisy Independent Component
Analysis (`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.scalarContrast_chfScalarFunctional_map_add`,
  `Papers.arxiv_2401_08468.scalarContrast_cgfScalarFunctional_map_add`,
  `Papers.arxiv_2401_08468.HasContrastProperties.scalarContrast_map_add_gaussianReal`,
  `Papers.arxiv_2401_08468.HasContrastProperties.vecContrast_map_add_gaussian`.
- `Papers.arxiv_2401_08468.chfContrastDomain`,
  `Papers.arxiv_2401_08468.hasContrastProperties_chfScalarFunctional`,
  `Papers.arxiv_2401_08468.cgfContrastDomain`,
  `Papers.arxiv_2401_08468.hasContrastProperties_cgfScalarFunctional`,
  `Papers.arxiv_2401_08468.threePointSymMeasure`,
  `Papers.arxiv_2401_08468.threePointSymMeasure_mem_chfContrastDomain`,
  `Papers.arxiv_2401_08468.threePointSymMeasure_mem_cgfContrastDomain`,
  `Papers.arxiv_2401_08468.rademacherMeasure_mem_cgfContrastDomain`.
- `Papers.arxiv_2401_08468.chfContrast_multivariateGaussian_eq_zero`,
  `Papers.arxiv_2401_08468.chfContrast_map_multivariateGaussian_eq_zero`,
  `Papers.arxiv_2401_08468.cgfContrast_multivariateGaussian_eq_zero`,
  `Papers.arxiv_2401_08468.cgfContrast_map_multivariateGaussian_eq_zero`.
- `Papers.arxiv_2401_08468.cgfContrast_eq_zero_iff`,
  `Papers.arxiv_2401_08468.chfContrast_eq_zero_iff`,
  `Papers.arxiv_2401_08468.chfContrast_eq_zero_iff_of_symmetric`.
- `Papers.arxiv_2401_08468.isSymmetric_map_sub_self`,
  `Papers.arxiv_2401_08468.isNoisyICAModel_pairwiseDiff`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `§3.2` line 572 (`\label{assump:third}` additive Gaussian noise invariance):
    `HasContrastProperties.scalarContrast_map_add_gaussianReal`,
    `HasContrastProperties.vecContrast_map_add_gaussian`.
  - `§3.2` line 573 & Footnote 2 (pairwise-difference symmetrization):
    `isSymmetric_map_sub_self`, `isNoisyICAModel_pairwiseDiff`.
  - `§3.3` lines 599, 641, `§4` line 668, `§A.4` line 2441 (`\label{assump:third}` properties for
    CHF & CGF): `scalarContrast_chfScalarFunctional_map_add`,
    `scalarContrast_cgfScalarFunctional_map_add`, `chfContrastDomain`,
    `hasContrastProperties_chfScalarFunctional`, `cgfContrastDomain`,
    `hasContrastProperties_cgfScalarFunctional`, `threePointSymMeasure`,
    `rademacherMeasure_mem_cgfContrastDomain`.
  - `§3.3` lines 599, 641 (Gaussian vanishing & `iff` Gaussian characterization):
    `chfContrast_multivariateGaussian_eq_zero`, `cgfContrast_multivariateGaussian_eq_zero`,
    `cgfContrast_eq_zero_iff`, `chfContrast_eq_zero_iff`,
    `chfContrast_eq_zero_iff_of_symmetric`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Matrix MeasureTheory Topology

section PairwiseAdditivityAndDomains

private lemma isProb_map_of_aem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrableExpSet_id_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    integrableExpSet id (P.map X) = integrableExpSet X P := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  exact integrable_map_measure (by fun_prop) hX

private lemma integral_sq_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmemX : MemLp X 2 P) (hmemY : MemLp Y 2 P)
    (hmeanX : ∫ ω, X ω ∂P = 0) :
    ∫ s, s ^ 2 ∂(P.map (fun ω ↦ X ω + Y ω)) =
      ∫ s, s ^ 2 ∂(P.map X) + ∫ s, s ^ 2 ∂(P.map Y) := by
  have hXY_aem : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
  rw [integral_map hXY_aem (by fun_prop), integral_map hX (by fun_prop),
    integral_map hY (by fun_prop)]
  have h1 : Integrable (fun ω ↦ X ω ^ 2) P := hmemX.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (X ω * Y ω)) P :=
    (hmemX.integrable_mul hmemY).const_mul 2
  have h3 : Integrable (fun ω ↦ Y ω ^ 2) P := hmemY.integrable_sq
  have hcross : ∫ ω, X ω * Y ω ∂P = 0 := by
    rw [hXY.integral_fun_mul_eq_mul_integral hmemX.aestronglyMeasurable hmemY.aestronglyMeasurable,
      hmeanX, zero_mul]
  have h12 : Integrable (fun ω ↦ X ω ^ 2 + 2 * (X ω * Y ω)) P := h1.add h2
  rw [show (fun ω ↦ (X ω + Y ω) ^ 2) =
      fun ω ↦ (X ω ^ 2 + 2 * (X ω * Y ω)) + Y ω ^ 2 by ext ω; ring,
    integral_add h12 h3, integral_add h1 h2, integral_const_mul, hcross, mul_zero, add_zero]

/-- Pairwise independent-sum additivity of `scalarContrast chfScalarFunctional` at any frequency `u`
where both marginal characteristic functions are nonzero and `X` has mean zero. -/
theorem scalarContrast_chfScalarFunctional_map_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmemX : MemLp X 2 P) (hmemY : MemLp Y 2 P) (hmeanX : ∫ ω, X ω ∂P = 0)
    {u : ℝ} (hcfX : charFun (P.map X) u ≠ 0) (hcfY : charFun (P.map Y) u ≠ 0) :
    scalarContrast chfScalarFunctional (P.map (fun ω ↦ X ω + Y ω)) u =
      scalarContrast chfScalarFunctional (P.map X) u +
        scalarContrast chfScalarFunctional (P.map Y) u := by
  have hsq : ∫ s, s ^ 2 ∂(P.map (fun ω ↦ X ω + Y ω)) =
      ∫ s, s ^ 2 ∂(P.map X) + ∫ s, s ^ 2 ∂(P.map Y) :=
    integral_sq_map_add_of_indepFun hXY hX hY hmemX hmemY hmeanX
  have hcf_mul : charFun (P.map (fun ω ↦ X ω + Y ω)) u =
      charFun (P.map X) u * charFun (P.map Y) u := by
    rw [hXY.charFun_map_fun_add_eq_mul hX hY, Pi.mul_apply]
  rw [scalarContrast_chfScalarFunctional, scalarContrast_chfScalarFunctional,
    scalarContrast_chfScalarFunctional, hcf_mul, norm_mul, mul_pow,
    Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hcfX))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hcfY)), hsq]
  ring

/-- Pairwise independent-sum additivity of `scalarContrast cgfScalarFunctional` at any point `u` in
the exponential-integrability sets of both summands when `X` has mean zero. -/
theorem scalarContrast_cgfScalarFunctional_map_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmemX : MemLp X 2 P) (hmemY : MemLp Y 2 P) (hmeanX : ∫ ω, X ω ∂P = 0)
    {u : ℝ} (huX : u ∈ integrableExpSet X P) (huY : u ∈ integrableExpSet Y P) :
    scalarContrast cgfScalarFunctional (P.map (fun ω ↦ X ω + Y ω)) u =
      scalarContrast cgfScalarFunctional (P.map X) u +
        scalarContrast cgfScalarFunctional (P.map Y) u := by
  have hsq : ∫ s, s ^ 2 ∂(P.map (fun ω ↦ X ω + Y ω)) =
      ∫ s, s ^ 2 ∂(P.map X) + ∫ s, s ^ 2 ∂(P.map Y) :=
    integral_sq_map_add_of_indepFun hXY hX hY hmemX hmemY hmeanX
  have hXY_aem : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
  have hcgf_add : cgf id (P.map (fun ω ↦ X ω + Y ω)) u =
      cgf id (P.map X) u + cgf id (P.map Y) u := by
    rw [cgf, cgf, cgf, mgf_id_map hXY_aem, mgf_id_map hX, mgf_id_map hY]
    change cgf (X + Y) P u = cgf X P u + cgf Y P u
    exact hXY.cgf_add huX huY
  rw [scalarContrast_cgfScalarFunctional, scalarContrast_cgfScalarFunctional,
    scalarContrast_cgfScalarFunctional, hcgf_add, hsq]
  ring

/-- Domain of centered `L²` probability measures on `ℝ` with everywhere nonvanishing characteristic
function. -/
def chfContrastDomain : Set (Measure ℝ) :=
  {μ : Measure ℝ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ s, s ∂μ = 0 ∧
    ∀ u : ℝ, charFun μ u ≠ 0}

theorem chfContrastDomain_def : chfContrastDomain =
    {μ : Measure ℝ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ s, s ∂μ = 0 ∧
      ∀ u : ℝ, charFun μ u ≠ 0} := rfl

@[simp, grind =]
theorem mem_chfContrastDomain_iff {μ : Measure ℝ} :
    μ ∈ chfContrastDomain ↔ IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ s, s ∂μ = 0 ∧
      ∀ u : ℝ, charFun μ u ≠ 0 := Iff.rfl

/-- `chfScalarFunctional` satisfies `HasContrastProperties` on `chfContrastDomain`. -/
theorem hasContrastProperties_chfScalarFunctional :
    HasContrastProperties chfScalarFunctional chfContrastDomain := by
  refine ⟨⟨fun v ↦ ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, memLp_id_gaussianReal 2, integral_id_gaussianReal, fun u ↦ ?_⟩
    rw [charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  · rintro μ ⟨hprob, hmem, hmean, hcf⟩ c
    have : IsProbabilityMeasure (μ.map (fun s ↦ c * s)) := isProb_map_of_aem (by fun_prop)
    refine ⟨this, (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
        (hmem.const_mul c), ?_, fun u ↦ ?_⟩
    · rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul, hmean, mul_zero]
    · rw [charFun_map_mul]; exact hcf (c * u)
  · intro Ω _ P hP X Y hXY hX hY ⟨_, hmemX_m, hmeanX_m, hcfX⟩ ⟨_, hmemY_m, hmeanY_m, hcfY⟩
    have hmemX : MemLp X 2 P := (memLp_map_measure_iff aestronglyMeasurable_id hX).mp hmemX_m
    have hmemY : MemLp Y 2 P := (memLp_map_measure_iff aestronglyMeasurable_id hY).mp hmemY_m
    have hmeanX : ∫ ω, X ω ∂P = 0 := by
      simpa using (integral_map hX (f := fun s : ℝ ↦ s)
        measurable_id.aestronglyMeasurable).symm.trans hmeanX_m
    have hmeanY : ∫ ω, Y ω ∂P = 0 := by
      simpa using (integral_map hY (f := fun s : ℝ ↦ s)
        measurable_id.aestronglyMeasurable).symm.trans hmeanY_m
    have hXY_aem : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
    have : IsProbabilityMeasure (P.map (fun ω ↦ X ω + Y ω)) := isProb_map_of_aem hXY_aem
    refine ⟨⟨this, (memLp_map_measure_iff aestronglyMeasurable_id hXY_aem).mpr (hmemX.add hmemY),
        ?_, fun u ↦ ?_⟩, fun u ↦ ?_⟩
    · rw [integral_map hXY_aem (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable,
        integral_add (hmemX.integrable one_le_two) (hmemY.integrable one_le_two),
        hmeanX, hmeanY, add_zero]
    · rw [hXY.charFun_map_fun_add_eq_mul hX hY, Pi.mul_apply]
      exact mul_ne_zero (hcfX u) (hcfY u)
    · exact scalarContrast_chfScalarFunctional_map_add hXY hX hY hmemX hmemY hmeanX
        (hcfX u) (hcfY u)
  · rintro μ ⟨hprob, hmem, hmean, _⟩
    exact ⟨scalarContrast_chfScalarFunctional_zero μ,
      deriv_and_iteratedDeriv_two_chfScalarFunctional_zero hmem hmean⟩
  · intro u; exact scalarContrast_chfScalarFunctional_gaussianReal 1 u
  · intro μ _ u; exact scalarContrast_chfScalarFunctional_neg μ u

/-- Domain of centered symmetric probability measures on `ℝ` with everywhere-finite moment
generating function. -/
def cgfContrastDomain : Set (Measure ℝ) :=
  {μ : Measure ℝ | IsProbabilityMeasure μ ∧ integrableExpSet id μ = Set.univ ∧
    ∫ s, s ∂μ = 0 ∧ μ.map Neg.neg = μ}

theorem cgfContrastDomain_def : cgfContrastDomain =
    {μ : Measure ℝ | IsProbabilityMeasure μ ∧ integrableExpSet id μ = Set.univ ∧
      ∫ s, s ∂μ = 0 ∧ μ.map Neg.neg = μ} := rfl

@[simp, grind =]
theorem mem_cgfContrastDomain_iff {μ : Measure ℝ} :
    μ ∈ cgfContrastDomain ↔ IsProbabilityMeasure μ ∧ integrableExpSet id μ = Set.univ ∧
      ∫ s, s ∂μ = 0 ∧ μ.map Neg.neg = μ := Iff.rfl

/-- `cgfScalarFunctional` satisfies `HasContrastProperties` on `cgfContrastDomain`. -/
theorem hasContrastProperties_cgfScalarFunctional :
    HasContrastProperties cgfScalarFunctional cgfContrastDomain := by
  refine ⟨⟨fun v ↦ ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, ?_, integral_id_gaussianReal, ?_⟩
    · ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
      exact integrable_exp_mul_gaussianReal t
    · rw [show (Neg.neg : ℝ → ℝ) = fun s ↦ (-1 : ℝ) * s from funext fun s ↦ by ring,
        gaussianReal_map_const_mul]
      simp
  · rintro μ ⟨hprob, hexp, hmean, hsym⟩ c
    have : IsProbabilityMeasure (μ.map (fun s ↦ c * s)) := isProb_map_of_aem (by fun_prop)
    refine ⟨this, ?_, ?_, ?_⟩
    · rw [integrableExpSet_id_map_eq (by fun_prop)]
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have htc : t * c ∈ integrableExpSet id μ := by rw [hexp]; trivial
      simpa [integrableExpSet, mul_assoc] using htc
    · rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul, hmean, mul_zero]
    · rw [Measure.map_map measurable_neg (by fun_prop),
        show (Neg.neg ∘ fun s : ℝ ↦ c * s) = (fun s : ℝ ↦ c * s) ∘ Neg.neg from
          funext fun s ↦ by simp [mul_neg],
        ← Measure.map_map (by fun_prop) measurable_neg, hsym]
  · intro Ω _ P hP X Y hXY hX hY ⟨_, hexpX_m, hmeanX_m, hsymX⟩ ⟨_, hexpY_m, hmeanY_m, hsymY⟩
    have hexpX : integrableExpSet X P = Set.univ := by rwa [← integrableExpSet_id_map_eq hX]
    have hexpY : integrableExpSet Y P = Set.univ := by rwa [← integrableExpSet_id_map_eq hY]
    have h0X : (0 : ℝ) ∈ interior (integrableExpSet X P) := by simp [hexpX]
    have h0Y : (0 : ℝ) ∈ interior (integrableExpSet Y P) := by simp [hexpY]
    have hmemX : MemLp X 2 P := by simpa using memLp_of_mem_interior_integrableExpSet h0X 2
    have hmemY : MemLp Y 2 P := by simpa using memLp_of_mem_interior_integrableExpSet h0Y 2
    have hmeanX : ∫ ω, X ω ∂P = 0 := by
      simpa using (integral_map hX (f := fun s : ℝ ↦ s)
        measurable_id.aestronglyMeasurable).symm.trans hmeanX_m
    have hmeanY : ∫ ω, Y ω ∂P = 0 := by
      simpa using (integral_map hY (f := fun s : ℝ ↦ s)
        measurable_id.aestronglyMeasurable).symm.trans hmeanY_m
    have hXY_aem : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
    have : IsProbabilityMeasure (P.map (fun ω ↦ X ω + Y ω)) := isProb_map_of_aem hXY_aem
    refine ⟨⟨this, ?_, ?_, ?_⟩, fun u ↦ ?_⟩
    · rw [integrableExpSet_id_map_eq hXY_aem]
      ext t
      have htX : t ∈ integrableExpSet X P := by rw [hexpX]; trivial
      have htY : t ∈ integrableExpSet Y P := by rw [hexpY]; trivial
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hXY.integrable_exp_mul_add htX htY
    · rw [integral_map hXY_aem (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable,
        integral_add (hmemX.integrable one_le_two) (hmemY.integrable one_le_two),
        hmeanX, hmeanY, add_zero]
    · apply Measure.ext_of_charFun
      ext t
      have hneg_cf : ∀ μ : Measure ℝ, charFun (μ.map Neg.neg) t = charFun μ (-t) := fun μ ↦ by
        rw [show μ.map Neg.neg = μ.map ((-1 : ℝ) * ·) from
            congrArg μ.map (funext fun s ↦ by ring),
          charFun_map_mul, neg_one_mul]
      rw [hneg_cf, hXY.charFun_map_fun_add_eq_mul hX hY, Pi.mul_apply, Pi.mul_apply,
        ← hneg_cf (P.map X), ← hneg_cf (P.map Y), hsymX, hsymY]
    · exact scalarContrast_cgfScalarFunctional_map_add hXY hX hY hmemX hmemY hmeanX
        (by rw [hexpX]; trivial) (by rw [hexpY]; trivial)
  · rintro μ ⟨hprob, hexp, hmean, _⟩
    exact ⟨scalarContrast_cgfScalarFunctional_zero μ,
      deriv_and_iteratedDeriv_two_cgfScalarFunctional_zero (by simp [hexp]) hmean⟩
  · intro u; exact scalarContrast_cgfScalarFunctional_gaussianReal 1 u
  · rintro μ ⟨hprob, _, _, hsym⟩ u
    have hmgf_neg : mgf id μ (-u) = mgf id μ u := by
      have hid := mgf_id_map (X := Neg.neg) (μ := μ) measurable_neg.aemeasurable
      rw [hsym] at hid
      have hneg := congrFun hid u
      have hm_eq : mgf (Neg.neg : ℝ → ℝ) μ u = mgf id μ (-u) := by
        simp only [mgf, id_eq, neg_mul, mul_neg]
      exact hm_eq.symm.trans hneg.symm
    rw [scalarContrast_cgfScalarFunctional, scalarContrast_cgfScalarFunctional, cgf, cgf,
      hmgf_neg, neg_sq]

/-- Symmetric centered three-point law `(2 / 3) δ_0 + (1 / 6) δ_{-1} + (1 / 6) δ_1` whose
characteristic function `2 / 3 + (1 / 3) cos u` is strictly positive everywhere. -/
noncomputable def threePointSymMeasure : Measure ℝ :=
  ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (0 : ℝ) +
    (ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (1 : ℝ))

theorem threePointSymMeasure_def : threePointSymMeasure =
    ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (0 : ℝ) +
      (ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (1 : ℝ)) := rfl

/-- `threePointSymMeasure` is a probability measure. -/
instance isProbabilityMeasure_threePointSymMeasure : IsProbabilityMeasure threePointSymMeasure :=
  ⟨by
    simp only [threePointSymMeasure, add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩

/-- Integration against `threePointSymMeasure`. -/
theorem integral_threePointSymMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ s, f s ∂threePointSymMeasure =
      (2 / 3 : ℝ) • f 0 + ((1 / 6 : ℝ) • f (-1) + (1 / 6 : ℝ) • f 1) := by
  have hi0 : Integrable f (ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [threePointSymMeasure, integral_add_measure hi0 (hi1.add_measure hi2),
    integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- Characteristic function formula `charFun threePointSymMeasure u = ↑(2 / 3 + 1 / 3 * cos u)`. -/
@[simp]
theorem charFun_threePointSymMeasure (u : ℝ) :
    charFun threePointSymMeasure u = ↑(2 / 3 + 1 / 3 * Real.cos u) := by
  rw [charFun_apply_real, integral_threePointSymMeasure]
  simp only [Complex.real_smul, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_neg, Complex.ofReal_one, mul_neg]
  rw [show -(↑u : ℂ) * Complex.I = ↑(-u) * Complex.I by simp, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `threePointSymMeasure` belongs to `chfContrastDomain`. -/
theorem threePointSymMeasure_mem_chfContrastDomain :
    threePointSymMeasure ∈ chfContrastDomain := by
  refine ⟨inferInstance, (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_, ?_, ?_⟩
  · refine ((integrable_dirac (a := (0 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
      ENNReal.ofReal_ne_top).add_measure
      (((integrable_dirac (a := (-1 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
        ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (a := (1 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
          ENNReal.ofReal_ne_top))
  · rw [integral_threePointSymMeasure (fun s ↦ s)]; norm_num
  · intro u
    rw [charFun_threePointSymMeasure, Complex.ofReal_ne_zero]
    linarith [Real.neg_one_le_cos u]

/-- `threePointSymMeasure` belongs to `cgfContrastDomain`. -/
theorem threePointSymMeasure_mem_cgfContrastDomain :
    threePointSymMeasure ∈ cgfContrastDomain := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
    refine ((integrable_dirac (a := (0 : ℝ)) (f := fun s : ℝ ↦ Real.exp (t * s))
        (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      (((integrable_dirac (a := (-1 : ℝ)) (f := fun s : ℝ ↦ Real.exp (t * s))
        (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (a := (1 : ℝ)) (f := fun s : ℝ ↦ Real.exp (t * s))
          (by simp)).smul_measure ENNReal.ofReal_ne_top))
  · rw [integral_threePointSymMeasure (fun s ↦ s)]; norm_num
  · have hdir : ∀ x : ℝ, (Measure.dirac x).map Neg.neg = Measure.dirac (-x) := fun x ↦
      Measure.map_dirac' measurable_neg x
    rw [threePointSymMeasure, Measure.map_add _ _ measurable_neg,
      Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable, hdir 0, hdir (-1), hdir 1, neg_zero, neg_neg,
      add_comm (ENNReal.ofReal (1 / 6 : ℝ) • Measure.dirac (1 : ℝ))]

/-- `threePointSymMeasure` is strictly non-Gaussian. -/
theorem threePointSymMeasure_ne_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    threePointSymMeasure ≠ gaussianReal μ v := by
  intro heq
  have hatom : (threePointSymMeasure {(0 : ℝ)}).toReal = 2 / 3 := by
    simp only [threePointSymMeasure, add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ)),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ)),
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_ofReal (by positivity)
  by_cases hv : v = 0
  · subst hv
    rw [heq, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton _)] at hatom
    by_cases hμ : μ = 0
    · subst hμ
      rw [Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply,
        ENNReal.toReal_one] at hatom
      norm_num at hatom
    · rw [Set.indicator_of_notMem (fun h ↦ hμ (Set.mem_singleton_iff.mp h)),
        ENNReal.toReal_zero] at hatom
      norm_num at hatom
  · have := nullSingletonClass_gaussianReal (μ := μ) hv
    rw [heq, measure_singleton] at hatom
    norm_num at hatom

/-- The symmetric Rademacher law belongs to `cgfContrastDomain`. -/
theorem rademacherMeasure_mem_cgfContrastDomain :
    TauCeti.Probability.rademacherMeasure ∈ cgfContrastDomain :=
  ⟨inferInstance, TauCeti.Probability.integrableExpSet_id_rademacherMeasure,
    TauCeti.Probability.integral_id_rademacherMeasure,
    TauCeti.Probability.rademacherMeasure_map_neg⟩

end PairwiseAdditivityAndDomains

section MultivariateGaussianCharacterizations

private lemma icaSecondMoment_posSemidef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    {x : Ω → Fin k → ℝ} (hmem : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    (icaSecondMoment P x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, icaSecondMoment_apply, mul_comm]
  · simp only [star_trivial]
    have hij : ∀ i j : Fin k, Integrable (fun ω ↦ x ω i * x ω j) P :=
      fun i j ↦ (hmem i).integrable_mul (hmem j)
    have hquad : v ⬝ᵥ (icaSecondMoment P x *ᵥ v) = ∫ ω, (v ⬝ᵥ x ω) ^ 2 ∂P := by
      rw [show (fun ω ↦ (v ⬝ᵥ x ω) ^ 2) =
          fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, (v i * v j) * (x ω i * x ω j) by
        ext ω; simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _]
      simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, icaSecondMoment_apply]; ring
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

private lemma icaSecondMoment_multivariateGaussian {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) :
    icaSecondMoment (multivariateGaussian 0 V) WithLp.ofLp = V := by
  ext i j
  rw [icaSecondMoment_apply]
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hV i j
  have hmem : ∀ r : Fin k,
      MemLp (fun w : EuclideanSpace ℝ (Fin k) ↦ w r) 2 (multivariateGaussian 0 V) := fun r ↦
    (memLp_map_measure_iff aestronglyMeasurable_id
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) r).measurable.aemeasurable).mp
      (by rw [(measurePreserving_eval_multivariateGaussian (μ := 0) hV (i := r)).map_eq]
          exact memLp_id_gaussianReal 2)
  have hm_zero : ∀ r : Fin k, ∫ w : EuclideanSpace ℝ (Fin k), w r ∂(multivariateGaussian 0 V) =
      0 := fun r ↦ by
    have hpr := (measurePreserving_eval_multivariateGaussian (μ := 0) hV (i := r)).map_eq
    have hint := integral_map (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) r
      ).measurable.aemeasurable (μ := multivariateGaussian 0 V)
      (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable
    rw [hpr, integral_id_gaussianReal] at hint
    exact hint.symm
  have hsub := covariance_eq_sub (hmem i) (hmem j)
  change cov[fun w : EuclideanSpace ℝ (Fin k) ↦ w i, fun w ↦ w j; multivariateGaussian 0 V] =
    (∫ w, w i * w j ∂multivariateGaussian 0 V) -
      (∫ w, w i ∂multivariateGaussian 0 V) * (∫ w, w j ∂multivariateGaussian 0 V) at hsub
  rw [hcov, hm_zero i, hm_zero j, mul_zero, sub_zero] at hsub
  exact hsub.symm

private lemma map_dotProduct_multivariateGaussian {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) (u : Fin k → ℝ) :
    (multivariateGaussian 0 V).map (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) =
      gaussianReal 0 (u ⬝ᵥ (V *ᵥ u)).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 u)
  rw [show (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) = (L : EuclideanSpace ℝ (Fin k) → ℝ) by
      ext w; simp [L, PiLp.inner_apply, dotProduct, mul_comm],
    IsGaussian.map_eq_gaussianReal L]
  have hmean : (multivariateGaussian 0 V)[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have hvar : Var[L; multivariateGaussian 0 V] = u ⬝ᵥ (V *ᵥ u) := by
    change Var[InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin k)) (WithLp.toLp 2 u);
      multivariateGaussian 0 V] = _
    rw [← covarianceBilinDual_self_eq_variance (IsGaussian.memLp_id _ 2 (by simp)),
      ← covarianceBilin_eq_covarianceBilinDual, covarianceBilin_multivariateGaussian hV]
  rw [hmean, hvar]

/-- `chfContrast` vanishes identically on any centered multivariate Gaussian
`multivariateGaussian 0 V` (`V.PosSemidef`). -/
theorem chfContrast_multivariateGaussian_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) (u : Fin k → ℝ) :
    chfContrast (multivariateGaussian 0 V) WithLp.ofLp u = 0 := by
  have hm_u : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) := by
    simp only [dotProduct]
    have hw : ∀ i, Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
      fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
    fun_prop
  have hcf : ∫ w : EuclideanSpace ℝ (Fin k), Complex.exp (Complex.I * ↑(u ⬝ᵥ w.ofLp))
      ∂(multivariateGaussian 0 V) =
      Complex.exp (-(↑(u ⬝ᵥ (V *ᵥ u)) : ℂ) / 2) := by
    have hg := charFun_gaussianReal (μ := 0) (v := (u ⬝ᵥ (V *ᵥ u)).toNNReal) 1
    rw [← map_dotProduct_multivariateGaussian hV u, charFun_apply_real,
      integral_map hm_u.aemeasurable (by fun_prop)] at hg
    rw [show (fun w : EuclideanSpace ℝ (Fin k) ↦ Complex.exp (Complex.I * ↑(u ⬝ᵥ w.ofLp))) =
        fun w ↦ Complex.exp (↑(1 : ℝ) * ↑(u ⬝ᵥ w.ofLp) * Complex.I) from
      funext fun _ ↦ by simp [mul_comm], hg,
      Real.coe_toNNReal _ (by simpa using hV.dotProduct_mulVec_nonneg u)]
    congr 1; push_cast; ring
  rw [chfContrast_def, icaSecondMoment_multivariateGaussian hV, hcf,
    show (-(↑(u ⬝ᵥ (V *ᵥ u)) : ℂ) / 2) = Complex.ofReal (-(u ⬝ᵥ (V *ᵥ u)) / 2) by
      push_cast; ring,
    Complex.norm_exp_ofReal, ← Real.exp_nat_mul, Real.log_exp]
  ring

/-- `chfContrast` vanishes identically on the pushforward of `multivariateGaussian 0 V` to
`Fin k → ℝ` (`V.PosSemidef`). -/
theorem chfContrast_map_multivariateGaussian_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) (u : Fin k → ℝ) :
    chfContrast ((multivariateGaussian 0 V).map (WithLp.ofLp (p := 2) (V := Fin k → ℝ)))
      id u = 0 := by
  have hm : Measurable (WithLp.ofLp (p := 2) (V := Fin k → ℝ)) :=
    WithLp.measurable_ofLp 2 (Fin k → ℝ)
  have hS : icaSecondMoment ((multivariateGaussian 0 V).map WithLp.ofLp) id = V := by
    rw [icaSecondMoment_map_id hm.aemeasurable, icaSecondMoment_multivariateGaussian hV]
  have hint : ∫ ω : Fin k → ℝ, Complex.exp (Complex.I * ↑(u ⬝ᵥ id ω))
      ∂((multivariateGaussian 0 V).map WithLp.ofLp) =
      ∫ w : EuclideanSpace ℝ (Fin k), Complex.exp (Complex.I * ↑(u ⬝ᵥ w.ofLp))
        ∂(multivariateGaussian 0 V) := by
    refine integral_map hm.aemeasurable ?_
    simp only [dotProduct]; exact (by fun_prop : Continuous _).aestronglyMeasurable
  rw [chfContrast_def, hS, hint]
  simpa [chfContrast_def, icaSecondMoment_multivariateGaussian hV] using
    chfContrast_multivariateGaussian_eq_zero hV u

/-- `cgfContrast` vanishes identically on any centered multivariate Gaussian
`multivariateGaussian 0 V` (`V.PosSemidef`). -/
theorem cgfContrast_multivariateGaussian_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) (u : Fin k → ℝ) :
    cgfContrast (multivariateGaussian 0 V) WithLp.ofLp u = 0 := by
  have hm_u : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) := by
    simp only [dotProduct]
    have hw : ∀ i, Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
      fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
    fun_prop
  have hcgf : cgf (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) (multivariateGaussian 0 V) 1 =
      (1 / 2) * (u ⬝ᵥ (V *ᵥ u)) := by
    have hg := cgf_gaussianReal (μ := 0) (v := (u ⬝ᵥ (V *ᵥ u)).toNNReal) HasLaw.id 1
    rw [← map_dotProduct_multivariateGaussian hV u, cgf, mgf_id_map hm_u.aemeasurable] at hg
    rw [cgf, hg, Real.coe_toNNReal _ (by simpa using hV.dotProduct_mulVec_nonneg u)]
    ring
  rw [cgfContrast_def, icaSecondMoment_multivariateGaussian hV, hcgf, sub_self]

/-- `cgfContrast` vanishes identically on the pushforward of `multivariateGaussian 0 V` to
`Fin k → ℝ` (`V.PosSemidef`). -/
theorem cgfContrast_map_multivariateGaussian_eq_zero {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V.PosSemidef) (u : Fin k → ℝ) :
    cgfContrast ((multivariateGaussian 0 V).map (WithLp.ofLp (p := 2) (V := Fin k → ℝ)))
      id u = 0 := by
  have hm : Measurable (WithLp.ofLp (p := 2) (V := Fin k → ℝ)) :=
    WithLp.measurable_ofLp 2 (Fin k → ℝ)
  have hS : icaSecondMoment ((multivariateGaussian 0 V).map WithLp.ofLp) id = V := by
    rw [icaSecondMoment_map_id hm.aemeasurable, icaSecondMoment_multivariateGaussian hV]
  have hcgf : cgf (fun y : Fin k → ℝ ↦ u ⬝ᵥ id y) ((multivariateGaussian 0 V).map WithLp.ofLp) 1 =
      cgf (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) (multivariateGaussian 0 V) 1 := by
    rw [cgf, cgf, mgf_map hm.aemeasurable (by
      simp only [dotProduct]; exact (by fun_prop : Continuous _).aestronglyMeasurable)]
    rfl
  rw [cgfContrast_def, hS, hcgf]
  simpa [cgfContrast_def, icaSecondMoment_multivariateGaussian hV] using
    cgfContrast_multivariateGaussian_eq_zero hV u

private lemma strongDual_euclideanSpace_apply {k : ℕ}
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) :
    ∃ v : Fin k → ℝ, ∀ w : EuclideanSpace ℝ (Fin k), L w = v ⬝ᵥ w.ofLp := by
  refine ⟨fun i ↦ L (WithLp.toLp 2 (Pi.single i 1)), fun w ↦ ?_⟩
  have hw : w = ∑ i : Fin k, w.ofLp i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
    ext j
    simp [Pi.single_apply]
  nth_rw 1 [hw]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma ext_multivariateGaussian_of_forall_proj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {x : Ω → Fin k → ℝ} (hx : Measurable x)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (hproj : ∀ v : Fin k → ℝ, P.map (fun ω ↦ v ⬝ᵥ x ω) =
      gaussianReal 0 (v ⬝ᵥ (S *ᵥ v)).toNNReal) :
    P.map (fun ω ↦ WithLp.toLp 2 (x ω)) = multivariateGaussian 0 S := by
  have hxLp : Measurable (fun ω ↦ WithLp.toLp 2 (x ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hx
  have : IsProbabilityMeasure (P.map (fun ω ↦ WithLp.toLp 2 (x ω))) :=
    ⟨by rw [Measure.map_apply hxLp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFunDual
  ext L
  obtain ⟨v, hv⟩ := strongDual_euclideanSpace_apply L
  have hcomp_ν : (L : EuclideanSpace ℝ (Fin k) → ℝ) ∘ (fun ω ↦ WithLp.toLp 2 (x ω)) =
      fun ω ↦ v ⬝ᵥ x ω := funext fun ω ↦ hv (WithLp.toLp 2 (x ω))
  have hcomp_g : (L : EuclideanSpace ℝ (Fin k) → ℝ) =
      fun w : EuclideanSpace ℝ (Fin k) ↦ v ⬝ᵥ w.ofLp := funext hv
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hxLp, hcomp_ν, hproj v,
    hcomp_g, map_dotProduct_multivariateGaussian hS v]

/-- Centered Gaussian characterization via CGF contrast: for an `L²` random vector `x` whose
linear projections all have finite exponential moments near `0`, `cgfContrast P x` vanishes
identically if and only if the law of `x` is `multivariateGaussian 0 (icaSecondMoment P x)`. -/
theorem cgfContrast_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {x : Ω → Fin k → ℝ} (hx : Measurable x)
    (hmem : ∀ i, MemLp (fun ω ↦ x ω i) 2 P)
    (hexp : ∀ v : Fin k → ℝ, 0 ∈ interior (integrableExpSet (fun ω ↦ v ⬝ᵥ x ω) P)) :
    (∀ u : Fin k → ℝ, cgfContrast P x u = 0) ↔
      P.map (fun ω ↦ WithLp.toLp 2 (x ω)) = multivariateGaussian 0 (icaSecondMoment P x) := by
  have hS : (icaSecondMoment P x).PosSemidef := icaSecondMoment_posSemidef P hmem
  have hxLp : Measurable (fun ω ↦ WithLp.toLp 2 (x ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hx
  refine ⟨fun hzero ↦ ext_multivariateGaussian_of_forall_proj hx hS fun v ↦ ?_, fun hmap u ↦ ?_⟩
  · let μ_v := P.map (fun ω ↦ v ⬝ᵥ x ω)
    have hm_v : Measurable (fun ω ↦ v ⬝ᵥ x ω) := by
      simp only [dotProduct]
      have hxi : ∀ i, Measurable (fun ω ↦ x ω i) := fun i ↦ (measurable_pi_apply i).comp hx
      fun_prop
    have : IsProbabilityMeasure μ_v := isProb_map_of_aem hm_v.aemeasurable
    have h0_v : (0 : ℝ) ∈ interior (integrableExpSet id μ_v) := by
      rw [integrableExpSet_id_map_eq hm_v.aemeasurable]; exact hexp v
    refine TauCeti.Measure.ext_of_mgf h0_v ?_
    filter_upwards [isOpen_interior.mem_nhds (hexp v)] with t ht
    have ht_mem : Integrable (fun ω ↦ Real.exp (t * (v ⬝ᵥ x ω))) P := interior_subset ht
    have hdot_tv : (fun ω ↦ (t • v) ⬝ᵥ x ω) = fun ω ↦ t * (v ⬝ᵥ x ω) :=
      funext fun ω ↦ by rw [smul_dotProduct, smul_eq_mul]
    have h1_mem : Integrable (fun ω ↦ Real.exp (1 * ((t • v) ⬝ᵥ x ω))) P := by
      simpa [one_mul, hdot_tv] using ht_mem
    have hhz := hzero (t • v)
    rw [cgfContrast_def, sub_eq_zero] at hhz
    have hmgf_eq : mgf id μ_v t = Real.exp (cgf (fun ω ↦ (t • v) ⬝ᵥ x ω) P 1) := by
      rw [mgf_id_map hm_v.aemeasurable, exp_cgf h1_mem]
      simp [mgf]
    have hquad_tv : (t • v) ⬝ᵥ (icaSecondMoment P x *ᵥ (t • v)) =
        t ^ 2 * (v ⬝ᵥ (icaSecondMoment P x *ᵥ v)) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hmgf_eq, hhz, hquad_tv, mgf_gaussianReal HasLaw.id, zero_mul, zero_add,
      Real.coe_toNNReal _ (by simpa using hS.dotProduct_mulVec_nonneg v)]
    congr 1; ring
  · have hm_u : Measurable (fun ω ↦ u ⬝ᵥ x ω) := by
      simp only [dotProduct]
      have hxi : ∀ i, Measurable (fun ω ↦ x ω i) := fun i ↦ (measurable_pi_apply i).comp hx
      fun_prop
    have hcgf_map : cgf (fun ω ↦ u ⬝ᵥ x ω) P 1 =
        cgf (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp)
          (multivariateGaussian 0 (icaSecondMoment P x)) 1 := by
      rw [cgf, cgf, ← mgf_id_map hm_u.aemeasurable,
        show (fun ω ↦ u ⬝ᵥ x ω) = (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) ∘
          (fun ω ↦ WithLp.toLp 2 (x ω)) from rfl,
        ← Measure.map_map (by
          simp only [dotProduct]
          have hw : ∀ i, Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
            fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
          fun_prop) hxLp, hmap, mgf_id_map (by
          simp only [dotProduct]
          have hw : ∀ i, Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
            fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
          fun_prop)]
    have hS_eq : icaSecondMoment (multivariateGaussian 0 (icaSecondMoment P x)) WithLp.ofLp =
        icaSecondMoment P x := icaSecondMoment_multivariateGaussian hS
    have hg0 := cgfContrast_multivariateGaussian_eq_zero hS u
    rw [cgfContrast_def, hS_eq] at hg0
    rw [cgfContrast_def, hcgf_map]
    exact hg0

/-- Unconditional centered Gaussian characterization via CHF contrast: for an `L²` random vector
`x`, `chfContrast P x` vanishes identically if and only if the law of `x` is
`multivariateGaussian 0 (icaSecondMoment P x)`. -/
theorem chfContrast_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {x : Ω → Fin k → ℝ} (hx : Measurable x)
    (hmem : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    (∀ u : Fin k → ℝ, chfContrast P x u = 0) ↔
      P.map (fun ω ↦ WithLp.toLp 2 (x ω)) = multivariateGaussian 0 (icaSecondMoment P x) := by
  have hS : (icaSecondMoment P x).PosSemidef := icaSecondMoment_posSemidef P hmem
  have hxLp : Measurable (fun ω ↦ WithLp.toLp 2 (x ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hx
  refine ⟨fun hzero ↦ ext_multivariateGaussian_of_forall_proj hx hS fun v ↦ ?_, fun hmap u ↦ ?_⟩
  · let μ_v := P.map (fun ω ↦ v ⬝ᵥ x ω)
    have hm_v : Measurable (fun ω ↦ v ⬝ᵥ x ω) := by
      simp only [dotProduct]
      have hxi : ∀ i, Measurable (fun ω ↦ x ω i) := fun i ↦ (measurable_pi_apply i).comp hx
      fun_prop
    have : IsProbabilityMeasure μ_v := isProb_map_of_aem hm_v.aemeasurable
    have hmem_v : MemLp id 2 μ_v := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id hm_v.aemeasurable]
      simp only [Function.comp_def, id_eq, dotProduct]
      exact memLp_finsetSum Finset.univ fun i _ ↦ (hmem i).const_mul (v i)
    let σ2 : ℝ := v ⬝ᵥ (icaSecondMoment P x *ᵥ v)
    change μ_v = gaussianReal 0 σ2.toNNReal
    have hσ2_nonneg : 0 ≤ σ2 := by simpa [σ2] using hS.dotProduct_mulVec_nonneg v
    have hσ2_int : ∫ s : ℝ, s ^ 2 ∂μ_v = σ2 := by
      rw [integral_map hm_v.aemeasurable (by fun_prop)]
      have hij : ∀ i j : Fin k, Integrable (fun ω ↦ x ω i * x ω j) P :=
        fun i j ↦ (hmem i).integrable_mul (hmem j)
      rw [show (fun ω ↦ (v ⬝ᵥ x ω) ^ 2) =
          fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, (v i * v j) * (x ω i * x ω j) by
        ext ω; simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _]
      simp only [σ2, dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, icaSecondMoment_apply]; ring
    rcases eq_or_lt_of_le hσ2_nonneg with h0 | hpos
    · have hsq_ae : (fun s : ℝ ↦ s ^ 2) =ᵐ[μ_v] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg s) hmem_v.integrable_sq).mp
          (hσ2_int.trans h0.symm)
      have hae : (id : ℝ → ℝ) =ᵐ[μ_v] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hsq_ae] with s hs
        exact sq_eq_zero_iff.mp hs
      have hdir : μ_v = Measure.dirac 0 := by
        calc μ_v = μ_v.map id := Measure.map_id.symm
          _ = μ_v.map (fun _ : ℝ ↦ (0 : ℝ)) := Measure.map_congr hae
          _ = Measure.dirac 0 := by simp [Measure.map_const]
      rw [hdir, ← gaussianReal_zero_var]
      congr 1
      simp [← h0]
    · have hcf_int : ∀ t : ℝ, ∫ ω, Complex.exp (Complex.I * ↑((t • v) ⬝ᵥ x ω)) ∂P =
          charFun μ_v t := fun t ↦ by
        rw [charFun_apply_real, integral_map hm_v.aemeasurable (by fun_prop)]
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        simp only [smul_dotProduct, smul_eq_mul]; push_cast; ring_nf
      have hquad_tv : ∀ t : ℝ, (t • v) ⬝ᵥ (icaSecondMoment P x *ᵥ (t • v)) = t ^ 2 * σ2 :=
        fun t ↦ by
          simp only [σ2]
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
      have hlog_eq : ∀ t : ℝ, Real.log (‖charFun μ_v t‖ ^ 2) + t ^ 2 * σ2 = 0 := fun t ↦ by
        have hhz := hzero (t • v)
        rwa [chfContrast_def, hcf_int, hquad_tv] at hhz
      have hnorm_sq : ∀ t : ℝ, ‖charFun μ_v t‖ ^ 2 = Real.exp (-(t ^ 2 * σ2)) := fun t ↦ by
        by_cases ht : t = 0
        · subst ht; simp [charFun_zero]
        · have hlog : Real.log (‖charFun μ_v t‖ ^ 2) = -(t ^ 2 * σ2) := by linarith [hlog_eq t]
          have hneg : -(t ^ 2 * σ2) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ht) hpos.ne')
          have hsq_ne : ‖charFun μ_v t‖ ^ 2 ≠ 0 :=
            fun h0' ↦ hneg (by rw [← hlog, h0', Real.log_zero])
          have hsq_pos : 0 < ‖charFun μ_v t‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hsq_ne.symm
          rw [← Real.exp_log hsq_pos, hlog]
      have : IsProbabilityMeasure (μ_v.map Neg.neg) :=
        isProb_map_of_aem measurable_neg.aemeasurable
      have hcf_neg : ∀ t : ℝ, charFun (μ_v.map Neg.neg) t = starRingEnd ℂ (charFun μ_v t) :=
        fun t ↦ by
          rw [show μ_v.map Neg.neg = μ_v.map ((-1 : ℝ) * ·) from
              congrArg μ_v.map (funext fun s ↦ by ring),
            charFun_map_mul, neg_one_mul, charFun_neg]
      have hconv_eq : μ_v ∗ μ_v.map Neg.neg = gaussianReal 0 (2 * σ2.toNNReal) := by
        apply Measure.ext_of_charFun
        ext t
        rw [charFun_conv, hcf_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_sq t,
          charFun_gaussianReal]
        simp only [Complex.ofReal_zero, NNReal.coe_mul, NNReal.coe_ofNat,
          Real.coe_toNNReal _ hσ2_nonneg, Complex.ofReal_exp]
        congr 1; push_cast; ring
      obtain ⟨m₁, _, v₁, _, hμv, _, _, _⟩ :=
        PaperLib.ProbabilityTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal hconv_eq
      have hv1 : (v₁ : ℝ) = σ2 := by
        have h1_a := hnorm_sq 1
        have h1_b : ‖charFun μ_v 1‖ ^ 2 = Real.exp (-(v₁ : ℝ)) := by
          rw [hμv, charFun_gaussianReal, Complex.norm_exp, ← Real.exp_nat_mul]
          congr 1
          simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, Complex.sub_re,
            Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
            Complex.I_im, sub_self, zero_sub, Complex.div_ofNat_re, Nat.cast_ofNat]
          ring
        have hexp : Real.exp (-(v₁ : ℝ)) = Real.exp (-σ2) := by
          rw [← h1_b, h1_a]; congr 1; ring
        linarith [Real.exp_injective hexp]
      have hm1 : m₁ = 0 := by
        have hvar := variance_id_gaussianReal (μ := m₁) (v := v₁)
        rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
        simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
        have hint_g : ∫ s : ℝ, s ^ 2 ∂gaussianReal m₁ v₁ = σ2 := by
          rw [← hμv]; exact hσ2_int
        rw [hint_g, hv1] at hvar
        have hm1_sq : m₁ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hm1_sq
      have hv1_nn : v₁ = σ2.toNNReal :=
        NNReal.eq (by rw [hv1, Real.coe_toNNReal _ hσ2_nonneg])
      rw [hμv, hm1, hv1_nn]
  · have hcf_map : ∫ ω, Complex.exp (Complex.I * ↑(u ⬝ᵥ x ω)) ∂P =
        ∫ w : EuclideanSpace ℝ (Fin k), Complex.exp (Complex.I * ↑(u ⬝ᵥ w.ofLp))
          ∂(multivariateGaussian 0 (icaSecondMoment P x)) := by
      have hm_w : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦
          Complex.exp (Complex.I * ↑(u ⬝ᵥ w.ofLp))) := by
        simp only [dotProduct]
        have hw : ∀ i, Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
          fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
        fun_prop
      rw [← hmap, integral_map hxLp.aemeasurable hm_w.aestronglyMeasurable]
    have hS_eq : icaSecondMoment (multivariateGaussian 0 (icaSecondMoment P x)) WithLp.ofLp =
        icaSecondMoment P x := icaSecondMoment_multivariateGaussian hS
    have hg0 := chfContrast_multivariateGaussian_eq_zero hS u
    rw [chfContrast_def, hS_eq] at hg0
    rw [chfContrast_def, hcf_map]
    exact hg0

/-- Centered Gaussian characterization via CHF contrast for symmetric `L²` random vectors: if
`P.map (fun ω ↦ -x ω) = P.map x`, then `chfContrast P x` vanishes identically if and only if
the law of `x` is `multivariateGaussian 0 (icaSecondMoment P x)`. -/
theorem chfContrast_eq_zero_iff_of_symmetric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {x : Ω → Fin k → ℝ} (hx : Measurable x)
    (hmem : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (_hsym : P.map (fun ω ↦ -x ω) = P.map x) :
    (∀ u : Fin k → ℝ, chfContrast P x u = 0) ↔
      P.map (fun ω ↦ WithLp.toLp 2 (x ω)) = multivariateGaussian 0 (icaSecondMoment P x) :=
  chfContrast_eq_zero_iff hx hmem

end MultivariateGaussianCharacterizations

section GaussianInvarianceAndSymmetrization

/-- Additive independent centered Gaussian invariance of `scalarContrast` under
`HasContrastProperties`: adding an independent `gaussianReal 0 v` random variable leaves
`scalarContrast Φ (P.map X) u` unchanged. -/
theorem HasContrastProperties.scalarContrast_map_add_gaussianReal
    {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)} (hΦ : HasContrastProperties Φ 𝓜)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X G : Ω → ℝ} (hXG : IndepFun X G P) (hX : AEMeasurable X P) (hG : AEMeasurable G P)
    (hX𝓜 : P.map X ∈ 𝓜) {v : ℝ≥0} (hG_law : P.map G = gaussianReal 0 v) (u : ℝ) :
    scalarContrast Φ (P.map (fun ω ↦ X ω + G ω)) u = scalarContrast Φ (P.map X) u := by
  have hG𝓜 : P.map G ∈ 𝓜 := hG_law ▸ hΦ.1.1 v
  rw [hΦ.scalarContrast_map_add P hXG hX hG hX𝓜 hG𝓜 u, hG_law,
    hΦ.scalarContrast_gaussianReal v u, add_zero]

/-- Multivariate additive independent centered Gaussian invariance of `vecContrast` under
`HasContrastProperties`: adding an independent centered multivariate Gaussian noise vector
`G ~ multivariateGaussian 0 V` leaves `vecContrast Φ P X u` unchanged whenever `u ⬝ᵥ X` has
law in `𝓜`. -/
theorem HasContrastProperties.vecContrast_map_add_gaussian
    {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)} (hΦ : HasContrastProperties Φ 𝓜)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} {X G : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hXG : IndepFun X G P) (hX : AEMeasurable X P) (hG : AEMeasurable G P)
    (hV : V.PosSemidef)
    (hG_law : P.map (fun ω ↦ WithLp.toLp 2 (G ω)) = multivariateGaussian 0 V)
    (u : Fin k → ℝ) (huX : P.map (fun ω ↦ u ⬝ᵥ X ω) ∈ 𝓜) :
    vecContrast Φ P (fun ω ↦ X ω + G ω) u = vecContrast Φ P X u := by
  have hm_dot : Measurable (fun y : Fin k → ℝ ↦ u ⬝ᵥ y) := by
    simp only [dotProduct]
    have hy : ∀ i, Measurable (fun y : Fin k → ℝ ↦ y i) := measurable_pi_apply
    fun_prop
  have hXG_u : IndepFun (fun ω ↦ u ⬝ᵥ X ω) (fun ω ↦ u ⬝ᵥ G ω) P := hXG.comp hm_dot hm_dot
  have hX_u : AEMeasurable (fun ω ↦ u ⬝ᵥ X ω) P := hm_dot.comp_aemeasurable hX
  have hG_u : AEMeasurable (fun ω ↦ u ⬝ᵥ G ω) P := hm_dot.comp_aemeasurable hG
  have hG_Lp : AEMeasurable (fun ω ↦ WithLp.toLp 2 (G ω)) P :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp_aemeasurable hG
  have hG_u_law : P.map (fun ω ↦ u ⬝ᵥ G ω) = gaussianReal 0 (u ⬝ᵥ (V *ᵥ u)).toNNReal := by
    rw [show (fun ω ↦ u ⬝ᵥ G ω) = (fun w : EuclideanSpace ℝ (Fin k) ↦ u ⬝ᵥ w.ofLp) ∘
        (fun ω ↦ WithLp.toLp 2 (G ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by
        simp only [dotProduct]
        have hw : ∀ i, Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦ w.ofLp i) :=
          fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable
        fun_prop) hG_Lp, hG_law, map_dotProduct_multivariateGaussian hV u]
  rw [vecContrast_def, vecContrast_def, ← scalarContrast_one Φ, ← scalarContrast_one Φ,
    show (fun ω ↦ u ⬝ᵥ (X ω + G ω)) = fun ω ↦ u ⬝ᵥ X ω + u ⬝ᵥ G ω from
      funext fun ω ↦ dotProduct_add u (X ω) (G ω)]
  exact hΦ.scalarContrast_map_add_gaussianReal P hXG_u hX_u hG_u huX hG_u_law 1

/-- Symmetry under negation of the pairwise-difference distribution
`(P.prod P).map (fun ω ↦ X ω.1 - X ω.2)` for any `P`-a.e. measurable map `X` into a
measurable additive commutative group. -/
theorem isSymmetric_map_sub_self {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddCommGroup E] [MeasurableSub₂ E] [MeasurableNeg E] (P : Measure Ω) [SFinite P]
    {X : Ω → E} (hX : AEMeasurable X P) :
    ((P.prod P).map (fun ω : Ω × Ω ↦ X ω.1 - X ω.2)).map Neg.neg =
      (P.prod P).map (fun ω : Ω × Ω ↦ X ω.1 - X ω.2) := by
  have h1 : AEMeasurable (fun ω : Ω × Ω ↦ X ω.1) (P.prod P) := by
    refine AEMeasurable.comp_measurable ?_ measurable_fst
    rw [Measure.map_fst_prod]
    exact hX.smul_measure _
  have h2 : AEMeasurable (fun ω : Ω × Ω ↦ X ω.2) (P.prod P) := by
    refine AEMeasurable.comp_measurable ?_ measurable_snd
    rw [Measure.map_snd_prod]
    exact hX.smul_measure _
  have hsub : AEMeasurable (fun ω : Ω × Ω ↦ X ω.1 - X ω.2) (P.prod P) := h1.sub h2
  have hswap : AEMeasurable (fun ω : Ω × Ω ↦ X ω.1 - X ω.2) ((P.prod P).map Prod.swap) := by
    rw [Measure.prod_swap]; exact hsub
  rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hsub]
  have hcomp : (Neg.neg ∘ fun ω : Ω × Ω ↦ X ω.1 - X ω.2) =
      (fun ω : Ω × Ω ↦ X ω.1 - X ω.2) ∘ Prod.swap := by
    ext ω; simp [neg_sub]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hswap measurable_swap.aemeasurable,
    Measure.prod_swap]

private lemma map_sub_self_eq_conv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    (P.prod P).map (fun ω : Ω × Ω ↦ X ω.1 - X ω.2) =
      (P.map X) ∗ ((P.map X).map Neg.neg) := by
  have h1 : Measurable (fun ω : Ω × Ω ↦ X ω.1) := hX.comp measurable_fst
  have h2 : Measurable (fun ω : Ω × Ω ↦ -X ω.2) := measurable_neg.comp (hX.comp measurable_snd)
  have hind : IndepFun (fun ω : Ω × Ω ↦ X ω.1) (fun ω : Ω × Ω ↦ -X ω.2) (P.prod P) :=
    (indepFun_prod hX hX).comp measurable_id measurable_neg
  have hmap1 : (P.prod P).map (fun ω : Ω × Ω ↦ X ω.1) = P.map X := by
    rw [show (fun ω : Ω × Ω ↦ X ω.1) = X ∘ Prod.fst from rfl,
      ← Measure.map_map hX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap2 : (P.prod P).map (fun ω : Ω × Ω ↦ -X ω.2) = (P.map X).map Neg.neg := by
    rw [show (fun ω : Ω × Ω ↦ -X ω.2) = Neg.neg ∘ (X ∘ Prod.snd) from rfl,
      ← Measure.map_map measurable_neg (hX.comp measurable_snd),
      ← Measure.map_map hX measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [show (fun ω : Ω × Ω ↦ X ω.1 - X ω.2) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω : Ω × Ω ↦ (X ω.1, -X ω.2)) from
        funext fun ω ↦ sub_eq_add_neg (X ω.1) (X ω.2),
    ← Measure.map_map (by fun_prop) (h1.prodMk h2),
    (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).mp hind,
    hmap1, hmap2]
  rfl

private lemma iIndepFun_pairwiseDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} {z : Ω → Fin k → ℝ} (hmz : Measurable z)
    (hind_z : iIndepFun (fun i ω ↦ z ω i) P) :
    iIndepFun (fun i (ω : Ω × Ω) ↦ (z ω.1 - z ω.2) i) (P.prod P) := by
  have hzm : ∀ i, Measurable (fun ω ↦ z ω i) := fun i ↦ (measurable_pi_apply i).comp hmz
  let Z : Fin k → (Ω × Ω) → ℝ := fun i ω ↦ z ω.1 i - z ω.2 i
  have hZm : ∀ i, Measurable (Z i) := fun i ↦
    ((hzm i).comp measurable_fst).sub ((hzm i).comp measurable_snd)
  change iIndepFun Z (P.prod P)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZm i).aemeasurable]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpi_m : Measurable (fun (ω : Ω × Ω) i ↦ Z i ω) := measurable_pi_iff.mpr hZm
  rw [Measure.map_apply hpi_m (MeasurableSet.univ_pi hs)]
  let E : Set (Ω × Ω) := (fun (ω : Ω × Ω) i ↦ Z i ω) ⁻¹' Set.univ.pi s
  have hE : MeasurableSet E := hpi_m (MeasurableSet.univ_pi hs)
  rw [Measure.prod_apply_symm hE]
  let g : Fin k → ℝ → ℝ≥0∞ := fun i y ↦
    ∫⁻ ω₁, ({p : Ω × ℝ | z p.1 i - p.2 ∈ s i}).indicator (fun _ ↦ 1) (ω₁, y) ∂P
  have hg_m : ∀ i, Measurable (g i) := fun i ↦ by
    have hEi : MeasurableSet {p : Ω × ℝ | z p.1 i - p.2 ∈ s i} :=
      (((hzm i).comp measurable_fst).sub measurable_snd) (hs i)
    exact (measurable_const.indicator hEi).lintegral_prod_left'
  have h_eq_prod : ∀ ω₂ : Ω, P ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' E) = ∏ i : Fin k, g i (z ω₂ i) := by
    intro ω₂
    have hpre : ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' E) =
        ⋂ i ∈ (Finset.univ : Finset (Fin k)),
          (fun ω₁ ↦ z ω₁ i) ⁻¹' ((fun r ↦ r - z ω₂ i) ⁻¹' s i) := by
      ext ω₁; simp [E, Z]
    rw [hpre, hind_z.measure_inter_preimage_eq_mul Finset.univ
      fun i _ ↦ (measurable_sub_const (z ω₂ i)) (hs i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsi : MeasurableSet {ω₁ : Ω | z ω₁ i - z ω₂ i ∈ s i} :=
      ((hzm i).sub_const (z ω₂ i)) (hs i)
    rw [show ((fun ω₁ ↦ z ω₁ i) ⁻¹' ((fun r ↦ r - z ω₂ i) ⁻¹' s i)) =
        {ω₁ : Ω | z ω₁ i - z ω₂ i ∈ s i} from rfl,
      ← lintegral_indicator_one hsi]
    simp only [g]
    refine lintegral_congr_ae (ae_of_all P fun ω₁ ↦ ?_)
    by_cases hmem : z ω₁ i - z ω₂ i ∈ s i <;> simp [hmem]
  simp_rw [h_eq_prod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i ω₂ ↦ g i (z ω₂ i))
      (hind_z.comp g hg_m) (fun i ↦ (hg_m i).comp (hzm i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hEi_prod : MeasurableSet {ω : Ω × Ω | Z i ω ∈ s i} := (hZm i) (hs i)
  rw [Measure.map_apply (hZm i) (hs i),
    show (Z i ⁻¹' s i) = {ω : Ω × Ω | Z i ω ∈ s i} from rfl,
    Measure.prod_apply_symm hEi_prod]
  refine lintegral_congr_ae (ae_of_all P fun ω₂ ↦ ?_)
  dsimp only
  have hsi : MeasurableSet {ω₁ : Ω | z ω₁ i - z ω₂ i ∈ s i} :=
    ((hzm i).sub_const (z ω₂ i)) (hs i)
  rw [show ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' {ω : Ω × Ω | Z i ω ∈ s i}) =
      {ω₁ : Ω | z ω₁ i - z ω₂ i ∈ s i} from rfl,
    ← lintegral_indicator_one hsi]
  simp only [g]
  refine lintegral_congr_ae (ae_of_all P fun ω₁ ↦ ?_)
  by_cases hmem : z ω₁ i - z ω₂ i ∈ s i <;> simp [hmem]

private lemma indepFun_pairwiseDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} {z g : Ω → Fin k → ℝ} (hmz : Measurable z)
    (hmg : Measurable g) (hind_zg : IndepFun z g P) :
    IndepFun (fun ω : Ω × Ω ↦ z ω.1 - z ω.2) (fun ω : Ω × Ω ↦ g ω.1 - g ω.2) (P.prod P) := by
  let z₂ : Ω × Ω → Fin k → ℝ := fun ω ↦ z ω.1 - z ω.2
  let g₂ : Ω × Ω → Fin k → ℝ := fun ω ↦ g ω.1 - g ω.2
  have hmz₂ : Measurable z₂ := (hmz.comp measurable_fst).sub (hmz.comp measurable_snd)
  have hmg₂ : Measurable g₂ := (hmg.comp measurable_fst).sub (hmg.comp measurable_snd)
  change z₂ ⟂ᵢ[P.prod P] g₂
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  rw [Measure.prod_apply_symm ((hmz₂ hA).inter (hmg₂ hB)),
    Measure.prod_apply_symm (hmz₂ hA), Measure.prod_apply_symm (hmg₂ hB)]
  let f₁ : (Fin k → ℝ) → ℝ≥0∞ := fun y ↦
    ∫⁻ ω₁, ({p : Ω × (Fin k → ℝ) | z p.1 - p.2 ∈ A}).indicator (fun _ ↦ 1) (ω₁, y) ∂P
  let f₂ : (Fin k → ℝ) → ℝ≥0∞ := fun y ↦
    ∫⁻ ω₁, ({p : Ω × (Fin k → ℝ) | g p.1 - p.2 ∈ B}).indicator (fun _ ↦ 1) (ω₁, y) ∂P
  have hf₁ : AEMeasurable f₁ (P.map z) :=
    (measurable_const.indicator
      (((hmz.comp measurable_fst).sub measurable_snd) hA)).aemeasurable.lintegral_prod_left'
  have hf₂ : AEMeasurable f₂ (P.map g) :=
    (measurable_const.indicator
      (((hmg.comp measurable_fst).sub measurable_snd) hB)).aemeasurable.lintegral_prod_left'
  have hf₁_eq : ∀ ω₂ : Ω, P ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (z₂ ⁻¹' A)) = f₁ (z ω₂) := fun ω₂ ↦ by
    have hsi : MeasurableSet {ω₁ : Ω | z ω₁ - z ω₂ ∈ A} := (hmz.sub_const (z ω₂)) hA
    rw [show (fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (z₂ ⁻¹' A) = {ω₁ : Ω | z ω₁ - z ω₂ ∈ A} from rfl,
      ← lintegral_indicator_one hsi]
    refine lintegral_congr_ae (ae_of_all P fun ω₁ ↦ ?_)
    by_cases hmem : z ω₁ - z ω₂ ∈ A <;> simp [hmem]
  have hf₂_eq : ∀ ω₂ : Ω, P ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (g₂ ⁻¹' B)) = f₂ (g ω₂) := fun ω₂ ↦ by
    have hsi : MeasurableSet {ω₁ : Ω | g ω₁ - g ω₂ ∈ B} := (hmg.sub_const (g ω₂)) hB
    rw [show (fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (g₂ ⁻¹' B) = {ω₁ : Ω | g ω₁ - g ω₂ ∈ B} from rfl,
      ← lintegral_indicator_one hsi]
    refine lintegral_congr_ae (ae_of_all P fun ω₁ ↦ ?_)
    by_cases hmem : g ω₁ - g ω₂ ∈ B <;> simp [hmem]
  have hinter_eq : ∀ ω₂ : Ω,
      P ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (z₂ ⁻¹' A ∩ g₂ ⁻¹' B)) = f₁ (z ω₂) * f₂ (g ω₂) := fun ω₂ ↦ by
    rw [show (fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (z₂ ⁻¹' A ∩ g₂ ⁻¹' B) =
        (z ⁻¹' ((fun y ↦ y - z ω₂) ⁻¹' A)) ∩ (g ⁻¹' ((fun y ↦ y - g ω₂) ⁻¹' B)) from rfl,
      hind_zg.measure_inter_preimage_eq_mul _ _
        ((measurable_sub_const (z ω₂)) hA) ((measurable_sub_const (g ω₂)) hB)]
    rw [← hf₁_eq ω₂, ← hf₂_eq ω₂]
    rfl
  simp_rw [hinter_eq, hf₁_eq, hf₂_eq]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
    (hf₁.comp_aemeasurable hmz.aemeasurable) (hf₂.comp_aemeasurable hmg.aemeasurable)
    (hind_zg.comp₀ hmz.aemeasurable hmg.aemeasurable hf₁ hf₂)

/-- Pairwise-difference symmetrization of a noisy ICA model on `P.prod P`: the pairwise
differences `ω ↦ z ω.1 - z ω.2`, `ω ↦ g ω.1 - g ω.2`, and `ω ↦ x ω.1 - x ω.2` satisfy
`IsNoisyICAModel` with the same mixing matrix `B` and scaled noise covariance `(2 : ℝ) • V`,
establishing non-Gaussianity of each differenced source via Cramér's decomposition theorem
`ProbabilityTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal`. -/
theorem isNoisyICAModel_pairwiseDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsNoisyICAModel P B z g x V) :
    IsNoisyICAModel (P.prod P) B (fun ω ↦ z ω.1 - z ω.2) (fun ω ↦ g ω.1 - g ω.2)
      (fun ω ↦ x ω.1 - x ω.2) ((2 : ℝ) • V) := by
  have hG_dot := h.map_dotProduct_noise
  rcases h with ⟨hP, hB, hmz, hmg, hind_z, hmem_z, hmean_z, hng_z, hV, _, hind_zg, hx⟩
  have hzm : ∀ i, Measurable (fun ω ↦ z ω i) := fun i ↦ (measurable_pi_apply i).comp hmz
  have hgm : ∀ i, Measurable (fun ω ↦ g ω i) := fun i ↦ (measurable_pi_apply i).comp hmg
  have hmz₂ : Measurable (fun ω : Ω × Ω ↦ z ω.1 - z ω.2) :=
    (hmz.comp measurable_fst).sub (hmz.comp measurable_snd)
  have hmg₂ : Measurable (fun ω : Ω × Ω ↦ g ω.1 - g ω.2) :=
    (hmg.comp measurable_fst).sub (hmg.comp measurable_snd)
  have hV₂ : ((2 : ℝ) • V).PosSemidef := hV.smul (by norm_num : (0 : ℝ) ≤ 2)
  refine isNoisyICAModel_iff.mpr
    ⟨inferInstance, hB, hmz₂, hmg₂, iIndepFun_pairwiseDiff P hmz hind_z, ?_, ?_, ?_, hV₂, ?_,
      indepFun_pairwiseDiff P hmz hmg hind_zg,
      fun ω ↦ by rw [hx ω.1, hx ω.2, Matrix.mulVec_sub]; abel⟩
  · intro i
    exact ((hmem_z i).comp_measurePreserving measurePreserving_fst).sub
      ((hmem_z i).comp_measurePreserving measurePreserving_snd)
  · intro i
    have hint1 : ∫ (ω : Ω × Ω), z ω.1 i ∂P.prod P = ∫ ω, z ω i ∂P := by
      have hmap : (P.prod P).map Prod.fst = P := measurePreserving_fst.map_eq
      have hm : AEStronglyMeasurable (fun ω ↦ z ω i) ((P.prod P).map Prod.fst) := by
        rw [hmap]; exact (hzm i).aestronglyMeasurable
      rw [← integral_map measurable_fst.aemeasurable hm, hmap]
    have hint2 : ∫ (ω : Ω × Ω), z ω.2 i ∂P.prod P = ∫ ω, z ω i ∂P := by
      have hmap : (P.prod P).map Prod.snd = P := measurePreserving_snd.map_eq
      have hm : AEStronglyMeasurable (fun ω ↦ z ω i) ((P.prod P).map Prod.snd) := by
        rw [hmap]; exact (hzm i).aestronglyMeasurable
      rw [← integral_map measurable_snd.aemeasurable hm, hmap]
    have hi1 : Integrable (fun ω : Ω × Ω ↦ z ω.1 i) (P.prod P) :=
      ((hmem_z i).comp_measurePreserving measurePreserving_fst).integrable one_le_two
    have hi2 : Integrable (fun ω : Ω × Ω ↦ z ω.2 i) (P.prod P) :=
      ((hmem_z i).comp_measurePreserving measurePreserving_snd).integrable one_le_two
    simp only [Pi.sub_apply]
    rw [integral_sub hi1 hi2, hint1, hint2, hmean_z i, sub_self]
  · intro i μ v heq
    have hconv : (P.map (fun ω ↦ z ω i)) ∗ ((P.map (fun ω ↦ z ω i)).map Neg.neg) =
        gaussianReal μ v := by
      rw [← map_sub_self_eq_conv P (hzm i)]
      exact heq
    have : IsProbabilityMeasure (P.map (fun ω ↦ z ω i)) :=
      isProb_map_of_aem (hzm i).aemeasurable
    have : IsProbabilityMeasure ((P.map (fun ω ↦ z ω i)).map Neg.neg) :=
      isProb_map_of_aem measurable_neg.aemeasurable
    obtain ⟨m₁, _, v₁, _, hμ₁, -, -, -⟩ :=
      PaperLib.ProbabilityTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal hconv
    exact hng_z i m₁ v₁ hμ₁
  · refine ext_multivariateGaussian_of_forall_proj hmg₂ hV₂ fun u ↦ ?_
    have hm_dot : Measurable (fun y : Fin k → ℝ ↦ u ⬝ᵥ y) := by
      simp only [dotProduct]; fun_prop
    have hm_neg_dot : Measurable (fun y : Fin k → ℝ ↦ (-u) ⬝ᵥ y) := by
      simp only [dotProduct]; fun_prop
    have hm1 : Measurable (fun ω ↦ u ⬝ᵥ g ω) := hm_dot.comp hmg
    have hm2 : Measurable (fun ω ↦ (-u) ⬝ᵥ g ω) := hm_neg_dot.comp hmg
    have hG₁_m : Measurable (fun ω : Ω × Ω ↦ u ⬝ᵥ g ω.1) := hm1.comp measurable_fst
    have hG₂_m : Measurable (fun ω : Ω × Ω ↦ (-u) ⬝ᵥ g ω.2) := hm2.comp measurable_snd
    have hind_G : IndepFun (fun ω : Ω × Ω ↦ u ⬝ᵥ g ω.1) (fun ω : Ω × Ω ↦ (-u) ⬝ᵥ g ω.2)
        (P.prod P) := indepFun_prod hm1 hm2
    have hmap_G₁ : (P.prod P).map (fun ω : Ω × Ω ↦ u ⬝ᵥ g ω.1) =
        gaussianReal 0 (u ⬝ᵥ V *ᵥ u).toNNReal := by
      rw [show (fun ω : Ω × Ω ↦ u ⬝ᵥ g ω.1) = (fun ω ↦ u ⬝ᵥ g ω) ∘ Prod.fst from rfl,
        ← Measure.map_map hm1 measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, hG_dot u]
    have hmap_G₂ : (P.prod P).map (fun ω : Ω × Ω ↦ (-u) ⬝ᵥ g ω.2) =
        gaussianReal 0 (u ⬝ᵥ V *ᵥ u).toNNReal := by
      rw [show (fun ω : Ω × Ω ↦ (-u) ⬝ᵥ g ω.2) = (fun ω ↦ (-u) ⬝ᵥ g ω) ∘ Prod.snd from rfl,
        ← Measure.map_map hm2 measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, hG_dot (-u)]
      simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
    rw [show (fun ω : Ω × Ω ↦ u ⬝ᵥ (g ω.1 - g ω.2)) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          (fun ω : Ω × Ω ↦ (u ⬝ᵥ g ω.1, (-u) ⬝ᵥ g ω.2)) from
          funext fun ω ↦ by simp [neg_dotProduct, sub_eq_add_neg],
      ← Measure.map_map (by fun_prop) (hG₁_m.prodMk hG₂_m),
      (indepFun_iff_map_prod_eq_prod_map_map hG₁_m.aemeasurable hG₂_m.aemeasurable).mp hind_G,
      hmap_G₁, hmap_G₂]
    change gaussianReal 0 (u ⬝ᵥ V *ᵥ u).toNNReal ∗ gaussianReal 0 (u ⬝ᵥ V *ᵥ u).toNNReal = _
    rw [gaussianReal_conv_gaussianReal, add_zero]
    congr 1
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← two_mul,
      ← Real.toNNReal_ofNat, ← Real.toNNReal_mul (by norm_num)]

end GaussianInvarianceAndSymmetrization

end Papers.arxiv_2401_08468
