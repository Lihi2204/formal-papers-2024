module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samyajoy Pal, Christian Heumann,
   "Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models",
   arXiv:2403.12158 (v1), https://arxiv.org/abs/2403.12158. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Dirichlet
public import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Definitions for Dirichlet Mixture Model KL Estimation (`arXiv:2403.12158v1`)

Core definitions for the formalization of Samyajoy Pal and Christian Heumann,
*"Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models"*
(`arXiv:2403.12158v1`, 2024).

## Main declarations

* `Papers.arxiv_2403_12158.dirichletMixtureMeasure`,
  `Papers.arxiv_2403_12158.isProbabilityMeasure_dirichletMixtureMeasure`,
  `Papers.arxiv_2403_12158.dirichletMixtureMeasure_eq_bind`:
  Dirichlet mixture model (DMM) as a finite mixture of `TauCeti.Probability.dirichletMeasure`
  components via `TauCeti.Probability.finiteMixtureMeasure`.
* `Papers.arxiv_2403_12158.dmmChartPDFReal`, `Papers.arxiv_2403_12158.dmmChartPDF`,
  `Papers.arxiv_2403_12158.dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF`:
  simplex-chart density of a DMM and its identification with the mixture measure.
* `Papers.arxiv_2403_12158.dmmLogLikelihood`,
  `Papers.arxiv_2403_12158.dmmResponsibility`,
  `Papers.arxiv_2403_12158.hardEMWeightEstimate`,
  `Papers.arxiv_2403_12158.dirichletLogDensity`,
  `Papers.arxiv_2403_12158.dirichletLogDensityGrad`:
  DMM log-likelihood, cluster responsibilities, Hard EM weight estimate, and Dirichlet
  log-density derivative formula (Section 2.1).
* `Papers.arxiv_2403_12158.dmmLogDensityRatio`,
  `Papers.arxiv_2403_12158.monteCarloKL`:
  Monte Carlo KL divergence estimator (Section 2.2).
* `Papers.arxiv_2403_12158.dmmCrossLogLikelihood`,
  `Papers.arxiv_2403_12158.variationalLowerBound`,
  `Papers.arxiv_2403_12158.optimalPhi`,
  `Papers.arxiv_2403_12158.variationalKLDMM`:
  cross-log-likelihood, Jensen variational lower bound, optimal variational parameters, and
  closed-form variational KL divergence approximation (Section 2.3).

## Source correspondence

* `main.tex` (`arXiv:2403.12158v1`), Sections 2.1–2.3:
  - Eq. (2) (`main.tex:81`): `dirichletMixtureMeasure`, `dmmChartPDFReal`.
  - Eq. (3) (`main.tex:87`): `dmmLogLikelihood`.
  - Eq. (4) (`main.tex:92`): `dmmResponsibility`.
  - Hard EM updates (`main.tex:100-102`): `hardEMWeightEstimate`, `dirichletLogDensityGrad`.
  - Monte Carlo KL (`main.tex:117`): `dmmLogDensityRatio`, `monteCarloKL`.
  - Variational KL (`main.tex:176-215`): `dmmCrossLogLikelihood`, `variationalLowerBound`,
    `optimalPhi`, `variationalKLDMM`.
-/

public section

noncomputable section

open Convexity InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_12158

section MixtureMeasure

variable {A ι : Type*} [Fintype A] [Fintype ι]

/-- Probability measure of a Dirichlet Mixture Model (DMM) with mixture weights
`pi : Convexity.StdSimplex ℝ≥0 A` and component concentration vectors `α : A → ι → ℝ`. -/
def dirichletMixtureMeasure (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.finiteMixtureMeasure pi fun a ↦
    TauCeti.Probability.dirichletMeasure (α a)

/-- Definitional unfolding of `dirichletMixtureMeasure`. -/
theorem dirichletMixtureMeasure_def (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) :
    dirichletMixtureMeasure pi α =
      TauCeti.Probability.finiteMixtureMeasure pi fun a ↦
        TauCeti.Probability.dirichletMeasure (α a) := by
  unfold dirichletMixtureMeasure
  rfl

/-- A Dirichlet mixture with nonempty index type and strictly positive component parameters is a
probability measure. -/
theorem isProbabilityMeasure_dirichletMixtureMeasure [Nonempty ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i) :
    IsProbabilityMeasure (dirichletMixtureMeasure pi α) := by
  rw [dirichletMixtureMeasure_def]
  have _ : ∀ a : A, IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (α a)) :=
    fun a ↦ TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (hα a)
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure

/-- Two-stage sampling representation of a DMM: draw a discrete component index from
`categoricalMeasure pi` and then sample from `dirichletMeasure (α a)`. -/
theorem dirichletMixtureMeasure_eq_bind [MeasurableSpace A] [MeasurableSingletonClass A]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) :
    dirichletMixtureMeasure pi α =
      (TauCeti.Probability.categoricalMeasure pi).bind fun a ↦
        TauCeti.Probability.dirichletMeasure (α a) := by
  rw [dirichletMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_eq_bind]

end MixtureMeasure

section ChartDensity

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Real-valued density of a Dirichlet Mixture Model in the simplex chart dropping coordinate `i₀`.
-/
def dmmChartPDFReal (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι)
    (x : {i // i ≠ i₀} → ℝ) : ℝ :=
  ∑ a : A, (pi.weights a : ℝ) * TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x

/-- Definitional unfolding of `dmmChartPDFReal`. -/
theorem dmmChartPDFReal_def (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) :
    dmmChartPDFReal pi α i₀ =
      fun x ↦ ∑ a : A, (pi.weights a : ℝ) * TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x :=
  by unfold dmmChartPDFReal; rfl

/-- Pointwise evaluation of `dmmChartPDFReal`. -/
@[simp]
theorem dmmChartPDFReal_apply (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι)
    (x : {i // i ≠ i₀} → ℝ) :
    dmmChartPDFReal pi α i₀ x =
      ∑ a : A, (pi.weights a : ℝ) * TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x := by
  unfold dmmChartPDFReal
  rfl

/-- Extended-nonnegative density of a Dirichlet Mixture Model in the chart at `i₀`. -/
def dmmChartPDF (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι)
    (x : {i // i ≠ i₀} → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dmmChartPDFReal pi α i₀ x)

/-- Definitional unfolding of `dmmChartPDF`. -/
theorem dmmChartPDF_def (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) :
    dmmChartPDF pi α i₀ = fun x ↦ ENNReal.ofReal (dmmChartPDFReal pi α i₀ x) := by
  unfold dmmChartPDF
  rfl

/-- Pointwise evaluation of `dmmChartPDF`. -/
@[simp]
theorem dmmChartPDF_eq_ofReal (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι)
    (x : {i // i ≠ i₀} → ℝ) :
    dmmChartPDF pi α i₀ x = ENNReal.ofReal (dmmChartPDFReal pi α i₀ x) := by
  unfold dmmChartPDF
  rfl

/-- The DMM chart density is nonnegative for positive component parameters. -/
theorem dmmChartPDFReal_nonneg (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    0 ≤ dmmChartPDFReal pi α i₀ x := by
  rw [dmmChartPDFReal_apply]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (pi.weights a).coe_nonneg ?_
  exact TauCeti.Probability.dirichletChartPDFReal_nonneg (hα a) i₀ x

/-- A DMM chart density with positive component parameters is strictly positive on
`dirichletChartRegion i₀`. -/
theorem dmmChartPDFReal_pos_of_mem (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ}
    (hα : ∀ a i, 0 < α a i) (i₀ : ι) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    0 < dmmChartPDFReal pi α i₀ x := by
  rw [dmmChartPDFReal_apply]
  have ha₀ : ∃ a₀ : A, 0 < (pi.weights a₀ : ℝ) := by
    by_contra hneg
    push Not at hneg
    have hle : ∑ a : A, (pi.weights a : ℝ) ≤ 0 := Finset.sum_nonpos fun a _ ↦ hneg a
    have h1 : ∑ a : A, (pi.weights a : ℝ) = 1 := by exact_mod_cast pi.total_of_fintype
    linarith
  obtain ⟨a₀, ha₀⟩ := ha₀
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (pi.weights a).coe_nonneg
      (TauCeti.Probability.dirichletChartPDFReal_nonneg (hα a) i₀ x))
    ⟨a₀, Finset.mem_univ a₀, ?_⟩
  exact mul_pos ha₀ (dirichletChartPDFReal_pos_of_mem (hα a₀) i₀ hx)

/-- The DMM chart density vanishes outside `dirichletChartRegion i₀`. -/
theorem dmmChartPDFReal_of_notMem (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∉ TauCeti.Probability.dirichletChartRegion i₀) :
    dmmChartPDFReal pi α i₀ x = 0 := by
  rw [dmmChartPDFReal_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  simp [TauCeti.Probability.dirichletChartPDFReal_of_notMem (α a) hx]

/-- Measurability of `dmmChartPDFReal`. -/
@[fun_prop]
theorem measurable_dmmChartPDFReal (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) :
    Measurable (dmmChartPDFReal pi α i₀) := by
  rw [dmmChartPDFReal_def]
  exact Finset.measurable_sum _ fun a _ ↦
    measurable_const.mul (TauCeti.Probability.measurable_dirichletChartPDFReal (α a) i₀)

/-- Measurability of `dmmChartPDF`. -/
@[fun_prop]
theorem measurable_dmmChartPDF (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) :
    Measurable (dmmChartPDF pi α i₀) :=
  (measurable_dmmChartPDFReal pi α i₀).ennreal_ofReal

/-- Sum representation of `dmmChartPDF`. -/
theorem dmmChartPDF_eq_sum (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    dmmChartPDF pi α i₀ x =
      ∑ a : A, (pi.weights a : ℝ≥0∞) * TauCeti.Probability.dirichletChartPDF (α a) i₀ x := by
  rw [dmmChartPDF_eq_ofReal, dmmChartPDFReal_apply,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (pi.weights a).coe_nonneg
      (TauCeti.Probability.dirichletChartPDFReal_nonneg (hα a) i₀ x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_mul (pi.weights a).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    TauCeti.Probability.dirichletChartPDF_eq_ofReal]

private lemma lintegral_sum_fun {κ X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) (f : κ → X → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- The `ℝ≥0∞`-valued DMM chart density integrates to `1` against Lebesgue measure. -/
theorem lintegral_dmmChartPDF_eq_one (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ}
    (hα : ∀ a i, 0 < α a i) (i₀ : ι) :
    ∫⁻ x : {i // i ≠ i₀} → ℝ, dmmChartPDF pi α i₀ x = 1 := by
  simp_rw [dmmChartPDF_eq_sum pi hα i₀]
  rw [lintegral_sum_fun Finset.univ
      (fun a x ↦ (pi.weights a : ℝ≥0∞) * TauCeti.Probability.dirichletChartPDF (α a) i₀ x)
      fun a _ ↦
        measurable_const.mul (TauCeti.Probability.measurable_dirichletChartPDF (α a) i₀)]
  have hterm : ∀ a : A,
      (∫⁻ x : {i // i ≠ i₀} → ℝ,
        (pi.weights a : ℝ≥0∞) * TauCeti.Probability.dirichletChartPDF (α a) i₀ x) =
      (pi.weights a : ℝ≥0∞) := fun a ↦ by
    rw [lintegral_const_mul _ (TauCeti.Probability.measurable_dirichletChartPDF (α a) i₀),
      TauCeti.Probability.lintegral_dirichletChartPDF_eq_one (hα a) i₀, mul_one]
  simp_rw [hterm]
  exact_mod_cast pi.total_of_fintype

/-- The weighted chart Lebesgue measure of a DMM is a probability measure. -/
theorem isProbabilityMeasure_withDensity_dmmChartPDF (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ}
    (hα : ∀ a i, 0 < α a i) (i₀ : ι) :
    IsProbabilityMeasure
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_dmmChartPDF_eq_one pi hα i₀]

/-- The real-valued DMM chart density is Lebesgue-integrable. -/
theorem integrable_dmmChartPDFReal (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ}
    (hα : ∀ a i, 0 < α a i) (i₀ : ι) :
    Integrable (dmmChartPDFReal pi α i₀) := by
  refine ⟨(measurable_dmmChartPDFReal pi α i₀).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dmmChartPDFReal_nonneg pi hα i₀))]
  simpa only [← dmmChartPDF_eq_ofReal, lintegral_dmmChartPDF_eq_one pi hα i₀] using
    (ENNReal.one_lt_top : (1 : ℝ≥0∞) < ∞)

/-- **Chart representation of a Dirichlet Mixture Model**: pushing forward Lebesgue measure weighted
by `dmmChartPDF pi α i₀` along `dirichletChart i₀` equals `dirichletMixtureMeasure pi α`. -/
theorem dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF (pi : StdSimplex ℝ≥0 A)
    {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i) (i₀ : ι) :
    dirichletMixtureMeasure pi α =
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)).map
        (TauCeti.Probability.dirichletChart i₀) := by
  ext s hs
  rw [dirichletMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
    Measure.map_apply TauCeti.Probability.measurable_dirichletChart hs,
    withDensity_apply _ (TauCeti.Probability.measurable_dirichletChart hs)]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hcomp : ∀ a : A,
      TauCeti.Probability.dirichletMeasure (α a) s =
        ∫⁻ x in TauCeti.Probability.dirichletChart i₀ ⁻¹' s,
          TauCeti.Probability.dirichletChartPDF (α a) i₀ x := fun a ↦ by
    rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF (hα a) i₀,
      Measure.map_apply TauCeti.Probability.measurable_dirichletChart hs,
      withDensity_apply _ (TauCeti.Probability.measurable_dirichletChart hs)]
  simp_rw [hcomp, dmmChartPDF_eq_sum pi hα i₀]
  rw [lintegral_sum_fun Finset.univ
      (fun a x ↦ (pi.weights a : ℝ≥0∞) * TauCeti.Probability.dirichletChartPDF (α a) i₀ x)
      fun a _ ↦
        measurable_const.mul (TauCeti.Probability.measurable_dirichletChartPDF (α a) i₀)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_const_mul _ (TauCeti.Probability.measurable_dirichletChartPDF (α a) i₀)]

end ChartDensity

section EstimationDefs

/-- Sample log-likelihood of a Dirichlet Mixture Model in the simplex chart at `i₀`. -/
def dmmLogLikelihood {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) {N : ℕ}
    (x : Fin N → ({i // i ≠ i₀} → ℝ)) : ℝ :=
  ∑ i : Fin N, Real.log (dmmChartPDFReal pi α i₀ (x i))

/-- Definitional unfolding of `dmmLogLikelihood`. -/
theorem dmmLogLikelihood_def {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) {N : ℕ}
    (x : Fin N → ({i // i ≠ i₀} → ℝ)) :
    dmmLogLikelihood pi α i₀ x = ∑ i : Fin N, Real.log (dmmChartPDFReal pi α i₀ (x i)) := by
  unfold dmmLogLikelihood
  rfl

/-- Posterior responsibility `γ_j(x)` of component `j` for observation `x` in the simplex chart. -/
def dmmResponsibility {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) (j : A) : ℝ :=
  ((pi.weights j : ℝ) * TauCeti.Probability.dirichletChartPDFReal (α j) i₀ x) /
    dmmChartPDFReal pi α i₀ x

/-- Definitional unfolding of `dmmResponsibility`. -/
theorem dmmResponsibility_def {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) (j : A) :
    dmmResponsibility pi α i₀ x j =
      ((pi.weights j : ℝ) * TauCeti.Probability.dirichletChartPDFReal (α j) i₀ x) /
        dmmChartPDFReal pi α i₀ x := by
  unfold dmmResponsibility
  rfl

/-- Hard EM mixture-weight estimate `N_j / N` from cluster sample counts `counts : A → ℕ`. -/
def hardEMWeightEstimate {A : Type*} [Fintype A] (counts : A → ℕ) (j : A) : ℝ :=
  (counts j : ℝ) / ∑ l : A, (counts l : ℝ)

/-- Definitional unfolding of `hardEMWeightEstimate`. -/
theorem hardEMWeightEstimate_def {A : Type*} [Fintype A] (counts : A → ℕ) (j : A) :
    hardEMWeightEstimate counts j = (counts j : ℝ) / ∑ l : A, (counts l : ℝ) := by
  unfold hardEMWeightEstimate
  rfl

/-- Log-density of the Dirichlet distribution at a simplex point `p : EuclideanSpace ℝ ι`. -/
def dirichletLogDensity {ι : Type*} [Fintype ι] (α : ι → ℝ) (p : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (Real.Gamma (∑ l, α l)) - (∑ l, Real.log (Real.Gamma (α l))) +
    ∑ l, (α l - 1) * Real.log (p l)

/-- Definitional unfolding of `dirichletLogDensity`. -/
theorem dirichletLogDensity_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    dirichletLogDensity α p =
      Real.log (Real.Gamma (∑ l, α l)) - (∑ l, Real.log (Real.Gamma (α l))) +
        ∑ l, (α l - 1) * Real.log (p l) := by
  unfold dirichletLogDensity
  rfl

/-- Derivative of `dirichletLogDensity` with respect to concentration coordinate `α m`:
`digamma (∑ l, α l) - digamma (α m) + log (p m)`. -/
def dirichletLogDensityGrad {ι : Type*} [Fintype ι] (α : ι → ℝ) (p : EuclideanSpace ℝ ι)
    (m : ι) : ℝ :=
  Real.digamma (∑ l, α l) - Real.digamma (α m) + Real.log (p m)

/-- Definitional unfolding of `dirichletLogDensityGrad`. -/
theorem dirichletLogDensityGrad_def {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (p : EuclideanSpace ℝ ι) (m : ι) :
    dirichletLogDensityGrad α p m =
      Real.digamma (∑ l, α l) - Real.digamma (α m) + Real.log (p m) := by
  unfold dirichletLogDensityGrad
  rfl

end EstimationDefs

section MonteCarloAndVariationalDefs

/-- Pointwise log-density ratio `log (f(x) / g(x))` of two DMMs in the simplex chart at `i₀`. -/
def dmmLogDensityRatio {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ)
    (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) : ℝ :=
  Real.log (dmmChartPDFReal pi α i₀ x / dmmChartPDFReal ω β i₀ x)

/-- Definitional unfolding of `dmmLogDensityRatio`. -/
theorem dmmLogDensityRatio_def {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B)
    (β : B → ι → ℝ) (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    dmmLogDensityRatio pi α ω β i₀ x =
      Real.log (dmmChartPDFReal pi α i₀ x / dmmChartPDFReal ω β i₀ x) := by
  unfold dmmLogDensityRatio
  rfl

/-- Monte Carlo KL divergence estimator `D_MC(f ‖ g) = N⁻¹ * ∑_{n < N} log (f(X_n) / g(X_n))`. -/
def monteCarloKL {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ)
    (i₀ : ι) (N : ℕ) (X : ℕ → {i // i ≠ i₀} → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, dmmLogDensityRatio pi α ω β i₀ (X n)

/-- Definitional unfolding of `monteCarloKL`. -/
theorem monteCarloKL_def {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ)
    (i₀ : ι) (N : ℕ) (X : ℕ → {i // i ≠ i₀} → ℝ) :
    monteCarloKL pi α ω β i₀ N X =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, dmmLogDensityRatio pi α ω β i₀ (X n) := by
  unfold monteCarloKL
  rfl

/-- Cross-log-likelihood `L_f(g) = ∫ f(x) log g(x) dx` between two DMMs in the chart at `i₀`. -/
def dmmCrossLogLikelihood {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ)
    (i₀ : ι) : ℝ :=
  ∫ x : {i // i ≠ i₀} → ℝ,
    dmmChartPDFReal pi α i₀ x * Real.log (dmmChartPDFReal ω β i₀ x)

/-- Definitional unfolding of `dmmCrossLogLikelihood`. -/
theorem dmmCrossLogLikelihood_def {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B)
    (β : B → ι → ℝ) (i₀ : ι) :
    dmmCrossLogLikelihood pi α ω β i₀ =
      ∫ x : {i // i ≠ i₀} → ℝ,
        dmmChartPDFReal pi α i₀ x * Real.log (dmmChartPDFReal ω β i₀ x) := by
  unfold dmmCrossLogLikelihood
  rfl

/-- Variational lower bound `𝓛_f(g, φ)` on `L_f(g)` with simplex variational parameters
`φ : A → StdSimplex ℝ≥0 B`. -/
def variationalLowerBound {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ)
    (φ : A → StdSimplex ℝ≥0 B) (i₀ : ι) : ℝ :=
  ∑ a : A, (pi.weights a : ℝ) *
    ∑ b : B, ((φ a).weights b : ℝ) *
      ∫ x : {i // i ≠ i₀} → ℝ,
        TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
          Real.log ((ω.weights b : ℝ) *
            TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x / ((φ a).weights b : ℝ))

/-- Definitional unfolding of `variationalLowerBound`. -/
theorem variationalLowerBound_def {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B)
    (β : B → ι → ℝ) (φ : A → StdSimplex ℝ≥0 B) (i₀ : ι) :
    variationalLowerBound pi α ω β φ i₀ =
      ∑ a : A, (pi.weights a : ℝ) *
        ∑ b : B, ((φ a).weights b : ℝ) *
          ∫ x : {i // i ≠ i₀} → ℝ,
            TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
              Real.log ((ω.weights b : ℝ) *
                TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x /
                ((φ a).weights b : ℝ)) := by
  unfold variationalLowerBound
  rfl

private lemma sum_nnreal_weights_mul_exp_ne_zero {B ι : Type*} [Fintype B] [Fintype ι]
    (aVec : ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) :
    (∑ b' : B, ω.weights b' * Real.toNNReal (Real.exp (-dirichletKL aVec (β b')))) ≠ 0 := by
  intro hzero
  have h1 : (∑ b' : B, (ω.weights b' : ℝ) * Real.exp (-dirichletKL aVec (β b'))) = 0 := by
    have hcoe := congrArg ((↑) : ℝ≥0 → ℝ) hzero
    simpa [Real.coe_toNNReal _ (Real.exp_pos _).le] using hcoe
  have hb₀ : ∃ b₀ : B, 0 < (ω.weights b₀ : ℝ) := by
    by_contra hneg
    push Not at hneg
    have hle : ∑ b' : B, (ω.weights b' : ℝ) ≤ 0 := Finset.sum_nonpos fun b' _ ↦ hneg b'
    have hw1 : ∑ b' : B, (ω.weights b' : ℝ) = 1 := by exact_mod_cast ω.total_of_fintype
    linarith
  obtain ⟨b₀, hb₀⟩ := hb₀
  have hpos : 0 < ∑ b' : B, (ω.weights b' : ℝ) * Real.exp (-dirichletKL aVec (β b')) :=
    Finset.sum_pos' (fun b _ ↦ mul_nonneg (ω.weights b).coe_nonneg (Real.exp_pos _).le)
      ⟨b₀, Finset.mem_univ b₀, mul_pos hb₀ (Real.exp_pos _)⟩
  exact hpos.ne' h1

/-- Optimal variational probability weights `φ̂_{b|a} = ω_b exp(-D(f_a ‖ g_b)) / Z_a`. -/
def optimalPhi {A B ι : Type*} [Fintype B] [Fintype ι]
    (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) (a : A) :
    StdSimplex ℝ≥0 B where
  weights := Finsupp.onFinset Finset.univ (fun b ↦
    (ω.weights b * Real.toNNReal (Real.exp (-dirichletKL (α a) (β b)))) /
      ∑ b' : B, ω.weights b' * Real.toNNReal (Real.exp (-dirichletKL (α a) (β b'))))
    fun b _ ↦ Finset.mem_univ b
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp_rw [Finsupp.onFinset_apply]
    rw [← Finset.sum_div, div_self (sum_nnreal_weights_mul_exp_ne_zero (α a) ω β)]

/-- Coordinate evaluation of `optimalPhi`. -/
@[simp]
theorem optimalPhi_weights_apply {A B ι : Type*} [Fintype B] [Fintype ι]
    (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) (a : A) (b : B) :
    ((optimalPhi α ω β a).weights b : ℝ) =
      (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b)) /
        ∑ b' : B, (ω.weights b' : ℝ) * Real.exp (-dirichletKL (α a) (β b')) := by
  have hcoe : (optimalPhi α ω β a).weights b =
      (ω.weights b * Real.toNNReal (Real.exp (-dirichletKL (α a) (β b)))) /
        ∑ b' : B, ω.weights b' * Real.toNNReal (Real.exp (-dirichletKL (α a) (β b'))) := by
    unfold optimalPhi
    exact Finsupp.onFinset_apply (hf := fun _ _ ↦ Finset.mem_univ _)
  rw [hcoe, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sum,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  congr 1
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Positivity of `optimalPhi` weights whenever the target mixture weight `ω.weights b` is
positive. -/
theorem optimalPhi_pos {A B ι : Type*} [Fintype B] [Fintype ι]
    (α : A → ι → ℝ) (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ)
    {a : A} {b : B} (hb : 0 < ω.weights b) :
    0 < ((optimalPhi α ω β a).weights b : ℝ) := by
  rw [optimalPhi_weights_apply]
  have hden : (0 : ℝ) < ∑ b' : B, (ω.weights b' : ℝ) * Real.exp (-dirichletKL (α a) (β b')) := by
    have hnz := sum_nnreal_weights_mul_exp_ne_zero (α a) ω β
    have hnn :
        (0 : ℝ) ≤ ∑ b' : B, (ω.weights b' : ℝ) * Real.exp (-dirichletKL (α a) (β b')) :=
      Finset.sum_nonneg fun b' _ ↦ mul_nonneg (ω.weights b').coe_nonneg (Real.exp_pos _).le
    refine lt_of_le_of_ne hnn fun heq ↦ hnz ?_
    rw [← NNReal.coe_inj]
    push_cast
    simpa [Real.coe_toNNReal _ (Real.exp_pos _).le] using heq.symm
  exact div_pos (mul_pos (by exact_mod_cast hb) (Real.exp_pos _)) hden

/-- Variational KL divergence approximation between two Dirichlet Mixture Models:
`D_variational(f ‖ g) =`
`∑_a π_a log ((∑_{a'} π_{a'} exp(-D(f_a ‖ f_{a'}))) / (∑_b ω_b exp(-D(f_a ‖ g_b))))`. -/
def variationalKLDMM {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ)
    (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) : ℝ :=
  ∑ a : A, (pi.weights a : ℝ) * Real.log
    ((∑ a' : A, (pi.weights a' : ℝ) * Real.exp (-dirichletKL (α a) (α a'))) /
      (∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b))))

/-- Definitional unfolding of `variationalKLDMM`. -/
theorem variationalKLDMM_def {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ)
    (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) :
    variationalKLDMM pi α ω β =
      ∑ a : A, (pi.weights a : ℝ) * Real.log
        ((∑ a' : A, (pi.weights a' : ℝ) * Real.exp (-dirichletKL (α a) (α a'))) /
          (∑ b : B, (ω.weights b : ℝ) * Real.exp (-dirichletKL (α a) (β b)))) := by
  unfold variationalKLDMM
  rfl

end MonteCarloAndVariationalDefs

end Papers.arxiv_2403_12158
