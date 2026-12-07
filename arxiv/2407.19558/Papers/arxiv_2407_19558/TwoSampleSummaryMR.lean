module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunseung Kang, Zijian Guo, Zhonghua Liu,
   Dylan Small, "Identification and Inference with Invalid Instruments", arXiv:2407.19558 (v1),
   https://arxiv.org/abs/2407.19558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19558.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2407_19558.LinearIdentification

/-!
# Two-Sample Summary Data Mendelian Randomization

Formalization of Section 2.4 of Kang, Guo, Liu, and Small (`arXiv:2407.19558v1`): the two-sample
summary data Mendelian randomization model (Equation (15)), the Zero Modal
Pleiotropy Assumption (ZEMPA), balanced horizontal pleiotropy, unbiasedness and ZEMPA
identification, and a concrete Gaussian product-space witness.

## Source correspondence

Compiled source: `Revision_vFinal.tex` (`arXiv:2407.19558v1`).

- Sec. 2.4, Eq. (15) (ll. 401–411): `TwoSampleSummaryMRModel`, `SatisfiesZempa`,
  `IsBalancedPleiotropy`, `twoSampleSummaryMRWitness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19558

open MeasureTheory ProbabilityTheory
open scoped NNReal

section TwoSampleSummaryMR

/-- Two-sample summary data Mendelian randomization model: `Γ = β γ + π` with independent normal
summary estimates `Γ̂_j ~ N(Γ_j, σ_j²)`, `γ̂_j ~ N(γ_j, ω_j²)`, and sample independence
`Γ̂ ⟂ᵢ γ̂`. -/
structure TwoSampleSummaryMRModel (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Outcome summary-statistic vector `Γ̂`. -/
  ΓHat : Ω → ι → ℝ
  /-- Exposure summary-statistic vector `γ̂`. -/
  γHat : Ω → ι → ℝ
  /-- True reduced-form outcome association vector `Γ`. -/
  Γ : ι → ℝ
  /-- True first-stage instrument-exposure association vector `γ`. -/
  γ : ι → ℝ
  /-- Structural causal effect `β`. -/
  β : ℝ
  /-- Horizontal pleiotropy / invalidity vector `π`. -/
  π : ι → ℝ
  /-- Variance vector `(σ_j²)` of `Γ̂`. -/
  σSq : ι → ℝ≥0
  /-- Variance vector `(ω_j²)` of `γ̂`. -/
  ωSq : ι → ℝ≥0
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Reduced-form relation `Γ = β • γ + π`. -/
  reducedForm_eq : IsReducedFormDecomposition γ Γ β π
  /-- Marginal Gaussian laws `Γ̂_j ~ N(Γ_j, σ_j²)`. -/
  hasLaw_ΓHat : ∀ j : ι, HasLaw (fun ω ↦ ΓHat ω j) (gaussianReal (Γ j) (σSq j)) μ
  /-- Marginal Gaussian laws `γ̂_j ~ N(γ_j, ω_j²)`. -/
  hasLaw_γHat : ∀ j : ι, HasLaw (fun ω ↦ γHat ω j) (gaussianReal (γ j) (ωSq j)) μ
  /-- Mutual independence across instruments of `Γ̂_j`. -/
  iIndepFun_ΓHat : iIndepFun (fun j ω ↦ ΓHat ω j) μ
  /-- Mutual independence across instruments of `γ̂_j`. -/
  iIndepFun_γHat : iIndepFun (fun j ω ↦ γHat ω j) μ
  /-- Independence between the two samples' summary vectors `Γ̂` and `γ̂`. -/
  indepFun_ΓHat_γHat : IndepFun ΓHat γHat μ

attribute [instance] TwoSampleSummaryMRModel.isProbabilityMeasure

/-- Zero Modal Pleiotropy Assumption (ZEMPA), identical to the plurality rule. -/
def SatisfiesZempa {ι : Type*} [Fintype ι] (π γ : ι → ℝ) : Prop :=
  SatisfiesPluralityRule π γ

/-- Definition lemma for `SatisfiesZempa`. -/
theorem satisfiesZempa_def {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesZempa π γ = SatisfiesPluralityRule π γ := by rfl

/-- Characterization of `SatisfiesZempa`. -/
@[simp]
theorem satisfiesZempa_iff {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesZempa π γ ↔ SatisfiesPluralityRule π γ := by rfl

/-- Balanced horizontal pleiotropy: random pleiotropy terms `π_j ~ N(0, τ²)` are mutually
independent across `j` and jointly independent of `(Γ̂, γ̂)`. -/
def IsBalancedPleiotropy {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (πRV ΓHat γHat : Ω → ι → ℝ) (τSq : ℝ≥0) : Prop :=
  (∀ j : ι, HasLaw (fun ω ↦ πRV ω j) (gaussianReal 0 τSq) μ) ∧
    iIndepFun (fun j ω ↦ πRV ω j) μ ∧
    IndepFun πRV (fun ω ↦ (ΓHat ω, γHat ω)) μ

/-- Characterization of `IsBalancedPleiotropy`. -/
theorem isBalancedPleiotropy_iff {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (πRV ΓHat γHat : Ω → ι → ℝ) (τSq : ℝ≥0) :
    IsBalancedPleiotropy μ πRV ΓHat γHat τSq ↔
      (∀ j : ι, HasLaw (fun ω ↦ πRV ω j) (gaussianReal 0 τSq) μ) ∧
        iIndepFun (fun j ω ↦ πRV ω j) μ ∧
        IndepFun πRV (fun ω ↦ (ΓHat ω, γHat ω)) μ := by rfl

/-- Unbiasedness of `Γ̂_j` for `Γ_j` in the two-sample summary MR model. -/
theorem TwoSampleSummaryMRModel.integral_ΓHat_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : TwoSampleSummaryMRModel Ω ι) (j : ι) :
    ∫ ω, M.ΓHat ω j ∂M.μ = M.Γ j :=
  (M.hasLaw_ΓHat j).integral_eq.trans integral_id_gaussianReal

/-- Unbiasedness of `γ̂_j` for `γ_j` in the two-sample summary MR model. -/
theorem TwoSampleSummaryMRModel.integral_γHat_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : TwoSampleSummaryMRModel Ω ι) (j : ι) :
    ∫ ω, M.γHat ω j ∂M.μ = M.γ j :=
  (M.hasLaw_γHat j).integral_eq.trans integral_id_gaussianReal

/-- Identification compatibility: for any relevant valid instrument `j`, `β` equals the ratio of
expected summary statistics `𝔼[Γ̂_j] / 𝔼[γ̂_j]`. -/
theorem TwoSampleSummaryMRModel.causalEffect_eq_div_integral {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : TwoSampleSummaryMRModel Ω ι) {j : ι} (hγ : M.γ j ≠ 0)
    (hval : IsValidInstrument M.π j) :
    M.β = (∫ ω, M.ΓHat ω j ∂M.μ) / (∫ ω, M.γHat ω j ∂M.μ) := by
  rw [M.integral_ΓHat_eq, M.integral_γHat_eq]
  exact causalEffect_eq_of_isValidInstrument M.reducedForm_eq hγ hval

/-- ZEMPA identification: under relevant instruments, any alternative decomposition `(β', π')`
with the same `(γ, Γ)` satisfying ZEMPA agrees with `(M.β, M.π)`. -/
theorem TwoSampleSummaryMRModel.unique_of_satisfiesZempa {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : TwoSampleSummaryMRModel Ω ι) (hγ : ∀ j : ι, M.γ j ≠ 0)
    (hzempa : SatisfiesZempa M.π M.γ) {β' : ℝ} {π' : ι → ℝ}
    (hdec' : IsReducedFormDecomposition M.γ M.Γ β' π') (hzempa' : SatisfiesZempa π' M.γ) :
    M.β = β' ∧ M.π = π' :=
  unique_of_satisfiesPluralityRule hγ M.reducedForm_eq hdec' hzempa hzempa'

section SummaryMRWitness

private def witnessMRGamma : Fin 3 → ℝ := ![1, 2, 3]
private def witnessMRPi : Fin 3 → ℝ := ![0, 0, 5]
private def witnessMRGammaOut : Fin 3 → ℝ := ![2, 4, 11]

private noncomputable def witnessMRMeasure1 : Measure (Fin 3 → ℝ) :=
  Measure.pi fun j : Fin 3 ↦ gaussianReal (witnessMRGammaOut j) 1

private noncomputable def witnessMRMeasure2 : Measure (Fin 3 → ℝ) :=
  Measure.pi fun j : Fin 3 ↦ gaussianReal (witnessMRGamma j) 1

private lemma witnessMRMeasure1_isProb : IsProbabilityMeasure witnessMRMeasure1 := by
  dsimp [witnessMRMeasure1]
  infer_instance

private lemma witnessMRMeasure2_isProb : IsProbabilityMeasure witnessMRMeasure2 := by
  dsimp [witnessMRMeasure2]
  infer_instance

/-- Non-degenerate three-instrument Gaussian product-space witness for `TwoSampleSummaryMRModel`,
with unit variances `σ_j² = ω_j² = 1`, two valid instruments (`0, 1`), and one invalid instrument
(`2`). -/
noncomputable def twoSampleSummaryMRWitness :
    TwoSampleSummaryMRModel ((Fin 3 → ℝ) × (Fin 3 → ℝ)) (Fin 3) :=
  have : IsProbabilityMeasure witnessMRMeasure1 := witnessMRMeasure1_isProb
  have : IsProbabilityMeasure witnessMRMeasure2 := witnessMRMeasure2_isProb
  { μ := witnessMRMeasure1.prod witnessMRMeasure2
    ΓHat := Prod.fst
    γHat := Prod.snd
    Γ := witnessMRGammaOut
    γ := witnessMRGamma
    β := 2
    π := witnessMRPi
    σSq := fun _ ↦ 1
    ωSq := fun _ ↦ 1
    isProbabilityMeasure := inferInstance
    reducedForm_eq := by
      rw [isReducedFormDecomposition_iff]
      ext j
      fin_cases j <;> simp [witnessMRGammaOut, witnessMRGamma, witnessMRPi] <;> norm_num
    hasLaw_ΓHat := fun j ↦
      (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGammaOut k) 1) j).hasLaw.comp
        measurePreserving_fst.hasLaw
    hasLaw_γHat := fun j ↦
      (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGamma k) 1) j).hasLaw.comp
        measurePreserving_snd.hasLaw
    iIndepFun_ΓHat := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).aemeasurable).mpr ?_
      have hfst : (witnessMRMeasure1.prod witnessMRMeasure2).map Prod.fst = witnessMRMeasure1 :=
        measurePreserving_fst.map_eq
      have hfun : (fun (ω : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) ↦
          ((fun f : Fin 3 → ℝ ↦ f i) ∘ Prod.fst) ω) = Prod.fst := rfl
      rw [hfun, hfst]
      dsimp only [witnessMRMeasure1]
      congr 1
      ext j : 1
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, measurePreserving_fst.map_eq,
        (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGammaOut k) 1) j).map_eq]
    iIndepFun_γHat := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mpr ?_
      have hsnd : (witnessMRMeasure1.prod witnessMRMeasure2).map Prod.snd = witnessMRMeasure2 :=
        measurePreserving_snd.map_eq
      have hfun : (fun (ω : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) ↦
          ((fun f : Fin 3 → ℝ ↦ f i) ∘ Prod.snd) ω) = Prod.snd := rfl
      rw [hfun, hsnd]
      dsimp only [witnessMRMeasure2]
      congr 1
      ext j : 1
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGamma k) 1) j).map_eq]
    indepFun_ΓHat_γHat := indepFun_prod measurable_id measurable_id }

/-- The concrete two-sample summary MR witness satisfies ZEMPA (`SatisfiesPluralityRule`). -/
theorem twoSampleSummaryMRWitness_satisfiesZempa :
    SatisfiesZempa twoSampleSummaryMRWitness.π twoSampleSummaryMRWitness.γ := by
  classical
  have hval : validInstruments twoSampleSummaryMRWitness.π = ({0, 1} : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> simp [twoSampleSummaryMRWitness, witnessMRPi]
  have hmaj : SatisfiesMajorityRule twoSampleSummaryMRWitness.π := by
    rw [satisfiesMajorityRule_iff, hval]
    decide
  have hγ : ∀ j : Fin 3, twoSampleSummaryMRWitness.γ j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [twoSampleSummaryMRWitness, witnessMRGamma]
  exact (satisfiesZempa_iff _ _).mpr (satisfiesPluralityRule_of_satisfiesMajorityRule hγ hmaj)

end SummaryMRWitness

end TwoSampleSummaryMR

end Papers.arxiv_2407_19558

end
