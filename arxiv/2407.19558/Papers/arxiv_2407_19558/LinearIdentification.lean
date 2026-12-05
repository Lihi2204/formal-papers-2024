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
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.ConditionalExpectation

/-!
# Linear IV and ALICE Potential-Outcomes Identification Theorems

This module proves the ALICE potential-outcomes reduction and the linear instrumental-variable
identification theorems from Sections 2.1 and 2.2 of Kang, Guo, Liu, and Small
(`arXiv:2407.19558v1`):

1. **ALICE Potential Outcomes Reduction**: decomposition of `Y(d, z)` relative to baseline
   `Y(0, 0)`, equivalence of the exclusion restriction (`A2`) with `ψ̃ = 0`, vanishing of the
   confounding linear term `Zᵀ φ̃` under independence (`A3`), and reduction under SUTVA to the
   linear structural outcome equation with conditional mean-zero error.
2. **Reduced-Form Decomposition & Population OLS Identification**: derivation of the reduced-form
   slope `Γ = β • γ + π` and reduced-form error `e = β * δ + ε` from `LinearIVModel`,
   conditional mean-zero property `𝔼[e | Z] = 0`, population second-moment equations
   `𝔼[ZZᵀ] γ = 𝔼[ZD]` and `𝔼[ZZᵀ] Γ = 𝔼[ZY]`, and nonsingular matrix-inverse identification.
3. **Invalid-Instrument Identification Theorems**: identification from a single known valid
   instrument, unrestricted underidentification (`p` equations, `p + 1` unknowns), Majority Rule
   unique identification, explicit 2-instrument sharpness witness at `2 * |𝒱| = p`, Majority
   implies Plurality, Plurality Rule unique identification, equivalence between Andrews's (1999)
   condition and the Plurality Rule, and Majority implies Andrews's condition.

## Main declarations

- `Papers.arxiv_2407_19558.AlicePotentialOutcomeModel.ypot_eq_add`,
  `Papers.arxiv_2407_19558.AlicePotentialOutcomeModel.exclusion_iff_psiTilde_eq_zero`,
  `Papers.arxiv_2407_19558.AlicePotentialOutcomeModel.sum_Z_mul_phiTilde_ae_eq_zero_of_indep`,
  `Papers.arxiv_2407_19558.AlicePotentialOutcomeModel.outcome_eq_structural`,
  `Papers.arxiv_2407_19558.AlicePotentialOutcomeModel.condExp_structuralError_ae_zero`:
  ALICE potential outcomes reduction and structural error orthogonality.
- `Papers.arxiv_2407_19558.LinearIVModel.reducedFormSlope`,
  `Papers.arxiv_2407_19558.LinearIVModel.reducedFormError`,
  `Papers.arxiv_2407_19558.LinearIVModel.toReducedFormModel`,
  `Papers.arxiv_2407_19558.instrumentCovMatrix`,
  `Papers.arxiv_2407_19558.instrumentCrossMoment`,
  `Papers.arxiv_2407_19558.LinearIVModel.firstStage_normal_eq`,
  `Papers.arxiv_2407_19558.LinearIVModel.reducedForm_normal_eq`,
  `Papers.arxiv_2407_19558.LinearIVModel.firstStage_ols_eq`,
  `Papers.arxiv_2407_19558.LinearIVModel.reducedForm_ols_eq`:
  reduced-form equations and population OLS normal equations and identification.
- `Papers.arxiv_2407_19558.causalEffect_eq_of_isValidInstrument`,
  `Papers.arxiv_2407_19558.unique_of_isValidInstrument`,
  `Papers.arxiv_2407_19558.exists_isReducedFormDecomposition`,
  `Papers.arxiv_2407_19558.unique_of_satisfiesMajorityRule`,
  `Papers.arxiv_2407_19558.majorityThreshold_sharpness_finTwo`,
  `Papers.arxiv_2407_19558.satisfiesPluralityRule_of_satisfiesMajorityRule`,
  `Papers.arxiv_2407_19558.unique_of_satisfiesPluralityRule`,
  `Papers.arxiv_2407_19558.satisfiesAndrewsCondition_iff_satisfiesPluralityRule`,
  `Papers.arxiv_2407_19558.satisfiesAndrewsCondition_of_satisfiesMajorityRule`:
  identification criteria and relationships under invalid instruments.

## Source correspondence

Compiled source: `Revision_vFinal.tex` (`arXiv:2407.19558v1`).

- Section 2.1, Equation `\ref{eq:ALICE}` (lines 145–150): `AlicePotentialOutcomeModel`
  decomposition, `(A2)`/`(A3)` equivalences, and SUTVA reduction to `\ref{eq:YLinModel}`.
- Section 2.2, Equation `\ref{eq:Yreduced}` and display equations (lines 165–175):
  `LinearIVModel.reducedFormSlope`, `LinearIVModel.reducedFormError`, `instrumentCovMatrix`,
  `instrumentCrossMoment`, population OLS identification, single known valid instrument, and
  unrestricted underidentification (`p` equations in `p + 1` unknowns).
- Section 2.2, Equation `\ref{eq: majority}` (lines 178–186):
  `unique_of_satisfiesMajorityRule` and `majorityThreshold_sharpness_finTwo`.
- Section 2.2, Equation `\ref{eq: plurality}` (lines 190–196):
  `satisfiesPluralityRule_of_satisfiesMajorityRule` and `unique_of_satisfiesPluralityRule`.
- Section 2.2, Andrews's condition (lines 198–205):
  `satisfiesAndrewsCondition_iff_satisfiesPluralityRule` and
  `satisfiesAndrewsCondition_of_satisfiesMajorityRule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19558

open MeasureTheory ProbabilityTheory

section AliceReduction

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Baseline decomposition of potential outcomes in the ALICE model:
`Y(d, z) = Y(0, 0) + d * β̃ + ∑ j, z_j * ψ̃_j`. -/
theorem AlicePotentialOutcomeModel.ypot_eq_add (A : AlicePotentialOutcomeModel Ω ι)
    (d : ℝ) (z : ι → ℝ) (ω : Ω) :
    A.Ypot d z ω = A.Ypot 0 0 ω + d * A.βTilde + ∑ j : ι, z j * A.ψTilde j := by
  have h := A.additive_linear 0 d 0 z ω
  simp only [sub_zero, Pi.zero_apply] at h
  linarith

/-- Under the ALICE model, the exclusion restriction (`Y(d, z) = Y(d, z')` for all
`d, z, z'`) holds if and only if the direct instrument effect vector `ψ̃` vanishes (`ψ̃ = 0`). -/
theorem AlicePotentialOutcomeModel.exclusion_iff_psiTilde_eq_zero
    (A : AlicePotentialOutcomeModel Ω ι) [Nonempty Ω] :
    (∀ (d : ℝ) (z z' : ι → ℝ) (ω : Ω), A.Ypot d z ω = A.Ypot d z' ω) ↔ A.ψTilde = 0 := by
  classical
  constructor
  · intro hA2
    ext k
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    have h0 := hA2 0 (Pi.single k 1) 0 ω₀
    have hlin := A.additive_linear 0 0 0 (Pi.single k 1) ω₀
    rw [h0] at hlin
    simp only [sub_self, zero_mul, zero_add, sub_zero, Pi.zero_apply] at hlin
    have hsum : (∑ j : ι, (Pi.single k (1 : ℝ) : ι → ℝ) j * A.ψTilde j) = A.ψTilde k := by
      simp [Pi.single_apply]
    have hzero : A.ψTilde k = 0 := by linarith
    exact hzero
  · intro hψ d z z' ω
    have hlin := A.additive_linear d d z z' ω
    rw [hψ] at hlin
    simp only [sub_self, zero_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      at hlin
    linarith

/-- Under the ALICE model and the no-instrument-confounding independence condition
`Z ⟂ᵢ Y(0, 0)`, the confounding projection `∑ j, Z_j * φ̃_j` vanishes almost surely. -/
theorem AlicePotentialOutcomeModel.sum_Z_mul_phiTilde_ae_eq_zero_of_indep
    (A : AlicePotentialOutcomeModel Ω ι) (hY00 : Measurable (A.Ypot 0 0))
    (hindep : IndepFun A.Z (A.Ypot 0 0) A.μ) :
    (fun ω ↦ ∑ j : ι, A.Z ω j * A.φTilde j) =ᵐ[A.μ] 0 := by
  have : IsProbabilityMeasure A.μ := A.isProbabilityMeasure
  have hle₁ : MeasurableSpace.comap (A.Ypot 0 0) inferInstance ≤ ‹MeasurableSpace Ω› :=
    hY00.comap_le
  have hle₂ : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)).comap A.Z ≤ ‹MeasurableSpace Ω› :=
    A.measurable_Z.comap_le
  have hInd : Indep (MeasurableSpace.comap (A.Ypot 0 0) inferInstance)
      ((MeasurableSpace.pi : MeasurableSpace (ι → ℝ)).comap A.Z) A.μ :=
    (IndepFun_iff_Indep A.Z (A.Ypot 0 0) A.μ).mp hindep |>.symm
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap (A.Ypot 0 0) inferInstance]
      (A.Ypot 0 0) :=
    (comap_measurable (A.Ypot 0 0)).stronglyMeasurable
  have hce : A.μ[A.Ypot 0 0 | (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)).comap A.Z] =ᵐ[A.μ]
      fun _ ↦ ∫ ω, A.Ypot 0 0 ω ∂A.μ :=
    condExp_indep_eq hle₁ hle₂ hf_sm hInd
  rw [A.centered_Y00] at hce
  have hce' : condExpGiven A.Z (A.Ypot 0 0) A.μ =ᵐ[A.μ] 0 := by
    rw [condExpGiven_def]
    exact hce
  exact A.condExp_Y00_ae.symm.trans hce'

/-- Under SUTVA (`Y = Y(D, Z)`), the ALICE potential outcomes model reduces pointwise to the linear
structural equation `Y = D * β̃ + ∑ j, Z_j * (ψ̃_j + φ̃_j) + (Y(0, 0) - ∑ j, Z_j * φ̃_j)`. -/
theorem AlicePotentialOutcomeModel.outcome_eq_structural (A : AlicePotentialOutcomeModel Ω ι)
    (ω : Ω) :
    A.Y ω = A.D ω * A.βTilde + (∑ j : ι, A.Z ω j * (A.ψTilde j + A.φTilde j)) +
      (A.Ypot 0 0 ω - ∑ j : ι, A.Z ω j * A.φTilde j) := by
  rw [A.sutva ω, A.ypot_eq_add (A.D ω) (A.Z ω) ω]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- In the ALICE reduction, the structural error `ε = Y(0, 0) - Zᵀ φ̃` has conditional mean zero
given `Z` almost surely whenever each instrument component is integrable. -/
theorem AlicePotentialOutcomeModel.condExp_structuralError_ae_zero
    (A : AlicePotentialOutcomeModel Ω ι) (hZint : ∀ j : ι, Integrable (fun ω ↦ A.Z ω j) A.μ) :
    condExpGiven A.Z (fun ω ↦ A.Ypot 0 0 ω - ∑ j : ι, A.Z ω j * A.φTilde j) A.μ =ᵐ[A.μ]
      0 := by
  have : IsProbabilityMeasure A.μ := A.isProbabilityMeasure
  have hphi_int : Integrable (fun ω ↦ ∑ j : ι, A.Z ω j * A.φTilde j) A.μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hZint j).mul_const (A.φTilde j)
  have hphi_meas : Measurable[(MeasurableSpace.pi : MeasurableSpace (ι → ℝ)).comap A.Z]
      (fun ω ↦ ∑ j : ι, A.Z ω j * A.φTilde j) := by
    change Measurable[((MeasurableSpace.pi : MeasurableSpace (ι → ℝ)).comap A.Z)]
      ((fun z : ι → ℝ ↦ ∑ j : ι, z j * A.φTilde j) ∘ A.Z)
    have hlin : Measurable (fun z : ι → ℝ ↦ ∑ j : ι, z j * A.φTilde j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
    exact hlin.comp (comap_measurable A.Z)
  have hsub : condExpGiven A.Z (fun ω ↦ A.Ypot 0 0 ω - ∑ j : ι, A.Z ω j * A.φTilde j) A.μ =ᵐ[A.μ]
      condExpGiven A.Z (A.Ypot 0 0) A.μ -
        condExpGiven A.Z (fun ω ↦ ∑ j : ι, A.Z ω j * A.φTilde j) A.μ := by
    rw [condExpGiven_def, condExpGiven_def, condExpGiven_def]
    exact condExp_sub A.integrable_Y00 hphi_int _
  have hphi_ce : condExpGiven A.Z (fun ω ↦ ∑ j : ι, A.Z ω j * A.φTilde j) A.μ =
      fun ω ↦ ∑ j : ι, A.Z ω j * A.φTilde j := by
    rw [condExpGiven_def]
    exact condExp_of_stronglyMeasurable A.measurable_Z.comap_le hphi_meas.stronglyMeasurable
      hphi_int
  filter_upwards [hsub, A.condExp_Y00_ae] with ω hω₁ hω₂
  simp only [Pi.zero_apply, Pi.sub_apply] at hω₁ hω₂ ⊢
  rw [hphi_ce] at hω₁
  linarith

end AliceReduction

section Moments

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Population instrument second-moment matrix `𝔼[Z Zᵀ]` with `(j, k)`-entry
`∫ ω, Z ω j * Z ω k ∂μ`. -/
noncomputable def instrumentCovMatrix (μ : Measure Ω) (Z : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ ω, Z ω j * Z ω k ∂μ

/-- Definition-unfolding lemma for `instrumentCovMatrix`. -/
theorem instrumentCovMatrix_def (μ : Measure Ω) (Z : Ω → ι → ℝ) :
    instrumentCovMatrix μ Z = Matrix.of fun j k ↦ ∫ ω, Z ω j * Z ω k ∂μ := by rfl

/-- Entrywise evaluation of `instrumentCovMatrix`. -/
@[simp]
theorem instrumentCovMatrix_apply (μ : Measure Ω) (Z : Ω → ι → ℝ) (j k : ι) :
    instrumentCovMatrix μ Z j k = ∫ ω, Z ω j * Z ω k ∂μ := by rfl

/-- Population instrument cross-moment vector `𝔼[Z W]` with `j`-th entry
`∫ ω, Z ω j * W ω ∂μ`. -/
noncomputable def instrumentCrossMoment (μ : Measure Ω) (Z : Ω → ι → ℝ) (W : Ω → ℝ) : ι → ℝ :=
  fun j ↦ ∫ ω, Z ω j * W ω ∂μ

/-- Definition-unfolding lemma for `instrumentCrossMoment`. -/
theorem instrumentCrossMoment_def (μ : Measure Ω) (Z : Ω → ι → ℝ) (W : Ω → ℝ) :
    instrumentCrossMoment μ Z W = fun j ↦ ∫ ω, Z ω j * W ω ∂μ := by rfl

/-- Componentwise evaluation of `instrumentCrossMoment`. -/
@[simp]
theorem instrumentCrossMoment_apply (μ : Measure Ω) (Z : Ω → ι → ℝ) (W : Ω → ℝ) (j : ι) :
    instrumentCrossMoment μ Z W j = ∫ ω, Z ω j * W ω ∂μ := by rfl

end Moments

section ReducedFormAndOLS

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Reduced-form outcome slope vector `Γ = β • γ + π` induced by a linear IV model. -/
def LinearIVModel.reducedFormSlope (M : LinearIVModel Ω ι) : ι → ℝ :=
  M.β • M.γ + M.π

/-- Definition-unfolding lemma for `LinearIVModel.reducedFormSlope`. -/
theorem LinearIVModel.reducedFormSlope_def (M : LinearIVModel Ω ι) :
    M.reducedFormSlope = M.β • M.γ + M.π := by rfl

/-- Componentwise evaluation of `LinearIVModel.reducedFormSlope`. -/
@[simp]
theorem LinearIVModel.reducedFormSlope_apply (M : LinearIVModel Ω ι) (j : ι) :
    M.reducedFormSlope j = M.β * M.γ j + M.π j := by
  simp [reducedFormSlope]

/-- Reduced-form outcome error term `e = β * δ + ε` induced by a linear IV model. -/
def LinearIVModel.reducedFormError (M : LinearIVModel Ω ι) (ω : Ω) : ℝ :=
  M.β * M.δ ω + M.ε ω

/-- Definition-unfolding lemma for `LinearIVModel.reducedFormError`. -/
theorem LinearIVModel.reducedFormError_def (M : LinearIVModel Ω ι) :
    M.reducedFormError = fun ω ↦ M.β * M.δ ω + M.ε ω := by rfl

/-- Pointwise evaluation of `LinearIVModel.reducedFormError`. -/
@[simp]
theorem LinearIVModel.reducedFormError_apply (M : LinearIVModel Ω ι) (ω : Ω) :
    M.reducedFormError ω = M.β * M.δ ω + M.ε ω := by rfl

/-- The reduced-form slope `Γ = M.reducedFormSlope` satisfies `IsReducedFormDecomposition`. -/
theorem LinearIVModel.isReducedFormDecomposition (M : LinearIVModel Ω ι) :
    IsReducedFormDecomposition M.γ M.reducedFormSlope M.β M.π := by
  rw [isReducedFormDecomposition_iff, reducedFormSlope_def]

/-- Pointwise reduced-form equation `Y = Zᵀ Γ + e` derived from the first-stage and structural
outcome equations. -/
theorem LinearIVModel.reducedOutcome_eq (M : LinearIVModel Ω ι) (ω : Ω) :
    M.Y ω = (∑ j : ι, M.Z ω j * M.reducedFormSlope j) + M.reducedFormError ω := by
  rw [M.outcome_eq ω, M.firstStage_eq ω]
  simp only [reducedFormSlope_apply, reducedFormError_apply, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  have hsum : (∑ j : ι, M.Z ω j * (M.β * M.γ j)) = ∑ j : ι, M.Z ω j * M.γ j * M.β := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- The reduced-form error `e = β * δ + ε` has conditional mean zero given `Z` almost surely. -/
theorem LinearIVModel.condExp_reducedFormError_ae_zero (M : LinearIVModel Ω ι) :
    condExpGiven M.Z M.reducedFormError M.μ =ᵐ[M.μ] 0 := by
  have : IsProbabilityMeasure M.μ := M.isProbabilityMeasure
  have hadd : condExpGiven M.Z (fun ω ↦ M.β * M.δ ω + M.ε ω) M.μ =ᵐ[M.μ]
      condExpGiven M.Z (fun ω ↦ M.β * M.δ ω) M.μ + condExpGiven M.Z M.ε M.μ := by
    rw [condExpGiven_def, condExpGiven_def, condExpGiven_def]
    exact condExp_add (M.integrable_δ.const_mul M.β) M.integrable_ε _
  have hsmul : condExpGiven M.Z (fun ω ↦ M.β * M.δ ω) M.μ =ᵐ[M.μ]
      M.β • condExpGiven M.Z M.δ M.μ := by
    rw [condExpGiven_def, condExpGiven_def]
    exact condExp_smul M.β M.δ _
  filter_upwards [hadd, hsmul, M.condExp_δ_ae, M.condExp_ε_ae] with ω hω₁ hω₂ hω₃ hω₄
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω₁ hω₂ hω₃ hω₄ ⊢
  rw [M.reducedFormError_def]
  rw [hω₁, hω₂, hω₃, hω₄]
  ring

/-- Reduced-form linear model induced by a structural linear IV model `M`. -/
def LinearIVModel.toReducedFormModel (M : LinearIVModel Ω ι) : ReducedFormModel Ω ι where
  μ := M.μ
  Z := M.Z
  D := M.D
  Y := M.Y
  γ := M.γ
  Γ := M.reducedFormSlope
  δ := M.δ
  e := M.reducedFormError
  isProbabilityMeasure := M.isProbabilityMeasure
  measurable_Z := M.measurable_Z
  integrable_Z := M.integrable_Z
  firstStage_eq := M.firstStage_eq
  reducedOutcome_eq := M.reducedOutcome_eq
  condExp_δ_ae := M.condExp_δ_ae
  condExp_e_ae := M.condExp_reducedFormError_ae_zero

omit [Fintype ι] in
private lemma integral_Z_mul_eq_zero_of_condExp_ae_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ι → ℝ} (hZm : Measurable Z) (hZ2 : ∀ j : ι, MemLp (fun ω ↦ Z ω j) 2 μ)
    {u : Ω → ℝ} (hu2 : MemLp u 2 μ) (hu_ce : condExpGiven Z u μ =ᵐ[μ] 0) (j : ι) :
    ∫ ω, Z ω j * u ω ∂μ = 0 := by
  have horth : ∫ ω, Z ω j * (u ω - condExpGiven Z u μ ω) ∂μ = 0 := by
    change ∫ ω, (fun z : ι → ℝ ↦ z j) (Z ω) * (u ω - condExpGiven Z u μ ω) ∂μ = 0
    exact integral_comp_mul_sub_condExpGiven_eq_zero hZm hu2 (measurable_pi_apply j) (hZ2 j)
  have hcongr : (fun ω ↦ Z ω j * u ω) =ᵐ[μ] fun ω ↦ Z ω j * (u ω - condExpGiven Z u μ ω) := by
    filter_upwards [hu_ce] with ω hω
    simp only [Pi.zero_apply] at hω
    rw [hω, sub_zero]
  rw [integral_congr_ae hcongr]
  exact horth

/-- Population first-stage normal equation `𝔼[Z Zᵀ] γ = 𝔼[Z D]`. -/
theorem LinearIVModel.firstStage_normal_eq (M : LinearIVModel Ω ι)
    (hZ2 : ∀ j : ι, MemLp (fun ω ↦ M.Z ω j) 2 M.μ) (hδ2 : MemLp M.δ 2 M.μ) :
    Matrix.mulVec (instrumentCovMatrix M.μ M.Z) M.γ = instrumentCrossMoment M.μ M.Z M.D := by
  have : IsProbabilityMeasure M.μ := M.isProbabilityMeasure
  ext j
  rw [Matrix.mulVec_apply_eq_sum, instrumentCrossMoment_apply]
  have hD : (fun ω ↦ M.Z ω j * M.D ω) =
      fun ω ↦ (∑ k : ι, (M.Z ω j * M.Z ω k) * M.γ k) + M.Z ω j * M.δ ω := by
    ext ω
    rw [M.firstStage_eq ω, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_int : ∀ k ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ (M.Z ω j * M.Z ω k) * M.γ k) M.μ := fun k _ ↦
    ((hZ2 j).integrable_mul (hZ2 k)).mul_const (M.γ k)
  have hδ_int : Integrable (fun ω ↦ M.Z ω j * M.δ ω) M.μ := (hZ2 j).integrable_mul hδ2
  rw [hD, integral_add (integrable_finsetSum _ hsum_int) hδ_int,
    integral_Z_mul_eq_zero_of_condExp_ae_zero M.measurable_Z hZ2 hδ2 M.condExp_δ_ae j,
    add_zero, integral_finsetSum _ hsum_int]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [instrumentCovMatrix_apply, integral_mul_const]

/-- Population reduced-form normal equation `𝔼[Z Zᵀ] Γ = 𝔼[Z Y]`. -/
theorem LinearIVModel.reducedForm_normal_eq (M : LinearIVModel Ω ι)
    (hZ2 : ∀ j : ι, MemLp (fun ω ↦ M.Z ω j) 2 M.μ)
    (hδ2 : MemLp M.δ 2 M.μ) (hε2 : MemLp M.ε 2 M.μ) :
    Matrix.mulVec (instrumentCovMatrix M.μ M.Z) M.reducedFormSlope =
      instrumentCrossMoment M.μ M.Z M.Y := by
  have : IsProbabilityMeasure M.μ := M.isProbabilityMeasure
  ext j
  rw [Matrix.mulVec_apply_eq_sum, instrumentCrossMoment_apply]
  have he2 : MemLp M.reducedFormError 2 M.μ := by
    rw [M.reducedFormError_def]
    exact (hδ2.const_smul M.β).add hε2
  have hY : (fun ω ↦ M.Z ω j * M.Y ω) =
      fun ω ↦ (∑ k : ι, (M.Z ω j * M.Z ω k) * M.reducedFormSlope k) +
        M.Z ω j * M.reducedFormError ω := by
    ext ω
    rw [M.reducedOutcome_eq ω, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_int : ∀ k ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ (M.Z ω j * M.Z ω k) * M.reducedFormSlope k) M.μ := fun k _ ↦
    ((hZ2 j).integrable_mul (hZ2 k)).mul_const (M.reducedFormSlope k)
  have he_int : Integrable (fun ω ↦ M.Z ω j * M.reducedFormError ω) M.μ :=
    (hZ2 j).integrable_mul he2
  rw [hY, integral_add (integrable_finsetSum _ hsum_int) he_int,
    integral_Z_mul_eq_zero_of_condExp_ae_zero M.measurable_Z hZ2 he2
      M.condExp_reducedFormError_ae_zero j,
    add_zero, integral_finsetSum _ hsum_int]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [instrumentCovMatrix_apply, integral_mul_const]

/-- Population OLS identification of the first-stage vector `γ = 𝔼[Z Zᵀ]⁻¹ 𝔼[Z D]` when
`𝔼[Z Zᵀ]` has unit determinant. -/
theorem LinearIVModel.firstStage_ols_eq [DecidableEq ι] (M : LinearIVModel Ω ι)
    (hZ2 : ∀ j : ι, MemLp (fun ω ↦ M.Z ω j) 2 M.μ) (hδ2 : MemLp M.δ 2 M.μ)
    (hdet : IsUnit (instrumentCovMatrix M.μ M.Z).det) :
    Matrix.mulVec (instrumentCovMatrix M.μ M.Z)⁻¹ (instrumentCrossMoment M.μ M.Z M.D) = M.γ := by
  rw [← M.firstStage_normal_eq hZ2 hδ2, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Population OLS identification of the reduced-form vector `Γ = 𝔼[Z Zᵀ]⁻¹ 𝔼[Z Y]` when
`𝔼[Z Zᵀ]` has unit determinant. -/
theorem LinearIVModel.reducedForm_ols_eq [DecidableEq ι] (M : LinearIVModel Ω ι)
    (hZ2 : ∀ j : ι, MemLp (fun ω ↦ M.Z ω j) 2 M.μ)
    (hδ2 : MemLp M.δ 2 M.μ) (hε2 : MemLp M.ε 2 M.μ)
    (hdet : IsUnit (instrumentCovMatrix M.μ M.Z).det) :
    Matrix.mulVec (instrumentCovMatrix M.μ M.Z)⁻¹ (instrumentCrossMoment M.μ M.Z M.Y) =
      M.reducedFormSlope := by
  rw [← M.reducedForm_normal_eq hZ2 hδ2 hε2, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end ReducedFormAndOLS

section IdentificationTheorems

variable {ι : Type*}

private lemma isReducedFormDecomposition_pi_eq {γ Γ : ι → ℝ} {β₁ β₂ : ℝ} {π₁ π₂ : ι → ℝ}
    (hdec₁ : IsReducedFormDecomposition γ Γ β₁ π₁)
    (hdec₂ : IsReducedFormDecomposition γ Γ β₂ π₂) (hβ : β₁ = β₂) :
    π₁ = π₂ := by
  rw [isReducedFormDecomposition_iff] at hdec₁ hdec₂
  ext k
  have hk₁ := congr_fun hdec₁ k
  have hk₂ := congr_fun hdec₂ k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk₁ hk₂
  rw [hβ] at hk₁
  linarith

/-- If instrument `j` is relevant (`γ j ≠ 0`) and valid (`π j = 0`), then `β = Γ j / γ j`
for any reduced-form decomposition `Γ = β • γ + π`. -/
theorem causalEffect_eq_of_isValidInstrument {γ Γ π : ι → ℝ} {β : ℝ} {j : ι}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hγ : γ j ≠ 0)
    (hval : IsValidInstrument π j) :
    β = Γ j / γ j := by
  have hj := isReducedFormDecomposition_apply hdec j
  rw [isValidInstrument_iff] at hval
  rw [hval, add_zero] at hj
  exact (eq_div_iff hγ).mpr hj.symm

/-- Unique identification from a known valid instrument: if `j` is relevant (`γ j ≠ 0`) and both
`(β₁, π₁)` and `(β₂, π₂)` satisfy `Γ = β • γ + π` with `j` valid under both `π₁` and `π₂`, then
`β₁ = β₂` and `π₁ = π₂`. -/
theorem unique_of_isValidInstrument {γ Γ : ι → ℝ} {β₁ β₂ : ℝ} {π₁ π₂ : ι → ℝ} {j : ι}
    (hγ : γ j ≠ 0)
    (hdec₁ : IsReducedFormDecomposition γ Γ β₁ π₁)
    (hdec₂ : IsReducedFormDecomposition γ Γ β₂ π₂)
    (hval₁ : IsValidInstrument π₁ j)
    (hval₂ : IsValidInstrument π₂ j) :
    β₁ = β₂ ∧ π₁ = π₂ := by
  have hβ₁ := causalEffect_eq_of_isValidInstrument hdec₁ hγ hval₁
  have hβ₂ := causalEffect_eq_of_isValidInstrument hdec₂ hγ hval₂
  have hβ : β₁ = β₂ := hβ₁.trans hβ₂.symm
  exact ⟨hβ, isReducedFormDecomposition_pi_eq hdec₁ hdec₂ hβ⟩

/-- Unrestricted underidentification (`p` equations, `p + 1` unknowns): without restrictions on
`π`, every `β' : ℝ` admits a matching `π'` such that `Γ = β' • γ + π'`. -/
theorem exists_isReducedFormDecomposition (γ Γ : ι → ℝ) (β' : ℝ) :
    ∃ π' : ι → ℝ, IsReducedFormDecomposition γ Γ β' π' := by
  refine ⟨Γ - β' • γ, ?_⟩
  rw [isReducedFormDecomposition_iff]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Majority Rule unique identification**: if all instruments are relevant (`γ j ≠ 0`) and
`(β₁, π₁)` and `(β₂, π₂)` both satisfy `Γ = β • γ + π` and the majority rule (`p < 2 * #𝒱`),
then `β₁ = β₂` and `π₁ = π₂`. -/
theorem unique_of_satisfiesMajorityRule [Fintype ι] {γ Γ : ι → ℝ} {β₁ β₂ : ℝ} {π₁ π₂ : ι → ℝ}
    (hγ : ∀ j : ι, γ j ≠ 0)
    (hdec₁ : IsReducedFormDecomposition γ Γ β₁ π₁)
    (hdec₂ : IsReducedFormDecomposition γ Γ β₂ π₂)
    (hmaj₁ : SatisfiesMajorityRule π₁)
    (hmaj₂ : SatisfiesMajorityRule π₂) :
    β₁ = β₂ ∧ π₁ = π₂ := by
  obtain ⟨j, hj₁, hj₂⟩ := exists_isValidInstrument_of_majority hmaj₁ hmaj₂
  have hβ₁ : β₁ = Γ j / γ j := causalEffect_eq_of_isValidInstrument hdec₁ (hγ j) hj₁
  have hβ₂ : β₂ = Γ j / γ j := causalEffect_eq_of_isValidInstrument hdec₂ (hγ j) hj₂
  have hβ : β₁ = β₂ := hβ₁.trans hβ₂.symm
  exact ⟨hβ, isReducedFormDecomposition_pi_eq hdec₁ hdec₂ hβ⟩

/-- **Sharpness of the 50% majority threshold**: when `p = 2` and `#𝒱 = 1 = p / 2`, distinct
structural parameters `(β₁, π₁) = (1, ![0, 1])` and `(β₂, π₂) = (2, ![-1, 0])` generate the same
reduced-form coefficients `(γ, Γ) = (![1, 1], ![1, 2])`. -/
theorem majorityThreshold_sharpness_finTwo :
    let γ : Fin 2 → ℝ := ![1, 1]
    let Γ : Fin 2 → ℝ := ![1, 2]
    let π₁ : Fin 2 → ℝ := ![0, 1]
    let π₂ : Fin 2 → ℝ := ![-1, 0]
    (∀ j : Fin 2, γ j ≠ 0) ∧
      IsReducedFormDecomposition γ Γ 1 π₁ ∧
      IsReducedFormDecomposition γ Γ 2 π₂ ∧
      (validInstruments π₁).card = 1 ∧
      (validInstruments π₂).card = 1 ∧
      (1 : ℝ) ≠ 2 := by
  classical
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [isReducedFormDecomposition_iff]
    ext j
    fin_cases j
    · simp [Pi.add_apply]
    · simp [Pi.add_apply]
      norm_num
  · rw [isReducedFormDecomposition_iff]
    ext j
    fin_cases j
    · simp [Pi.add_apply]
      norm_num
    · simp [Pi.add_apply]
  · have hset : validInstruments (![0, 1] : Fin 2 → ℝ) = {0} := by
      ext j
      fin_cases j <;> simp
    rw [hset]
    simp
  · have hset : validInstruments (![-1, 0] : Fin 2 → ℝ) = {1} := by
      ext j
      fin_cases j <;> simp
    rw [hset]
    simp

/-- For any non-zero ratio `c ≠ 0` and relevant instruments `γ`, every cluster `ℐ_c(π, γ)` is
disjoint from `𝒱(π)` and thus satisfies `2 * #ℐ_c < p` under the majority rule. -/
theorem two_mul_card_invalidityCluster_lt_of_satisfiesMajorityRule [Fintype ι] {π γ : ι → ℝ}
    (_hγ : ∀ j : ι, γ j ≠ 0) (hmaj : SatisfiesMajorityRule π) {c : ℝ} (hc : c ≠ 0) :
    2 * (invalidityCluster π γ c).card < Fintype.card ι := by
  classical
  have hdisj : Disjoint (invalidityCluster π γ c) (validInstruments π) := by
    rw [Finset.disjoint_left]
    intro j hjc hjv
    rw [mem_invalidityCluster_iff] at hjc
    rw [mem_validInstruments_iff, isValidInstrument_iff] at hjv
    rw [hjv, zero_div] at hjc
    exact hc hjc.symm
  have hunion : (invalidityCluster π γ c ∪ validInstruments π).card =
      (invalidityCluster π γ c).card + (validInstruments π).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (invalidityCluster π γ c ∪ validInstruments π).card ≤ Fintype.card ι :=
    (invalidityCluster π γ c ∪ validInstruments π).card_le_univ
  rw [satisfiesMajorityRule_iff] at hmaj
  omega

/-- **Majority implies Plurality**: if all instruments are relevant and the majority rule holds,
then the plurality rule holds (`#ℐ_c(π, γ) < #𝒱(π)` for every `c ≠ 0`). -/
theorem satisfiesPluralityRule_of_satisfiesMajorityRule [Fintype ι] {π γ : ι → ℝ}
    (hγ : ∀ j : ι, γ j ≠ 0) (hmaj : SatisfiesMajorityRule π) :
    SatisfiesPluralityRule π γ := by
  rw [satisfiesPluralityRule_iff]
  intro c hc
  have hc_lt := two_mul_card_invalidityCluster_lt_of_satisfiesMajorityRule hγ hmaj hc
  rw [satisfiesMajorityRule_iff] at hmaj
  omega

/-- For any reduced-form decomposition `Γ = β • γ + π` with `γ j ≠ 0`, instrument `j` belongs to
the cluster `ℐ_{Γ_j / γ_j - β}(π, γ)`. -/
theorem mem_invalidityCluster_ratio_sub [Fintype ι] {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) {j : ι} (hγ : γ j ≠ 0) :
    j ∈ invalidityCluster π γ (Γ j / γ j - β) := by
  rw [mem_invalidityCluster_iff]
  have hj := isReducedFormDecomposition_apply hdec j
  have hπ : π j = Γ j - β * γ j := by linarith
  rw [hπ, sub_div, mul_div_cancel_right₀ _ hγ]

/-- Every level set `{j | Γ j / γ j = b}` coincides with the invalidity cluster
`ℐ_{b - β}(π, γ)`. -/
theorem filter_ratio_eq_invalidityCluster [Fintype ι] {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hγ : ∀ j : ι, γ j ≠ 0) (b : ℝ) :
    (@Finset.filter ι (fun j ↦ Γ j / γ j = b) (Classical.decPred _) Finset.univ) =
      invalidityCluster π γ (b - β) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_invalidityCluster_iff]
  have hj := isReducedFormDecomposition_apply hdec j
  have hdiv : Γ j / γ j = β + π j / γ j := by
    rw [hj, add_div, mul_div_cancel_right₀ _ (hγ j)]
  constructor
  · intro hb
    linarith
  · intro hπ
    linarith

/-- **Plurality Rule unique identification**: if all instruments are relevant (`γ j ≠ 0`) and
`(β₁, π₁)` and `(β₂, π₂)` both satisfy `Γ = β • γ + π` and the plurality rule, then `β₁ = β₂`
and `π₁ = π₂`. -/
theorem unique_of_satisfiesPluralityRule [Fintype ι] {γ Γ : ι → ℝ} {β₁ β₂ : ℝ} {π₁ π₂ : ι → ℝ}
    (hγ : ∀ j : ι, γ j ≠ 0)
    (hdec₁ : IsReducedFormDecomposition γ Γ β₁ π₁)
    (hdec₂ : IsReducedFormDecomposition γ Γ β₂ π₂)
    (hplu₁ : SatisfiesPluralityRule π₁ γ)
    (hplu₂ : SatisfiesPluralityRule π₂ γ) :
    β₁ = β₂ ∧ π₁ = π₂ := by
  have hβ : β₁ = β₂ := by
    by_contra hne
    have hV₂ : validInstruments π₂ = invalidityCluster π₁ γ (β₂ - β₁) := by
      rw [← invalidityCluster_zero_eq_validInstruments hγ, ← sub_self β₂,
        ← filter_ratio_eq_invalidityCluster hdec₂ hγ β₂,
        filter_ratio_eq_invalidityCluster hdec₁ hγ β₂]
    have hV₁ : validInstruments π₁ = invalidityCluster π₂ γ (β₁ - β₂) := by
      rw [← invalidityCluster_zero_eq_validInstruments hγ, ← sub_self β₁,
        ← filter_ratio_eq_invalidityCluster hdec₁ hγ β₁,
        filter_ratio_eq_invalidityCluster hdec₂ hγ β₁]
    rw [satisfiesPluralityRule_iff] at hplu₁ hplu₂
    have hlt₁ : (validInstruments π₂).card < (validInstruments π₁).card := by
      rw [hV₂]
      exact hplu₁ (β₂ - β₁) (sub_ne_zero.mpr (Ne.symm hne))
    have hlt₂ : (validInstruments π₁).card < (validInstruments π₂).card := by
      rw [hV₁]
      exact hplu₂ (β₁ - β₂) (sub_ne_zero.mpr hne)
    omega
  exact ⟨hβ, isReducedFormDecomposition_pi_eq hdec₁ hdec₂ hβ⟩

/-- **Equivalence of Andrews's (1999) condition and the Plurality Rule**: when the candidate
instrument type `ι` is nonempty and all instruments are relevant (`γ j ≠ 0`),
`SatisfiesAndrewsCondition π γ ↔ SatisfiesPluralityRule π γ`. -/
theorem satisfiesAndrewsCondition_iff_satisfiesPluralityRule [Fintype ι] [Nonempty ι]
    {π γ : ι → ℝ} (hγ : ∀ j : ι, γ j ≠ 0) :
    SatisfiesAndrewsCondition π γ ↔ SatisfiesPluralityRule π γ := by
  classical
  rw [satisfiesAndrewsCondition_iff, satisfiesPluralityRule_iff]
  constructor
  · intro hand c hc
    by_contra hle
    push Not at hle
    rcases (validInstruments π).eq_empty_or_nonempty with hVempty | hVne
    · obtain ⟨j₀⟩ := ‹Nonempty ι›
      have hne0 : ({j₀} : Finset ι) ≠ validInstruments π := by
        rw [hVempty]
        exact Finset.singleton_ne_empty j₀
      have hcard0 : (validInstruments π).card ≤ ({j₀} : Finset ι).card := by
        rw [hVempty, Finset.card_empty]
        exact Nat.zero_le _
      have hj₀_not_val : π j₀ ≠ 0 := by
        intro h0
        have : j₀ ∈ validInstruments π := by
          rw [mem_validInstruments_iff, isValidInstrument_iff]
          exact h0
        rw [hVempty] at this
        simp at this
      have hq0 : π j₀ / γ j₀ ≠ 0 := div_ne_zero hj₀_not_val (hγ j₀)
      obtain ⟨j, hjmem, hjne⟩ := hand {j₀} hcard0 hne0 (π j₀ / γ j₀) hq0
      rw [Finset.mem_singleton] at hjmem
      rw [hjmem, div_mul_cancel₀ _ (hγ j₀)] at hjne
      exact hjne rfl
    · have hne : invalidityCluster π γ c ≠ validInstruments π := by
        intro heq
        obtain ⟨j, hj⟩ := hVne
        have hjc : j ∈ invalidityCluster π γ c := heq.symm ▸ hj
        rw [mem_invalidityCluster_iff] at hjc
        rw [mem_validInstruments_iff, isValidInstrument_iff] at hj
        rw [hj, zero_div] at hjc
        exact hc hjc.symm
      obtain ⟨j, hjmem, hjne⟩ := hand (invalidityCluster π γ c) hle hne c hc
      rw [mem_invalidityCluster_iff] at hjmem
      exact hjne ((div_eq_iff (hγ j)).mp hjmem)
  · intro hplu C hcard _ q hq
    by_contra hall
    push Not at hall
    have hsub : C ⊆ invalidityCluster π γ q := by
      intro j hj
      rw [mem_invalidityCluster_iff, div_eq_iff (hγ j)]
      exact hall j hj
    have hle : C.card ≤ (invalidityCluster π γ q).card := Finset.card_le_card hsub
    have hlt := hplu q hq
    omega

/-- **Majority implies Andrews's condition**: if all instruments are relevant and the majority rule
holds (which implies `0 < Fintype.card ι`, hence `Nonempty ι`), then Andrews's (1999)
identification condition holds. -/
theorem satisfiesAndrewsCondition_of_satisfiesMajorityRule [Fintype ι] {π γ : ι → ℝ}
    (hγ : ∀ j : ι, γ j ≠ 0) (hmaj : SatisfiesMajorityRule π) :
    SatisfiesAndrewsCondition π γ := by
  have hne : Nonempty ι := by
    rw [← Fintype.card_pos_iff]
    have hle := card_validInstruments_le π
    rw [satisfiesMajorityRule_iff] at hmaj
    omega
  exact (satisfiesAndrewsCondition_iff_satisfiesPluralityRule hγ).mpr
    (satisfiesPluralityRule_of_satisfiesMajorityRule hγ hmaj)

end IdentificationTheorems

end Papers.arxiv_2407_19558

end
