module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Davies, "Estimating sample paths
   of Gauss-Markov processes from noisy data", arXiv:2404.00784,
   https://arxiv.org/abs/2404.00784v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.Gaussian
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Conditional Multivariate Gaussian Distributions and Independence

Foundational conditional expectation, conditional variance, conditional covariance, conditional
Gaussian law, and generalized-Schur-complement conditional independence results used throughout the
formalization of Davies's Gauss-Markov sample-path estimation note.

## Main declarations

- `Papers.arxiv_2404_00784.condCov`, `Papers.arxiv_2404_00784.condVar`: conditional covariance
  and conditional variance given a random observation, together with linearity and independent
  residual decomposition lemmas (`condExp_add_of_indepFun`, `condVar_add_of_indepFun`,
  `condVar_of_measurable_add_of_indepFun`, `condCov_of_measurable_add_of_indepFun`,
  `condDistrib_add_of_measurable_of_indepFun`).
- `Papers.arxiv_2404_00784.hasLaw_multivariateGaussian_of_hasGaussianLaw`: representation of any
  `HasGaussianLaw` vector on `EuclideanSpace ℝ ι` as `multivariateGaussian m S` with explicit
  coordinate means and covariances.
- `Papers.arxiv_2404_00784.lemma_conditional_many`,
  `Papers.arxiv_2404_00784.lemma_conditional_many_finAdd`: regular conditional Gaussian
  distribution of a block subvector given an invertible complementary block.
- `Papers.arxiv_2404_00784.condExp_fst_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2404_00784.condCov_fst_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2404_00784.condVar_fst_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2404_00784.condDistrib_scalar_of_hasLaw_multivariateGaussian`: conditional
  moments and scalar Gaussian conditional laws for general positive-semidefinite joint covariances.
- `Papers.arxiv_2404_00784.condIndepFun_triple_of_hasLaw_multivariateGaussian_iff`,
  `Papers.arxiv_2404_00784.indepFun_residual_of_condIndepFun_gaussian`: generalized Schur
  complement characterization of conditional independence for jointly Gaussian triples and total
  independence of the conditional regression residual.

## Source correspondence

- `main.tex`, Section 2, Lemma 1
  (`\label{lem:conditional-many}`, eq. `\label{eq:conditional-many}`).

## Formalization Notes

None in Lemma 1; general positive-semidefinite pseudoinverse
versions are provided alongside the invertible-block formulation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix RealInnerProductSpace NNReal

namespace Papers.arxiv_2404_00784

/-! ### 1. Conditional Covariance, Conditional Variance, and Orthogonal Residuals -/

section ConditionalMoments

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

private abbrev sigmaAlg (Z : Ω → β) : MeasurableSpace Ω :=
  MeasurableSpace.comap Z inferInstance

/-- Conditional covariance `P[(U - P[U | σ(Z)]) * (V - P[V | σ(Z)]) | σ(Z)]` of two real random
variables `U` and `V` given a measurable observation `Z`. -/
def condCov (P : Measure Ω) (U V : Ω → ℝ) (Z : Ω → β) : Ω → ℝ :=
  P[(fun ω ↦ (U ω - P[U | MeasurableSpace.comap Z inferInstance] ω) *
    (V ω - P[V | MeasurableSpace.comap Z inferInstance] ω)) |
    MeasurableSpace.comap Z inferInstance]

/-- Definitional expansion of `condCov`. -/
lemma condCov_def (P : Measure Ω) (U V : Ω → ℝ) (Z : Ω → β) :
    condCov P U V Z =
      P[(fun ω ↦ (U ω - P[U | MeasurableSpace.comap Z inferInstance] ω) *
        (V ω - P[V | MeasurableSpace.comap Z inferInstance] ω)) |
        MeasurableSpace.comap Z inferInstance] := rfl

/-- Conditional variance `P[(U - P[U | σ(Z)]) ^ 2 | σ(Z)]` of a real random variable `U` given a
measurable observation `Z`. -/
def condVar (P : Measure Ω) (U : Ω → ℝ) (Z : Ω → β) : Ω → ℝ :=
  P[(fun ω ↦ (U ω - P[U | MeasurableSpace.comap Z inferInstance] ω) ^ 2) |
    MeasurableSpace.comap Z inferInstance]

/-- Definitional expansion of `condVar`. -/
lemma condVar_def (P : Measure Ω) (U : Ω → ℝ) (Z : Ω → β) :
    condVar P U Z =
      P[(fun ω ↦ (U ω - P[U | MeasurableSpace.comap Z inferInstance] ω) ^ 2) |
        MeasurableSpace.comap Z inferInstance] := rfl

/-- Conditional variance coincides with self-conditional covariance. -/
lemma condVar_eq_condCov_self (P : Measure Ω) (U : Ω → ℝ) (Z : Ω → β) :
    condVar P U Z = condCov P U U Z := by
  simp_rw [condVar_def, condCov_def, sq]

/-- Symmetry of conditional covariance. -/
lemma condCov_comm (P : Measure Ω) (U V : Ω → ℝ) (Z : Ω → β) :
    condCov P U V Z = condCov P V U Z := by
  simp_rw [condCov_def, mul_comm]

/-- Conditional covariance respects `P`-almost-everywhere equality. -/
lemma condCov_congr_ae {P : Measure Ω} {U U' V V' : Ω → ℝ} {Z : Ω → β}
    (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') :
    condCov P U V Z =ᵐ[P] condCov P U' V' Z := by
  refine condExp_congr_ae ?_
  have hcU := condExp_congr_ae (m := MeasurableSpace.comap Z inferInstance) hU
  have hcV := condExp_congr_ae (m := MeasurableSpace.comap Z inferInstance) hV
  filter_upwards [hU, hV, hcU, hcV] with ω hu hv hcu hcv
  rw [hu, hv, hcu, hcv]

/-- Conditional variance respects `P`-almost-everywhere equality. -/
lemma condVar_congr_ae {P : Measure Ω} {U U' : Ω → ℝ} {Z : Ω → β}
    (hU : U =ᵐ[P] U') :
    condVar P U Z =ᵐ[P] condVar P U' Z := by
  simpa only [condVar_eq_condCov_self] using condCov_congr_ae hU hU

/-- Conditional variance is `P`-almost surely nonnegative. -/
lemma condVar_nonneg_ae {P : Measure Ω} [IsFiniteMeasure P] (U : Ω → ℝ) {Z : Ω → β}
    (hZ : Measurable Z) :
    ∀ᵐ ω ∂P, 0 ≤ condVar P U Z ω :=
  have : SigmaFinite (P.trim hZ.comap_le) := inferInstance
  condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)

/-- Conditional expectation of a random variable independent of `Z` is almost surely constant. -/
lemma condExp_eq_const_of_indepFun {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → ℝ} {Z : Ω → β} (hZ : Measurable Z)
    (hR : AEStronglyMeasurable R P) (hind : IndepFun R Z P) :
    P[R | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, R ω ∂P := by
  let R' := hR.mk R
  have hRR' : R =ᵐ[P] R' := hR.ae_eq_mk
  have hR'_meas : Measurable R' := hR.stronglyMeasurable_mk.measurable
  have hind' : Indep (MeasurableSpace.comap R' inferInstance)
      (MeasurableSpace.comap Z inferInstance) P :=
    (IndepFun_iff_Indep _ _ _).mp (hind.congr hRR' Filter.EventuallyEq.rfl)
  have : SigmaFinite (P.trim hZ.comap_le) := inferInstance
  have hce : P[R' | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, R' ω ∂P :=
    condExp_indep_eq hR'_meas.comap_le hZ.comap_le
      (stronglyMeasurable_iff_measurable.mpr (comap_measurable R')) hind'
  refine (condExp_congr_ae hRR').trans ?_
  filter_upwards [hce] with ω hω
  rw [hω, integral_congr_ae hRR']

/-- Adding a centered independent noise term leaves conditional expectation unchanged. -/
lemma condExp_add_of_indepFun {P : Measure Ω} [IsFiniteMeasure P]
    {H R : Ω → ℝ} {Z : Ω → β} (hZ : Measurable Z)
    (hH : Integrable H P) (hR : Integrable R P)
    (hind : IndepFun R Z P) (hR0 : ∫ ω, R ω ∂P = 0) :
    P[fun ω ↦ H ω + R ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[H | MeasurableSpace.comap Z inferInstance] := by
  have hadd : P[H + R | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[H | MeasurableSpace.comap Z inferInstance] +
        P[R | MeasurableSpace.comap Z inferInstance] :=
    condExp_add hH hR (MeasurableSpace.comap Z inferInstance)
  have hR_ce := condExp_eq_const_of_indepFun hZ hR.aestronglyMeasurable hind
  filter_upwards [hadd, hR_ce] with ω h1 h2
  change P[H + R | MeasurableSpace.comap Z inferInstance] ω = _
  rw [h1, Pi.add_apply, h2, hR0, add_zero]

/-- Conditional expectation of a `σ(Z)`-measurable variable plus centered independent noise. -/
lemma condExp_add_of_measurable_of_indepFun {P : Measure Ω} [IsFiniteMeasure P]
    {H R : Ω → ℝ} {Z : Ω → β} (hZ : Measurable Z)
    (hHm : Measurable[MeasurableSpace.comap Z inferInstance] H)
    (hH : Integrable H P) (hR : Integrable R P)
    (hind : IndepFun R Z P) (hR0 : ∫ ω, R ω ∂P = 0) :
    P[fun ω ↦ H ω + R ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P] H := by
  refine (condExp_add_of_indepFun hZ hH hR hind hR0).trans ?_
  rw [condExp_of_stronglyMeasurable hZ.comap_le (stronglyMeasurable_iff_measurable.mpr hHm) hH]

/-- Conditional variance of `H + R` when `R` is centered and independent of `(H, Z)`. -/
lemma condVar_add_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {H R : Ω → ℝ} {Z : Ω → β} (hZ : Measurable Z) (hHm : Measurable H)
    (hH : MemLp H 2 P) (hR : MemLp R 2 P)
    (hind : IndepFun R (fun ω ↦ (H ω, Z ω)) P) (hR0 : ∫ ω, R ω ∂P = 0) :
    condVar P (fun ω ↦ H ω + R ω) Z =ᵐ[P]
      fun ω ↦ condVar P H Z ω + Var[R; P] := by
  have hmZ_le : sigmaAlg Z ≤ sigmaAlg (fun ω ↦ (H ω, Z ω)) := by
    have hcomp : Z = Prod.snd ∘ (fun ω ↦ (H ω, Z ω)) := rfl
    rw [show sigmaAlg Z = sigmaAlg (Prod.snd ∘ fun ω ↦ (H ω, Z ω)) from
      congrArg (fun f ↦ MeasurableSpace.comap f inferInstance) hcomp,
      sigmaAlg, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hmHZ_le : sigmaAlg (fun ω ↦ (H ω, Z ω)) ≤ ‹MeasurableSpace Ω› :=
    (hHm.prodMk hZ).comap_le
  have hindZ : IndepFun R Z P := hind.comp measurable_id measurable_snd
  have hHR_ce : P[fun ω ↦ H ω + R ω | sigmaAlg Z] =ᵐ[P] P[H | sigmaAlg Z] :=
    condExp_add_of_indepFun hZ (hH.integrable one_le_two) (hR.integrable one_le_two) hindZ hR0
  let D : Ω → ℝ := fun ω ↦ H ω - P[H | sigmaAlg Z] ω
  have hD_meas : StronglyMeasurable[sigmaAlg (fun ω ↦ (H ω, Z ω))] D := by
    have hH_mHZ : StronglyMeasurable[sigmaAlg (fun ω ↦ (H ω, Z ω))] H :=
      stronglyMeasurable_iff_measurable.mpr
        (measurable_fst.comp (Measurable.of_comap_le le_rfl))
    have hce_mHZ : StronglyMeasurable[sigmaAlg (fun ω ↦ (H ω, Z ω))] (P[H | sigmaAlg Z]) :=
      stronglyMeasurable_condExp.mono hmZ_le
    exact hH_mHZ.sub hce_mHZ
  have hD_lp : MemLp D 2 P := hH.sub (hH.condExp one_le_two)
  have hDR_int : Integrable (fun ω ↦ D ω * R ω) P := hD_lp.integrable_mul hR
  have hR_ce_mHZ : P[R | sigmaAlg (fun ω ↦ (H ω, Z ω))] =ᵐ[P] fun _ ↦ 0 := by
    have h := condExp_eq_const_of_indepFun (hHm.prodMk hZ) hR.aestronglyMeasurable hind
    filter_upwards [h] with ω hω
    rw [hω, hR0]
  have hDR_ce_mHZ : P[fun ω ↦ D ω * R ω | sigmaAlg (fun ω ↦ (H ω, Z ω))] =ᵐ[P] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hD_meas hDR_int
      (hR.integrable one_le_two)
    filter_upwards [hpull, hR_ce_mHZ] with ω h1 h2
    change P[fun ω' ↦ D ω' * R ω' | sigmaAlg (fun ω ↦ (H ω, Z ω))] ω =
      D ω * P[R | sigmaAlg (fun ω ↦ (H ω, Z ω))] ω at h1
    change P[fun ω' ↦ D ω' * R ω' | sigmaAlg (fun ω ↦ (H ω, Z ω))] ω = 0
    rw [h1, h2, mul_zero]
  have hDR_ce_mZ : P[fun ω ↦ D ω * R ω | sigmaAlg Z] =ᵐ[P] 0 := by
    have : SigmaFinite (P.trim hmHZ_le) := inferInstance
    have htower :=
      (condExp_condExp_of_le (μ := P) hmZ_le hmHZ_le (f := fun ω ↦ D ω * R ω)).symm
    have hcongr := condExp_congr_ae (m := sigmaAlg Z) hDR_ce_mHZ
    filter_upwards [htower, hcongr] with ω h1 h2
    rw [h1, h2, condExp_zero]
  have hR2_ce : P[fun ω ↦ R ω ^ 2 | sigmaAlg Z] =ᵐ[P] fun _ ↦ Var[R; P] := by
    have hindR2 : IndepFun (fun ω ↦ R ω ^ 2) Z P :=
      hindZ.comp (measurable_id.pow_const 2) measurable_id
    have hce := condExp_eq_const_of_indepFun hZ (hR.aestronglyMeasurable.pow 2) hindR2
    change P[fun ω ↦ R ω ^ 2 | sigmaAlg Z] =ᵐ[P] fun _ ↦ ∫ ω, R ω ^ 2 ∂P at hce
    have hvar : Var[R; P] = ∫ ω, R ω ^ 2 ∂P := by
      rw [variance_eq_sub hR, hR0, zero_pow two_ne_zero, sub_zero]
      rfl
    filter_upwards [hce] with ω hω
    rw [hω, hvar]
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) P := hD_lp.integrable_sq
  have hR2_int : Integrable (fun ω ↦ R ω ^ 2) P := hR.integrable_sq
  have h2DR_int : Integrable (fun ω ↦ 2 * (D ω * R ω)) P := hDR_int.const_mul 2
  have hexpand : (fun ω ↦ (H ω + R ω - P[fun ω' ↦ H ω' + R ω' | sigmaAlg Z] ω) ^ 2) =ᵐ[P]
      (fun ω ↦ D ω ^ 2 + 2 * (D ω * R ω) + R ω ^ 2) := by
    filter_upwards [hHR_ce] with ω hω
    simp only [D]
    rw [hω]
    ring
  have hadd1 := condExp_add (hD2_int.add h2DR_int) hR2_int (sigmaAlg Z)
  have hadd2 := condExp_add hD2_int h2DR_int (sigmaAlg Z)
  have hmul2 := condExp_smul (m₀ := ‹MeasurableSpace Ω›) (μ := P)
    (2 : ℝ) (fun ω ↦ D ω * R ω) (sigmaAlg Z)
  refine (condExp_congr_ae hexpand).trans ?_
  filter_upwards [hadd1, hadd2, hmul2, hDR_ce_mZ, hR2_ce] with ω ha1 ha2 hm2 hdr hr2
  change P[(fun ω' ↦ D ω' ^ 2 + 2 * (D ω' * R ω') + R ω' ^ 2) | sigmaAlg Z] ω =
    condVar P H Z ω + Var[R; P]
  have h1 : P[(fun ω' ↦ D ω' ^ 2 + 2 * (D ω' * R ω') + R ω' ^ 2) | sigmaAlg Z] ω =
      P[(fun ω' ↦ D ω' ^ 2 + 2 * (D ω' * R ω')) | sigmaAlg Z] ω +
        P[(fun ω' ↦ R ω' ^ 2) | sigmaAlg Z] ω := ha1
  have h2 : P[(fun ω' ↦ D ω' ^ 2 + 2 * (D ω' * R ω')) | sigmaAlg Z] ω =
      P[(fun ω' ↦ D ω' ^ 2) | sigmaAlg Z] ω +
        P[(fun ω' ↦ 2 * (D ω' * R ω')) | sigmaAlg Z] ω := ha2
  have h3 : P[(fun ω' ↦ 2 * (D ω' * R ω')) | sigmaAlg Z] ω =
      2 * P[(fun ω' ↦ D ω' * R ω') | sigmaAlg Z] ω := hm2
  rw [h1, h2, h3, hdr, hr2]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  rfl

/-- When `H` is `σ(Z)`-measurable and `R` is centered and independent of `Z`, `condVar (H + R) Z`
equals `Var[R; P]`. -/
lemma condVar_of_measurable_add_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {H R : Ω → ℝ} {Z : Ω → β} (hZ : Measurable Z)
    (hHm : Measurable[MeasurableSpace.comap Z inferInstance] H)
    (hH : MemLp H 2 P) (hR : MemLp R 2 P)
    (hind : IndepFun R Z P) (hR0 : ∫ ω, R ω ∂P = 0) :
    condVar P (fun ω ↦ H ω + R ω) Z =ᵐ[P] fun _ ↦ Var[R; P] := by
  have hce : P[fun ω ↦ H ω + R ω | sigmaAlg Z] =ᵐ[P] H :=
    condExp_add_of_measurable_of_indepFun hZ hHm (hH.integrable one_le_two)
      (hR.integrable one_le_two) hind hR0
  have hindR2 : IndepFun (fun ω ↦ R ω ^ 2) Z P :=
    hind.comp (measurable_id.pow_const 2) measurable_id
  have hR2_ce := condExp_eq_const_of_indepFun hZ (hR.aestronglyMeasurable.pow 2) hindR2
  change P[fun ω ↦ R ω ^ 2 | sigmaAlg Z] =ᵐ[P] fun _ ↦ ∫ ω, R ω ^ 2 ∂P at hR2_ce
  have hvar : Var[R; P] = ∫ ω, R ω ^ 2 ∂P := by
    rw [variance_eq_sub hR, hR0, zero_pow two_ne_zero, sub_zero]
    rfl
  have hexp : (fun ω ↦ (H ω + R ω - P[fun ω' ↦ H ω' + R ω' | sigmaAlg Z] ω) ^ 2) =ᵐ[P]
      (fun ω ↦ R ω ^ 2) := by
    filter_upwards [hce] with ω hω
    rw [hω]
    ring
  refine (condExp_congr_ae hexp).trans ?_
  filter_upwards [hR2_ce] with ω hω
  rw [hω, hvar]

/-- Conditional covariance of `H₁ + R₁` and `H₂ + R₂` given `Z` when `H₁, H₂` are `σ(Z)`-measurable
and `(R₁, R₂)` is centered and independent of `Z`. -/
lemma condCov_of_measurable_add_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {H₁ H₂ R₁ R₂ : Ω → ℝ} {Z : Ω → β} (hZ : Measurable Z)
    (hH₁m : Measurable[MeasurableSpace.comap Z inferInstance] H₁)
    (hH₂m : Measurable[MeasurableSpace.comap Z inferInstance] H₂)
    (hH₁ : MemLp H₁ 2 P) (hH₂ : MemLp H₂ 2 P)
    (hR₁ : MemLp R₁ 2 P) (hR₂ : MemLp R₂ 2 P)
    (hind : IndepFun (fun ω ↦ (R₁ ω, R₂ ω)) Z P)
    (hR₁0 : ∫ ω, R₁ ω ∂P = 0) (hR₂0 : ∫ ω, R₂ ω ∂P = 0) :
    condCov P (fun ω ↦ H₁ ω + R₁ ω) (fun ω ↦ H₂ ω + R₂ ω) Z =ᵐ[P]
      fun _ ↦ cov[R₁, R₂; P] := by
  have hind₁ : IndepFun R₁ Z P := hind.comp measurable_fst measurable_id
  have hind₂ : IndepFun R₂ Z P := hind.comp measurable_snd measurable_id
  have hce₁ := condExp_add_of_measurable_of_indepFun hZ hH₁m (hH₁.integrable one_le_two)
    (hR₁.integrable one_le_two) hind₁ hR₁0
  have hce₂ := condExp_add_of_measurable_of_indepFun hZ hH₂m (hH₂.integrable one_le_two)
    (hR₂.integrable one_le_two) hind₂ hR₂0
  have hind12 : IndepFun (fun ω ↦ R₁ ω * R₂ ω) Z P :=
    hind.comp (measurable_fst.mul measurable_snd) measurable_id
  have hprod_ce := condExp_eq_const_of_indepFun hZ
    (hR₁.aestronglyMeasurable.mul hR₂.aestronglyMeasurable) hind12
  change P[fun ω ↦ R₁ ω * R₂ ω | sigmaAlg Z] =ᵐ[P] fun _ ↦ ∫ ω, R₁ ω * R₂ ω ∂P at hprod_ce
  have hcov : cov[R₁, R₂; P] = ∫ ω, R₁ ω * R₂ ω ∂P := by
    rw [covariance_eq_sub hR₁ hR₂, hR₁0, zero_mul, sub_zero]
    rfl
  have hexp : (fun ω ↦ (H₁ ω + R₁ ω - P[fun ω' ↦ H₁ ω' + R₁ ω' | sigmaAlg Z] ω) *
      (H₂ ω + R₂ ω - P[fun ω' ↦ H₂ ω' + R₂ ω' | sigmaAlg Z] ω)) =ᵐ[P]
      (fun ω ↦ R₁ ω * R₂ ω) := by
    filter_upwards [hce₁, hce₂] with ω h1 h2
    rw [h1, h2]
    ring
  refine (condExp_congr_ae hexp).trans ?_
  filter_upwards [hprod_ce] with ω hω
  rw [hω, hcov]

/-- Conditional variance of a two-term linear combination `a * X₁ + b * X₂` given `Z`. -/
lemma condVar_linear_comb {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} {Z : Ω → β} (a b : ℝ)
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) :
    condVar P (fun ω ↦ a * X₁ ω + b * X₂ ω) Z =ᵐ[P]
      fun ω ↦ a ^ 2 * condVar P X₁ Z ω + 2 * a * b * condCov P X₁ X₂ Z ω +
        b ^ 2 * condVar P X₂ Z ω := by
  have hce1 : P[fun ω ↦ a * X₁ ω | sigmaAlg Z] =ᵐ[P] fun ω ↦ a * P[X₁ | sigmaAlg Z] ω :=
    condExp_smul a X₁ (sigmaAlg Z)
  have hce2 : P[fun ω ↦ b * X₂ ω | sigmaAlg Z] =ᵐ[P] fun ω ↦ b * P[X₂ | sigmaAlg Z] ω :=
    condExp_smul b X₂ (sigmaAlg Z)
  have hce : P[fun ω ↦ a * X₁ ω + b * X₂ ω | sigmaAlg Z] =ᵐ[P]
      fun ω ↦ a * P[X₁ | sigmaAlg Z] ω + b * P[X₂ | sigmaAlg Z] ω := by
    have hadd := condExp_add (hX₁.integrable one_le_two |>.const_mul a)
      (hX₂.integrable one_le_two |>.const_mul b) (sigmaAlg Z)
    filter_upwards [hadd, hce1, hce2] with ω ha h1 h2
    change P[(fun ω' ↦ a * X₁ ω') + (fun ω' ↦ b * X₂ ω') | sigmaAlg Z] ω = _
    rw [ha, Pi.add_apply, h1, h2]
  let D₁ : Ω → ℝ := fun ω ↦ X₁ ω - P[X₁ | sigmaAlg Z] ω
  let D₂ : Ω → ℝ := fun ω ↦ X₂ ω - P[X₂ | sigmaAlg Z] ω
  have hD₁ : MemLp D₁ 2 P := hX₁.sub (hX₁.condExp one_le_two)
  have hD₂ : MemLp D₂ 2 P := hX₂.sub (hX₂.condExp one_le_two)
  have hexp : (fun ω ↦ (a * X₁ ω + b * X₂ ω -
      P[fun ω' ↦ a * X₁ ω' + b * X₂ ω' | sigmaAlg Z] ω) ^ 2) =ᵐ[P]
      (fun ω ↦ a ^ 2 * D₁ ω ^ 2 + (2 * a * b) * (D₁ ω * D₂ ω) + b ^ 2 * D₂ ω ^ 2) := by
    filter_upwards [hce] with ω hω
    simp only [D₁, D₂]
    rw [hω]
    ring
  have h1 : Integrable (fun ω ↦ a ^ 2 * D₁ ω ^ 2) P := hD₁.integrable_sq.const_mul _
  have h2 : Integrable (fun ω ↦ (2 * a * b) * (D₁ ω * D₂ ω)) P :=
    (hD₁.integrable_mul hD₂).const_mul _
  have h3 : Integrable (fun ω ↦ b ^ 2 * D₂ ω ^ 2) P := hD₂.integrable_sq.const_mul _
  refine (condExp_congr_ae hexp).trans ?_
  have ha1 := condExp_add (h1.add h2) h3 (sigmaAlg Z)
  have ha2 := condExp_add h1 h2 (sigmaAlg Z)
  have hm1 := condExp_smul (m₀ := ‹MeasurableSpace Ω›) (μ := P)
    (a ^ 2) (fun ω ↦ D₁ ω ^ 2) (sigmaAlg Z)
  have hm2 := condExp_smul (m₀ := ‹MeasurableSpace Ω›) (μ := P)
    (2 * a * b) (fun ω ↦ D₁ ω * D₂ ω) (sigmaAlg Z)
  have hm3 := condExp_smul (m₀ := ‹MeasurableSpace Ω›) (μ := P)
    (b ^ 2) (fun ω ↦ D₂ ω ^ 2) (sigmaAlg Z)
  filter_upwards [ha1, ha2, hm1, hm2, hm3] with ω sa1 sa2 sm1 sm2 sm3
  change P[(fun ω' ↦ a ^ 2 * D₁ ω' ^ 2 + 2 * a * b * (D₁ ω' * D₂ ω') + b ^ 2 * D₂ ω' ^ 2) |
      sigmaAlg Z] ω =
    a ^ 2 * condVar P X₁ Z ω + 2 * a * b * condCov P X₁ X₂ Z ω + b ^ 2 * condVar P X₂ Z ω
  have s1 : P[(fun ω' ↦ a ^ 2 * D₁ ω' ^ 2 + 2 * a * b * (D₁ ω' * D₂ ω') + b ^ 2 * D₂ ω' ^ 2) |
      sigmaAlg Z] ω =
      P[(fun ω' ↦ a ^ 2 * D₁ ω' ^ 2 + 2 * a * b * (D₁ ω' * D₂ ω')) | sigmaAlg Z] ω +
      P[(fun ω' ↦ b ^ 2 * D₂ ω' ^ 2) | sigmaAlg Z] ω := sa1
  have s2 : P[(fun ω' ↦ a ^ 2 * D₁ ω' ^ 2 + 2 * a * b * (D₁ ω' * D₂ ω')) | sigmaAlg Z] ω =
      P[(fun ω' ↦ a ^ 2 * D₁ ω' ^ 2) | sigmaAlg Z] ω +
      P[(fun ω' ↦ 2 * a * b * (D₁ ω' * D₂ ω')) | sigmaAlg Z] ω := sa2
  have t1 : P[(fun ω' ↦ a ^ 2 * D₁ ω' ^ 2) | sigmaAlg Z] ω =
      a ^ 2 * P[(fun ω' ↦ D₁ ω' ^ 2) | sigmaAlg Z] ω := sm1
  have t2 : P[(fun ω' ↦ 2 * a * b * (D₁ ω' * D₂ ω')) | sigmaAlg Z] ω =
      2 * a * b * P[(fun ω' ↦ D₁ ω' * D₂ ω') | sigmaAlg Z] ω := sm2
  have t3 : P[(fun ω' ↦ b ^ 2 * D₂ ω' ^ 2) | sigmaAlg Z] ω =
      b ^ 2 * P[(fun ω' ↦ D₂ ω' ^ 2) | sigmaAlg Z] ω := sm3
  rw [s1, s2, t1, t2, t3]
  rfl

/-- Regular conditional distribution of `φ (Z ω) + R ω` given `Z` when `R ~ N(0, v)` is
independent of `Z`. -/
lemma condDistrib_add_of_measurable_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → β} (hZ : Measurable Z) {φ : β → ℝ} (hφ : Measurable φ)
    {R : Ω → ℝ} {v : ℝ≥0} (hR : HasLaw R (gaussianReal 0 v) P) (hind : IndepFun R Z P) :
    condDistrib (fun ω ↦ φ (Z ω) + R ω) Z P =ᵐ[P.map Z] fun z ↦ gaussianReal (φ z) v := by
  let κ : Kernel β ℝ :=
    { toFun := fun z ↦ gaussianReal (φ z) v
      measurable' := measurable_gaussianReal.comp (hφ.prodMk measurable_const) }
  have hfk : IsFiniteKernel κ :=
    ⟨⟨1, ENNReal.one_lt_top, fun z ↦ by
      change gaussianReal (φ z) v Set.univ ≤ 1
      rw [measure_univ]⟩⟩
  have hjoint : P.map (fun ω ↦ (Z ω, R ω)) = (P.map Z).prod (gaussianReal 0 v) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable).mp hind.symm
    simpa only [hR.map_eq] using h
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := κ) hZ.aemeasurable
    (by fun_prop : AEMeasurable (fun ω ↦ φ (Z ω) + R ω) P) ?_
  let g : β × ℝ → β × ℝ := fun p ↦ (p.1, φ p.1 + p.2)
  have hg : Measurable g :=
    measurable_fst.prodMk ((hφ.comp measurable_fst).add measurable_snd)
  have hcomp : P.map (fun ω ↦ (Z ω, φ (Z ω) + R ω)) =
      ((P.map Z).prod (gaussianReal 0 v)).map g := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (hZ.aemeasurable.prodMk hR.aemeasurable)]
    rfl
  rw [hcomp]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hg hs,
    Measure.prod_apply (hs.preimage hg)]
  congr 1 with z
  have hmap_add : (gaussianReal 0 v).map (fun r ↦ φ z + r) = gaussianReal (φ z) v := by
    have h := gaussianReal_map_add_const (φ z) (μ := 0) (v := v)
    rw [zero_add] at h
    have hfn : (fun r ↦ φ z + r) = (fun r ↦ r + φ z) := funext fun r ↦ add_comm (φ z) r
    rw [hfn, h]
  have hpre : Prod.mk z ⁻¹' (g ⁻¹' s) = (fun r ↦ φ z + r) ⁻¹' (Prod.mk z ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply (measurable_const_add (φ z)) (measurable_prodMk_left hs), hmap_add]
  rfl

end ConditionalMoments

/-! ### 2. Multivariate Gaussian Law Characterization & Lemma 1 (`lem:conditional-many`) -/

section MultivariateGaussianConditioning

/-- Any measurable random vector `X : Ω → EuclideanSpace ℝ ι` with `HasGaussianLaw X P` has law
`multivariateGaussian m S`, where `m i = ∫ ω, X ω i ∂P` and `S i j = cov[X · i, X · j; P]`,
with `S` positive semidefinite. -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hXm : Measurable X) (hX : HasGaussianLaw X P) :
    HasLaw X
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ ∫ ω, X ω i ∂P)
        (Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P])) P ∧
      (Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]).PosSemidef := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsGaussian (P.map X) := hX.isGaussian_map
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ∫ ω, X ω i ∂P
  let S : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]
  have hmem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (P.map X) :=
    (IsGaussian.hasGaussianLaw_id (μ := P.map X)).memLp_two
  have hS_eq : covMatrix (P.map X) = S := by
    ext i j
    rw [covMatrix_apply, covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) hXm.aemeasurable]
    rfl
  have hm_eq : ∫ z, z ∂(P.map X) = m := by
    ext i
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ z, z ∂(P.map X)) = m i
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
        (IsGaussian.hasGaussianLaw_id (μ := P.map X)).integrable,
      integral_map hXm.aemeasurable (by fun_prop)]
    rfl
  have hS : S.PosSemidef := hS_eq ▸ TauCeti.posSemidef_covMatrix (P.map X) hmem
  have hmap : P.map X = multivariateGaussian m S := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [hm_eq, integral_id_multivariateGaussian]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext fun x y ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_multivariateGaussian hS,
        TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmem, hS_eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, mul_comm]
      rfl
  exact ⟨⟨hXm.aemeasurable, hmap⟩, hS⟩

/-- For a positive-semidefinite block matrix `S`, invertibility (`IsUnit`) of the lower-right
block `S.submatrix Sum.inr Sum.inr` is equivalent to positive definiteness. -/
lemma posDef_submatrix_inr_iff_isUnit {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    (S.submatrix Sum.inr Sum.inr).PosDef ↔ IsUnit (S.submatrix Sum.inr Sum.inr) :=
  (hS.submatrix Sum.inr).posDef_iff_isUnit

/-- **Lemma 1 (`lem:conditional-many`, eq. `eq:conditional-many`)**:
Given `n₁ ≥ 1`, `n₂ ≥ 1`, and a partitioned multivariate Gaussian vector `z = (z₁, z₂)` on
`EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)` with mean `μ = (μ₁, μ₂)` and positive-semidefinite
covariance `S = [S₁₁, S₁₂; S₂₁, S₂₂]` such that `S₂₂` is invertible (`IsUnit S₂₂`), the regular
conditional distribution of `z₁` given `z₂` is multivariate Gaussian with mean
`μ₁ + S₁₂ S₂₂⁻¹ (z₂ - μ₂)` and covariance `S₁₁ - S₁₂ S₂₂⁻¹ S₂₁`. -/
theorem lemma_conditional_many
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n₁ n₂ : ℕ} (_hn₁ : 1 ≤ n₁) (_hn₂ : 1 ≤ n₂)
    {z : Ω → EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)} (_hzm : Measurable z)
    {μ : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)}
    {S : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    (hz : HasLaw z (multivariateGaussian μ S) P) (hS : S.PosSemidef)
    (hS₂₂ : IsUnit (S.submatrix Sum.inr Sum.inr)) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (z ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (z ω)).2)]
      fun z₂ ↦ multivariateGaussian
        ((EuclideanSpace.sumEquivProd μ).1 +
          (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (z₂ - (EuclideanSpace.sumEquivProd μ).2))
        (S.submatrix Sum.inl Sum.inl -
          S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
            S.submatrix Sum.inr Sum.inl) := by
  have : IsProbabilityMeasure P := hz.isProbabilityMeasure
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian z μ hz hS
  have hpd : (S.submatrix Sum.inr Sum.inr).PosDef :=
    (posDef_submatrix_inr_iff_isUnit hS).mpr hS₂₂
  filter_upwards [hcd] with z₂ hz₂
  rw [hz₂, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef μ hpd z₂,
    Matrix.gaussianCondCov_of_posDef hpd]

/-- **Lemma 1 (`lem:conditional-many`, `Fin (n₁ + n₂)` partition variant)**:
Formulation on `EuclideanSpace ℝ (Fin (n₁ + n₂))` split via `finSumFinEquiv`. -/
theorem lemma_conditional_many_finAdd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {z : Ω → EuclideanSpace ℝ (Fin (n₁ + n₂))} (hzm : Measurable z)
    {μ : EuclideanSpace ℝ (Fin (n₁ + n₂))}
    {S : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ}
    (hz : HasLaw z (multivariateGaussian μ S) P) (hS : S.PosSemidef)
    (hS₂₂ : IsUnit (S.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr))) :
    let e := finSumFinEquiv (m := n₁) (n := n₂)
    let z₁ : Ω → EuclideanSpace ℝ (Fin n₁) := fun ω ↦ WithLp.toLp 2 fun i ↦ z ω (e (Sum.inl i))
    let z₂ : Ω → EuclideanSpace ℝ (Fin n₂) := fun ω ↦ WithLp.toLp 2 fun j ↦ z ω (e (Sum.inr j))
    let μ₁ : EuclideanSpace ℝ (Fin n₁) := WithLp.toLp 2 fun i ↦ μ (e (Sum.inl i))
    let μ₂ : EuclideanSpace ℝ (Fin n₂) := WithLp.toLp 2 fun j ↦ μ (e (Sum.inr j))
    let S₁₁ := S.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let S₁₂ := S.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let S₂₁ := S.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
    let S₂₂ := S.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    condDistrib z₁ z₂ P =ᵐ[P.map z₂] fun x₂ ↦
      multivariateGaussian (μ₁ + (S₁₂ * S₂₂⁻¹).toEuclideanLin (x₂ - μ₂))
        (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁) := by
  intro e z₁ z₂ μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂
  let z' : Ω → EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) := fun ω ↦ WithLp.toLp 2 fun u ↦ z ω (e u)
  let μ' : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) := WithLp.toLp 2 fun u ↦ μ (e u)
  let S' : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ := S.submatrix e e
  have hz'm : Measurable z' :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
  have hz' : HasLaw z' (multivariateGaussian μ' S') P :=
    ⟨hz'm.aemeasurable, by
      have hmap := map_comp_multivariateGaussian μ hS e
      rw [← hz.map_eq, Measure.map_map (by fun_prop) hzm] at hmap
      exact hmap⟩
  have hS' : S'.PosSemidef := hS.submatrix e
  have hz₁_eq : z₁ = fun ω ↦ (EuclideanSpace.sumEquivProd (z' ω)).1 := rfl
  have hz₂_eq : z₂ = fun ω ↦ (EuclideanSpace.sumEquivProd (z' ω)).2 := rfl
  have hS11 : S'.submatrix Sum.inl Sum.inl = S₁₁ := rfl
  have hS12 : S'.submatrix Sum.inl Sum.inr = S₁₂ := rfl
  have hS21 : S'.submatrix Sum.inr Sum.inl = S₂₁ := rfl
  have hS22 : S'.submatrix Sum.inr Sum.inr = S₂₂ := rfl
  have hμ1 : (EuclideanSpace.sumEquivProd μ').1 = μ₁ := rfl
  have hμ2 : (EuclideanSpace.sumEquivProd μ').2 = μ₂ := rfl
  rw [hz₁_eq, hz₂_eq, ← hS11, ← hS12, ← hS21, ← hS22, ← hμ1, ← hμ2]
  exact lemma_conditional_many hn₁ hn₂ hz'm hz' hS' hS₂₂

section BlockMoments

variable {Ω ι κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private noncomputable def blockRegMat (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix ι κ ℝ :=
  S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse

private noncomputable def blockResVec (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.sumEquivProd x).1 - (EuclideanSpace.sumEquivProd m).1 -
    (blockRegMat S).toEuclideanLin
      ((EuclideanSpace.sumEquivProd x).2 - (EuclideanSpace.sumEquivProd m).2)

omit [DecidableEq ι] in
private lemma continuous_blockResVec (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    Continuous (blockResVec m S) := by
  unfold blockResVec
  continuity

private lemma hasLaw_blockResVec {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ blockResVec m S (Z ω)) (multivariateGaussian 0 S.gaussianCondCov) P := by
  let A := blockRegMat S
  let M : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols (1 : Matrix ι ι ℝ) (-A)
  have hres_eq : ∀ x : EuclideanSpace ℝ (ι ⊕ κ),
      blockResVec m S x = M.toEuclideanLin x + (-M.toEuclideanLin m) := fun x ↦ by
    ext i
    have hmul : ∀ y : EuclideanSpace ℝ (ι ⊕ κ), (M.toEuclideanLin y).ofLp = M.mulVec y.ofLp :=
      fun y ↦ by simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M y
    have hmulA : ∀ v : EuclideanSpace ℝ κ, (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp :=
      fun v ↦ by simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
    change (EuclideanSpace.sumEquivProd x).1.ofLp i - (EuclideanSpace.sumEquivProd m).1.ofLp i -
        (A.toEuclideanLin ((EuclideanSpace.sumEquivProd x).2 -
          (EuclideanSpace.sumEquivProd m).2)).ofLp i =
      (M.toEuclideanLin x).ofLp i + (-(M.toEuclideanLin m).ofLp i)
    rw [hmul x, hmul m, map_sub, WithLp.ofLp_sub, hmulA, hmulA]
    simp only [M, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.sub_apply]
    change x.ofLp (Sum.inl i) - m.ofLp (Sum.inl i) -
        ((A.mulVec fun k ↦ x.ofLp (Sum.inr k)) i - (A.mulVec fun k ↦ m.ofLp (Sum.inr k)) i) =
      (x.ofLp (Sum.inl i) + -(A.mulVec fun k ↦ x.ofLp (Sum.inr k)) i) +
        -(m.ofLp (Sum.inl i) + -(A.mulVec fun k ↦ m.ofLp (Sum.inr k)) i)
    ring
  have hcov : M * S * M.transpose = S.gaussianCondCov := by
    let S₁₁ := S.submatrix Sum.inl Sum.inl
    let S₁₂ := S.submatrix Sum.inl Sum.inr
    let S₂₁ := S.submatrix Sum.inr Sum.inl
    let S₂₂ := S.submatrix Sum.inr Sum.inr
    have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by ext (a | a) (b | b) <;> rfl
    have hAS₂₂ : A * S₂₂ = S₁₂ := by
      simpa only [A, blockRegMat, Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix]
        using hS.toBlocks₁₂_mul_covariancePseudoInverse_mul
    calc
      M * S * M.transpose =
          Matrix.fromCols 1 (-A) * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
            (Matrix.fromCols 1 (-A)).transpose := by rw [← hblocks]
      _ = (S₁₁ - A * S₂₁) * 1 + (S₁₂ - A * S₂₂) * (-A).transpose := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
      _ = S₁₁ - A * S₂₁ := by rw [hAS₂₂, sub_self]; simp
      _ = S.gaussianCondCov := by
          simp [Matrix.gaussianCondCov_def, S₁₁, S₂₁, A, blockRegMat]
  have haff := HasLaw.comp
    ⟨by fun_prop, map_affine_multivariateGaussian m hS M (-M.toEuclideanLin m)⟩ hZ
  rw [add_neg_cancel, hcov] at haff
  exact haff.congr (ae_of_all P fun ω ↦ hres_eq (Z ω))

private lemma indepFun_blockResVec {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) :
    IndepFun (fun ω ↦ blockResVec m S (Z ω))
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P :=
  hZ.indepFun_gaussianResidual

private lemma eval_hasLaw_of_hasLaw_multivariateGaussian
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m C) P) (hC : C.PosSemidef) (i : ι) :
    HasLaw (fun ω ↦ X ω i) (gaussianReal (m i) (C i i).toNNReal) P :=
  (measurePreserving_eval_multivariateGaussian (μ := m) hC (i := i)).hasLaw.comp hX

private lemma cov_eval_of_hasLaw_multivariateGaussian
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m C) P) (hC : C.PosSemidef) (i j : ι) :
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = C i j := by
  rw [← covariance_eval_multivariateGaussian (μ := m) hC i j]
  exact hX.covariance_fun_comp
    (EuclideanSpace.proj i).continuous.aemeasurable
    (EuclideanSpace.proj j).continuous.aemeasurable

private noncomputable def condMeanCLM (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (i : ι) :
    EuclideanSpace ℝ κ →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (blockRegMat S).toEuclideanLin.toContinuousLinearMap

omit [DecidableEq ι] in
private lemma gaussianCondMean_apply_eq (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (i : ι) (x₂ : EuclideanSpace ℝ κ) :
    (m.gaussianCondMean S x₂) i =
      ((EuclideanSpace.sumEquivProd m).1 i - condMeanCLM S i (EuclideanSpace.sumEquivProd m).2) +
        condMeanCLM S i x₂ := by
  rw [EuclideanSpace.gaussianCondMean_def]
  change (EuclideanSpace.sumEquivProd m).1 i +
      ((S.submatrix Sum.inl Sum.inr *
        (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
        (x₂ - (EuclideanSpace.sumEquivProd m).2)) i = _
  rw [map_sub]
  simp only [condMeanCLM, blockRegMat, ContinuousLinearMap.coe_comp,
    LinearMap.coe_toContinuousLinearMap', EuclideanSpace.coe_proj, Function.comp_apply,
    PiLp.sub_apply]
  abel

omit [DecidableEq ι] in
private lemma measurable_gaussianCondMean_apply (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (i : ι) :
    Measurable fun x₂ : EuclideanSpace ℝ κ ↦ (m.gaussianCondMean S x₂) i := by
  rw [funext (gaussianCondMean_apply_eq m S i)]
  exact measurable_const.add (condMeanCLM S i).continuous.measurable

omit [DecidableEq ι] in
private lemma fst_eq_gaussianCondMean_add_blockResVec (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (EuclideanSpace.sumEquivProd x).1 =
      m.gaussianCondMean S (EuclideanSpace.sumEquivProd x).2 + blockResVec m S x := by
  rw [EuclideanSpace.gaussianCondMean_def]
  dsimp only [blockResVec, blockRegMat]
  abel

omit [DecidableEq ι] [DecidableEq κ] in
private lemma condExp_fst_opaque {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {Z₂ : Ω → EuclideanSpace ℝ κ}
    (hZ₂m : Measurable Z₂) (hZ₂_law : HasGaussianLaw Z₂ P)
    (φ : EuclideanSpace ℝ κ → ℝ) (c : ℝ) (L : EuclideanSpace ℝ κ →L[ℝ] ℝ)
    (hφ : φ = fun x₂ ↦ c + L x₂)
    (R : Ω → ℝ) {v : ℝ≥0} (hR_law : HasLaw R (gaussianReal 0 v) P)
    (hind : IndepFun R Z₂ P) (i : ι)
    (hsplit : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i) = fun ω ↦ φ (Z₂ ω) + R ω) :
    P[fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i |
        MeasurableSpace.comap Z₂ inferInstance] =ᵐ[P]
      fun ω ↦ φ (Z₂ ω) := by
  have hφm : Measurable φ := hφ ▸ measurable_const.add L.continuous.measurable
  have hHm : Measurable[MeasurableSpace.comap Z₂ inferInstance] (fun ω ↦ φ (Z₂ ω)) :=
    hφm.comp (comap_measurable Z₂)
  have hH_lp : MemLp (fun ω ↦ φ (Z₂ ω)) 2 P := by
    rw [show (fun ω ↦ φ (Z₂ ω)) = fun ω ↦ c + L (Z₂ ω) from funext fun ω ↦ congrFun hφ (Z₂ ω)]
    exact (memLp_const c).add (hZ₂_law.map_fun L).memLp_two
  have hR_lp : MemLp R 2 P := hR_law.hasGaussianLaw.memLp_two
  have hR0 : ∫ ω, R ω ∂P = 0 := by rw [hR_law.integral_eq, integral_id_gaussianReal]
  rw [hsplit]
  exact condExp_add_of_measurable_of_indepFun hZ₂m hHm (hH_lp.integrable one_le_two)
    (hR_lp.integrable one_le_two) hind hR0

/-- Conditional expectation of each coordinate of the first block of a jointly Gaussian vector
given the second block (valid for arbitrary positive-semidefinite joint covariances via the
Moore–Penrose pseudoinverse). -/
theorem condExp_fst_of_hasLaw_multivariateGaussian
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} (_hZm : Measurable Z)
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) (i : ι) :
    P[fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i |
        MeasurableSpace.comap (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) inferInstance] =ᵐ[P]
      fun ω ↦ (m.gaussianCondMean S (EuclideanSpace.sumEquivProd (Z ω)).2) i := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ₂_law : HasGaussianLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P :=
    hZ.hasGaussianLaw.map_fun
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).toContinuousLinearMap)
  have hRi_law : HasLaw (fun ω ↦ blockResVec m S (Z ω) i)
      (gaussianReal 0 (S.gaussianCondCov i i).toNNReal) P := by
    simpa only [PiLp.zero_apply] using
      eval_hasLaw_of_hasLaw_multivariateGaussian (hasLaw_blockResVec hZ hS) hS.gaussianCondCov i
  have hind : IndepFun (fun ω ↦ blockResVec m S (Z ω) i)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P :=
    (indepFun_blockResVec hZ).comp (EuclideanSpace.proj i).continuous.measurable measurable_id
  have hsplit : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i) =
      fun ω ↦ (m.gaussianCondMean S (EuclideanSpace.sumEquivProd (Z ω)).2) i +
        blockResVec m S (Z ω) i :=
    funext fun ω ↦ by rw [fst_eq_gaussianCondMean_add_blockResVec m S (Z ω)]; rfl
  exact condExp_fst_opaque (by fun_prop) hZ₂_law
    (fun x₂ ↦ (m.gaussianCondMean S x₂) i)
    ((EuclideanSpace.sumEquivProd m).1 i - condMeanCLM S i (EuclideanSpace.sumEquivProd m).2)
    (condMeanCLM S i) (funext (gaussianCondMean_apply_eq m S i))
    (fun ω ↦ blockResVec m S (Z ω) i) hRi_law hind i hsplit

omit [DecidableEq ι] [DecidableEq κ] in
private lemma condCov_fst_opaque {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {Z₂ : Ω → EuclideanSpace ℝ κ}
    (hZ₂m : Measurable Z₂) (hZ₂_law : HasGaussianLaw Z₂ P)
    (φ : ι → EuclideanSpace ℝ κ → ℝ) (c : ι → ℝ) (L : ι → EuclideanSpace ℝ κ →L[ℝ] ℝ)
    (hφ : ∀ u, φ u = fun x₂ ↦ c u + L u x₂)
    (R : ι → Ω → ℝ) (v : ι → ℝ≥0) (hR_law : ∀ u, HasLaw (R u) (gaussianReal 0 (v u)) P)
    (i j : ι) (hind : IndepFun (fun ω ↦ (R i ω, R j ω)) Z₂ P)
    (hsplit : ∀ u, (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 u) =
      fun ω ↦ φ u (Z₂ ω) + R u ω) :
    condCov P (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 j) Z₂ =ᵐ[P]
      fun _ ↦ cov[R i, R j; P] := by
  have hφm : ∀ u, Measurable (φ u) := fun u ↦
    hφ u ▸ measurable_const.add (L u).continuous.measurable
  have hHm : ∀ u, Measurable[MeasurableSpace.comap Z₂ inferInstance] (fun ω ↦ φ u (Z₂ ω)) :=
    fun u ↦ (hφm u).comp (comap_measurable Z₂)
  have hH_lp : ∀ u, MemLp (fun ω ↦ φ u (Z₂ ω)) 2 P := fun u ↦ by
    rw [show (fun ω ↦ φ u (Z₂ ω)) = fun ω ↦ c u + L u (Z₂ ω) from
      funext fun ω ↦ congrFun (hφ u) (Z₂ ω)]
    exact (memLp_const (c u)).add (hZ₂_law.map_fun (L u)).memLp_two
  have hR_lp : ∀ u, MemLp (R u) 2 P := fun u ↦ (hR_law u).hasGaussianLaw.memLp_two
  have hR0 : ∀ u, ∫ ω, R u ω ∂P = 0 := fun u ↦ by
    rw [(hR_law u).integral_eq, integral_id_gaussianReal]
  rw [hsplit i, hsplit j]
  exact condCov_of_measurable_add_of_indepFun hZ₂m (hHm i) (hHm j) (hH_lp i) (hH_lp j)
    (hR_lp i) (hR_lp j) hind (hR0 i) (hR0 j)

/-- Conditional covariance between two coordinates of the first block of a jointly Gaussian vector
given the second block equals the generalized Schur complement entry `(S.gaussianCondCov) i j`. -/
theorem condCov_fst_of_hasLaw_multivariateGaussian
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} (_hZm : Measurable Z)
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) (i j : ι) :
    condCov P (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 j)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) =ᵐ[P]
      fun _ ↦ S.gaussianCondCov i j := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ₂_law : HasGaussianLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P :=
    hZ.hasGaussianLaw.map_fun
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).toContinuousLinearMap)
  have hR_law := hasLaw_blockResVec hZ hS
  have hRu_law : ∀ u, HasLaw (fun ω ↦ blockResVec m S (Z ω) u)
      (gaussianReal 0 (S.gaussianCondCov u u).toNNReal) P := fun u ↦ by
    simpa only [PiLp.zero_apply] using
      eval_hasLaw_of_hasLaw_multivariateGaussian hR_law hS.gaussianCondCov u
  have hind : IndepFun (fun ω ↦ (blockResVec m S (Z ω) i, blockResVec m S (Z ω) j))
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P :=
    (indepFun_blockResVec hZ).comp
      ((EuclideanSpace.proj i).continuous.prodMk (EuclideanSpace.proj j).continuous).measurable
      measurable_id
  have hcov : cov[fun ω ↦ blockResVec m S (Z ω) i, fun ω ↦ blockResVec m S (Z ω) j; P] =
      S.gaussianCondCov i j :=
    cov_eval_of_hasLaw_multivariateGaussian hR_law hS.gaussianCondCov i j
  have hsplit : ∀ u, (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 u) =
      fun ω ↦ (m.gaussianCondMean S (EuclideanSpace.sumEquivProd (Z ω)).2) u +
        blockResVec m S (Z ω) u := fun u ↦
    funext fun ω ↦ by rw [fst_eq_gaussianCondMean_add_blockResVec m S (Z ω)]; rfl
  have hcc := condCov_fst_opaque (by fun_prop) hZ₂_law
    (fun u x₂ ↦ (m.gaussianCondMean S x₂) u)
    (fun u ↦
      (EuclideanSpace.sumEquivProd m).1 u - condMeanCLM S u (EuclideanSpace.sumEquivProd m).2)
    (condMeanCLM S) (fun u ↦ funext (gaussianCondMean_apply_eq m S u))
    (fun u ω ↦ blockResVec m S (Z ω) u) (fun u ↦ (S.gaussianCondCov u u).toNNReal)
    hRu_law i j hind hsplit
  filter_upwards [hcc] with ω hω
  rw [hω, hcov]

/-- Conditional variance of each coordinate of the first block of a jointly Gaussian vector given
the second block equals the diagonal generalized Schur complement entry `S.gaussianCondCov i i`. -/
theorem condVar_fst_of_hasLaw_multivariateGaussian
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} (hZm : Measurable Z)
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) (i : ι) :
    condVar P (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) =ᵐ[P]
      fun _ ↦ S.gaussianCondCov i i := by
  rw [condVar_eq_condCov_self]
  exact condCov_fst_of_hasLaw_multivariateGaussian hZm hZ hS i i

omit [Fintype κ] [DecidableEq κ] in
private lemma condDistrib_scalar_opaque {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Unit ⊕ κ)} {Z₂ : Ω → EuclideanSpace ℝ κ}
    (hZ₂m : Measurable Z₂) (φ : EuclideanSpace ℝ κ → ℝ) (hφm : Measurable φ)
    (R : Ω → ℝ) {v : ℝ≥0} (hR_law : HasLaw R (gaussianReal 0 v) P) (hind : IndepFun R Z₂ P)
    (hsplit : (fun ω ↦ Z ω (Sum.inl ())) = fun ω ↦ φ (Z₂ ω) + R ω) :
    condDistrib (fun ω ↦ Z ω (Sum.inl ())) Z₂ P =ᵐ[P.map Z₂]
      fun z₂ ↦ gaussianReal (φ z₂) v := by
  rw [hsplit]
  exact condDistrib_add_of_measurable_of_indepFun hZ₂m hφm hR_law hind

/-- Scalar conditional Gaussian distribution when the target block is 1-dimensional (`Unit`). -/
theorem condDistrib_scalar_of_hasLaw_multivariateGaussian
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ (Unit ⊕ κ)}
    (_hZm : Measurable Z) {m : EuclideanSpace ℝ (Unit ⊕ κ)}
    {S : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) :
    condDistrib (fun ω ↦ Z ω (Sum.inl ()))
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)]
      fun z₂ ↦ gaussianReal ((m.gaussianCondMean S z₂) ())
        (S.gaussianCondCov () ()).toNNReal := by
  have hR_law : HasLaw (fun ω ↦ blockResVec m S (Z ω) ())
      (gaussianReal 0 (S.gaussianCondCov () ()).toNNReal) P := by
    simpa only [PiLp.zero_apply] using
      eval_hasLaw_of_hasLaw_multivariateGaussian (hasLaw_blockResVec hZ hS) hS.gaussianCondCov ()
  have hind : IndepFun (fun ω ↦ blockResVec m S (Z ω) ())
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P :=
    (indepFun_blockResVec hZ).comp (EuclideanSpace.proj ()).continuous.measurable measurable_id
  have hsplit : (fun ω ↦ Z ω (Sum.inl ())) =
      fun ω ↦ (m.gaussianCondMean S (EuclideanSpace.sumEquivProd (Z ω)).2) () +
        blockResVec m S (Z ω) () :=
    funext fun ω ↦ by
      change (EuclideanSpace.sumEquivProd (Z ω)).1 () = _
      rw [fst_eq_gaussianCondMean_add_blockResVec m S (Z ω)]
      rfl
  exact condDistrib_scalar_opaque (by fun_prop)
    (fun z₂ ↦ (m.gaussianCondMean S z₂) ()) (measurable_gaussianCondMean_apply m S ())
    (fun ω ↦ blockResVec m S (Z ω) ()) hR_law hind hsplit

end BlockMoments

end MultivariateGaussianConditioning

/-! ### 3. Generalized Schur Complement & Conditional Independence for Gaussian Triples -/

section TripleCondIndep

variable {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Generalized Schur complement characterization of conditional independence for a jointly Gaussian
triple `(Z₁, Z₂, Z₃)`: `Z₁` and `Z₂` are conditionally independent given `Z₃` if and only if
`S₁₂ = S₁₃ * S₃₃⁺ * S₃₂` (including when `S₃₃` is singular). -/
theorem condIndepFun_triple_of_hasLaw_multivariateGaussian_iff
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → EuclideanSpace ℝ (ι₁ ⊕ ι₂ ⊕ ι₃)}
    (hZm : Measurable Z)
    {m : EuclideanSpace ℝ (ι₁ ⊕ ι₂ ⊕ ι₃)} {S : Matrix (ι₁ ⊕ ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef) :
    let Z₁ : Ω → EuclideanSpace ℝ ι₁ := fun ω ↦ WithLp.toLp 2 fun i ↦ Z ω (Sum.inl i)
    let Z₂ : Ω → EuclideanSpace ℝ ι₂ := fun ω ↦ WithLp.toLp 2 fun j ↦ Z ω (Sum.inr (Sum.inl j))
    let Z₃ : Ω → EuclideanSpace ℝ ι₃ := fun ω ↦ WithLp.toLp 2 fun k ↦ Z ω (Sum.inr (Sum.inr k))
    have hZ₃m : Measurable Z₃ :=
      (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
    Z₁ ⟂ᵢ[Z₃, hZ₃m; P] Z₂ ↔
      S.submatrix Sum.inl (Sum.inr ∘ Sum.inl) =
        S.submatrix Sum.inl (Sum.inr ∘ Sum.inr) *
          (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)).covariancePseudoInverse *
          S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) := by
  intro Z₁ Z₂ Z₃ hZ₃m
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let e : (ι₁ ⊕ ι₂) ⊕ ι₃ ≃ ι₁ ⊕ ι₂ ⊕ ι₃ := Equiv.sumAssoc ι₁ ι₂ ι₃
  let Z' : Ω → EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃) := fun ω ↦ WithLp.toLp 2 fun u ↦ Z ω (e u)
  let m' : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃) := WithLp.toLp 2 fun u ↦ m (e u)
  let S' : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ := S.submatrix e e
  have hZ'm : Measurable Z' :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
  have hZ' : HasLaw Z' (multivariateGaussian m' S') P :=
    ⟨hZ'm.aemeasurable, by
      have hmap := map_comp_multivariateGaussian m hS e
      rw [← hZ.map_eq, Measure.map_map (by fun_prop) hZm] at hmap
      exact hmap⟩
  have hS' : S'.PosSemidef := hS.submatrix e
  let R : Ω → EuclideanSpace ℝ (ι₁ ⊕ ι₂) := fun ω ↦ blockResVec m' S' (Z' ω)
  have hRm : Measurable R := (continuous_blockResVec m' S').measurable.comp hZ'm
  have hR_law : HasLaw R (multivariateGaussian 0 S'.gaussianCondCov) P :=
    hasLaw_blockResVec hZ' hS'
  have hRZ₃_indep : IndepFun R Z₃ P := by
    change IndepFun (fun ω ↦ blockResVec m' S' (Z' ω))
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z' ω)).2) P
    exact hZ'.indepFun_gaussianResidual
  let R₁ : Ω → EuclideanSpace ℝ ι₁ := fun ω ↦ (EuclideanSpace.sumEquivProd (R ω)).1
  let R₂ : Ω → EuclideanSpace ℝ ι₂ := fun ω ↦ (EuclideanSpace.sumEquivProd (R ω)).2
  let φ₁ : EuclideanSpace ℝ ι₃ → EuclideanSpace ℝ ι₁ := fun z₃ ↦
    (EuclideanSpace.sumEquivProd (m'.gaussianCondMean S' z₃)).1
  let φ₂ : EuclideanSpace ℝ ι₃ → EuclideanSpace ℝ ι₂ := fun z₃ ↦
    (EuclideanSpace.sumEquivProd (m'.gaussianCondMean S' z₃)).2
  have hφ₁m : Measurable φ₁ :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun i ↦ measurable_gaussianCondMean_apply m' S' (Sum.inl i))
  have hφ₂m : Measurable φ₂ :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun j ↦ measurable_gaussianCondMean_apply m' S' (Sum.inr j))
  have hZ₁_eq : Z₁ = fun ω ↦ φ₁ (Z₃ ω) + R₁ ω := by
    ext ω i
    exact congrArg (fun v : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ v (Sum.inl i))
      (fst_eq_gaussianCondMean_add_blockResVec m' S' (Z' ω))
  have hZ₂_eq : Z₂ = fun ω ↦ φ₂ (Z₃ ω) + R₂ ω := by
    ext ω j
    exact congrArg (fun v : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ v (Sum.inr j))
      (fst_eq_gaussianCondMean_add_blockResVec m' S' (Z' ω))
  have hZ₁m : Measurable Z₁ :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
  have hZ₂m : Measurable Z₂ :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
  have hsum_meas : Measurable (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)) :=
    EuclideanSpace.sumEquivProd.continuous.measurable
  have hR₁m : Measurable R₁ := measurable_fst.comp (hsum_meas.comp hRm)
  have hR₂m : Measurable R₂ := measurable_snd.comp (hsum_meas.comp hRm)
  have hci_iff_res : Z₁ ⟂ᵢ[Z₃, hZ₃m; P] Z₂ ↔ IndepFun R₁ R₂ P := by
    let ψ : EuclideanSpace ℝ ι₃ →
        (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) ≃ᵐ
          (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) := fun z₃ ↦
      (Homeomorph.addLeft (φ₁ z₃)).prodCongr (Homeomorph.addLeft (φ₂ z₃)) |>.toMeasurableEquiv
    have hψ_meas : Measurable (fun p : EuclideanSpace ℝ ι₃ ×
        (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) ↦ ψ p.1 p.2) :=
      ((hφ₁m.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        ((hφ₂m.comp measurable_fst).add (measurable_snd.comp measurable_snd))
    let κ12 : Kernel (EuclideanSpace ℝ ι₃) (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) :=
      { toFun := fun z₃ ↦ (P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃)
        measurable' := by
          rw [Measure.measurable_measure]
          intro s hs
          let A := {p : EuclideanSpace ℝ ι₃ × (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) |
            ψ p.1 p.2 ∈ s}
          have hA : MeasurableSet A := hs.preimage hψ_meas
          have hmeas : Measurable fun x ↦ (P.map (fun ω ↦ (R₁ ω, R₂ ω))) {a | ψ x a ∈ s} :=
            measurable_measure_prodMk_left hA
          rw [show (fun x ↦ ((P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ x)) s) =
              (fun x ↦ (P.map (fun ω ↦ (R₁ ω, R₂ ω))) {a | ψ x a ∈ s}) from
            funext fun z₃ ↦ Measure.map_apply (ψ z₃).measurable hs]
          exact hmeas }
    have hfk : IsFiniteKernel κ12 :=
      ⟨⟨1, ENNReal.one_lt_top, fun z₃ ↦ by
        change ((P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃)) Set.univ ≤ 1
        rw [Measure.map_apply (ψ z₃).measurable MeasurableSet.univ, Set.preimage_univ,
          Measure.map_apply (hR₁m.prodMk hR₂m) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩⟩
    have hjoint_R : P.map (fun ω ↦ (Z₃ ω, (R₁ ω, R₂ ω))) =
        (P.map Z₃).prod (P.map (fun ω ↦ (R₁ ω, R₂ ω))) :=
      (indepFun_iff_map_prod_eq_prod_map_map hZ₃m.aemeasurable
        (hR₁m.prodMk hR₂m).aemeasurable).mp
        (hRZ₃_indep.symm.comp measurable_id hsum_meas)
    have hcd_pair : condDistrib (fun ω ↦ (Z₁ ω, Z₂ ω)) Z₃ P =ᵐ[P.map Z₃] κ12 := by
      refine condDistrib_ae_eq_of_measure_eq_compProd (κ := κ12) hZ₃m.aemeasurable
        (hZ₁m.prodMk hZ₂m).aemeasurable ?_
      have hmap : P.map (fun ω ↦ (Z₃ ω, (Z₁ ω, Z₂ ω))) =
          ((P.map Z₃).prod (P.map (fun ω ↦ (R₁ ω, R₂ ω)))).map
            (fun p : EuclideanSpace ℝ ι₃ × (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) ↦
              (p.1, ψ p.1 p.2)) := by
        rw [← hjoint_R, AEMeasurable.map_map_of_aemeasurable
          (measurable_fst.prodMk hψ_meas).aemeasurable
          (hZ₃m.aemeasurable.prodMk (hR₁m.prodMk hR₂m).aemeasurable)]
        congr 1; ext ω <;> simp [hZ₁_eq, hZ₂_eq, ψ]
      rw [hmap]
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply (measurable_fst.prodMk hψ_meas) hs,
        Measure.prod_apply (hs.preimage (measurable_fst.prodMk hψ_meas))]
      congr 1 with z₃
      change (P.map (fun ω ↦ (R₁ ω, R₂ ω))) ((ψ z₃) ⁻¹' (Prod.mk z₃ ⁻¹' s)) =
        ((P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃)) (Prod.mk z₃ ⁻¹' s)
      exact (Measure.map_apply (ψ z₃).measurable (measurable_prodMk_left hs)).symm
    have hcd_1 : condDistrib Z₁ Z₃ P =ᵐ[P.map Z₃]
        fun z₃ ↦ (P.map R₁).map (fun r₁ ↦ φ₁ z₃ + r₁) := by
      have hc := condDistrib_comp (μ := P) hZ₃m.aemeasurable
        (hZ₁m.prodMk hZ₂m).aemeasurable measurable_fst
      filter_upwards [hc, hcd_pair] with z₃ h1 h2
      have hf : Prod.fst ∘ (fun ω ↦ (Z₁ ω, Z₂ ω)) = Z₁ := rfl
      rw [← hf, h1, Kernel.map_apply _ measurable_fst, h2]
      change ((P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃)).map Prod.fst =
        (P.map R₁).map (fun r₁ ↦ φ₁ z₃ + r₁)
      rw [Measure.map_map measurable_fst (ψ z₃).measurable,
        Measure.map_map (by fun_prop) (hR₁m.prodMk hR₂m),
        Measure.map_map (by fun_prop) hR₁m]
      rfl
    have hcd_2 : condDistrib Z₂ Z₃ P =ᵐ[P.map Z₃]
        fun z₃ ↦ (P.map R₂).map (fun r₂ ↦ φ₂ z₃ + r₂) := by
      have hc := condDistrib_comp (μ := P) hZ₃m.aemeasurable
        (hZ₁m.prodMk hZ₂m).aemeasurable measurable_snd
      filter_upwards [hc, hcd_pair] with z₃ h1 h2
      have hf : Prod.snd ∘ (fun ω ↦ (Z₁ ω, Z₂ ω)) = Z₂ := rfl
      rw [← hf, h1, Kernel.map_apply _ measurable_snd, h2]
      change ((P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃)).map Prod.snd =
        (P.map R₂).map (fun r₂ ↦ φ₂ z₃ + r₂)
      rw [Measure.map_map measurable_snd (ψ z₃).measurable,
        Measure.map_map (by fun_prop) (hR₁m.prodMk hR₂m),
        Measure.map_map (by fun_prop) hR₂m]
      rfl
    have hci_cd : Z₁ ⟂ᵢ[Z₃, hZ₃m; P] Z₂ ↔
        condDistrib (fun ω ↦ (Z₁ ω, Z₂ ω)) Z₃ P =ᵐ[P.map Z₃]
          (condDistrib Z₁ Z₃ P ×ₖ condDistrib Z₂ Z₃ P) := by
      rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hZ₁m hZ₂m hZ₃m,
        ← Measure.compProd_eq_comp_prod,
        ← compProd_map_condDistrib hZ₃m.aemeasurable (hZ₁m.prodMk hZ₂m).aemeasurable,
        Kernel.compProd_eq_iff]
    have hpt_iff : ∀ z₃ : EuclideanSpace ℝ ι₃,
        (P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃) =
          ((P.map R₁).map (fun r₁ ↦ φ₁ z₃ + r₁)).prod
            ((P.map R₂).map (fun r₂ ↦ φ₂ z₃ + r₂)) ↔
          IndepFun R₁ R₂ P := fun z₃ ↦ by
      rw [indepFun_iff_map_prod_eq_prod_map_map hR₁m.aemeasurable hR₂m.aemeasurable]
      have hψ_eq : (⇑(ψ z₃) : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ →
          EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) =
          Prod.map (Homeomorph.addLeft (φ₁ z₃)) (Homeomorph.addLeft (φ₂ z₃)) := rfl
      have hprod_map : ((P.map R₁).map (fun r₁ ↦ φ₁ z₃ + r₁)).prod
          ((P.map R₂).map (fun r₂ ↦ φ₂ z₃ + r₂)) =
          ((P.map R₁).prod (P.map R₂)).map (ψ z₃) := by
        rw [hψ_eq]
        exact Measure.map_prod_map (P.map R₁) (P.map R₂)
          (Homeomorph.addLeft (φ₁ z₃)).measurable
          (Homeomorph.addLeft (φ₂ z₃)).measurable
      rw [hprod_map]
      exact (ψ z₃).map_measurableEquiv_injective.eq_iff
    have : IsProbabilityMeasure (P.map Z₃) :=
      (Measure.isProbabilityMeasure_map_iff hZ₃m.aemeasurable).mpr inferInstance
    rw [hci_cd]
    constructor
    · intro hae
      have hall : ∀ᵐ z₃ ∂(P.map Z₃),
          (P.map (fun ω ↦ (R₁ ω, R₂ ω))).map (ψ z₃) =
            ((P.map R₁).map (fun r₁ ↦ φ₁ z₃ + r₁)).prod
              ((P.map R₂).map (fun r₂ ↦ φ₂ z₃ + r₂)) := by
        filter_upwards [hae, hcd_pair, hcd_1, hcd_2] with z₃ hz hzp hz1 hz2
        rw [hzp, Kernel.prod_apply, hz1, hz2] at hz
        exact hz
      obtain ⟨z₃, hz₃⟩ := hall.exists
      exact (hpt_iff z₃).mp hz₃
    · intro hindR
      filter_upwards [hcd_pair, hcd_1, hcd_2] with z₃ hzp hz1 hz2
      rw [hzp, Kernel.prod_apply, hz1, hz2]
      exact (hpt_iff z₃).mpr hindR
  let P₁ : Matrix ι₁ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 1 (0 : Matrix ι₁ ι₂ ℝ)
  let P₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) 1
  have hP₁ : ∀ ω, P₁.toEuclideanLin (R ω) = R₁ ω := fun ω ↦ by
    ext i
    have hm : (P₁.toEuclideanLin (R ω)).ofLp = P₁.mulVec (R ω).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) P₁ (R ω)
    change (P₁.toEuclideanLin (R ω)).ofLp i = (R ω).ofLp (Sum.inl i)
    rw [hm]
    simp [P₁, Matrix.fromCols_mulVec]
  have hP₂ : ∀ ω, P₂.toEuclideanLin (R ω) = R₂ ω := fun ω ↦ by
    ext j
    have hm : (P₂.toEuclideanLin (R ω)).ofLp = P₂.mulVec (R ω).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) P₂ (R ω)
    change (P₂.toEuclideanLin (R ω)).ofLp j = (R ω).ofLp (Sum.inr j)
    rw [hm]
    simp [P₂, Matrix.fromCols_mulVec]
  have hmat_prod : P₁ * S'.gaussianCondCov * P₂.transpose =
      S'.gaussianCondCov.submatrix Sum.inl Sum.inr := by
    ext i j
    simp [P₁, P₂, Matrix.mul_apply, Matrix.one_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Finset.sum_ite_eq]
  have hindR_mat : IndepFun R₁ R₂ P ↔ S'.gaussianCondCov.submatrix Sum.inl Sum.inr = 0 := by
    have h := indepFun_matrix_of_hasLaw_multivariateGaussian_iff
      hS'.gaussianCondCov hR_law P₁ P₂
    rw [hmat_prod] at h
    have hP₁' : (fun ω ↦ P₁.toEuclideanLin (R ω)) = R₁ := funext hP₁
    have hP₂' : (fun ω ↦ P₂.toEuclideanLin (R ω)) = R₂ := funext hP₂
    rwa [hP₁', hP₂'] at h
  have hschur : S'.gaussianCondCov.submatrix Sum.inl Sum.inr = 0 ↔
      S.submatrix Sum.inl (Sum.inr ∘ Sum.inl) =
        S.submatrix Sum.inl (Sum.inr ∘ Sum.inr) *
          (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)).covariancePseudoInverse *
          S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) := by
    have heq33 : S.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) =
        S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) := rfl
    have hsub : S'.gaussianCondCov.submatrix Sum.inl Sum.inr =
        S.submatrix Sum.inl (Sum.inr ∘ Sum.inl) -
          S.submatrix Sum.inl (Sum.inr ∘ Sum.inr) *
            (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)).covariancePseudoInverse *
            S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) := by
      ext i j
      simp [Matrix.gaussianCondCov_def, S', heq33, Matrix.mul_apply]
      rfl
    rw [hsub, sub_eq_zero]
  exact hci_iff_res.trans (hindR_mat.trans hschur)

/-- In a jointly Gaussian triple `(Z₁, Z₂, Z₃)` satisfying `Z₁ ⟂ᵢ[Z₃; P] Z₂`, the `Z₃`-regression
residual `R₁` of `Z₁` is completely independent of `(Z₂, Z₃)`. -/
theorem indepFun_residual_of_condIndepFun_gaussian
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → EuclideanSpace ℝ (ι₁ ⊕ ι₂ ⊕ ι₃)}
    (hZm : Measurable Z)
    {m : EuclideanSpace ℝ (ι₁ ⊕ ι₂ ⊕ ι₃)} {S : Matrix (ι₁ ⊕ ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (hS : S.PosSemidef)
    (hci :
      let Z₁ : Ω → EuclideanSpace ℝ ι₁ := fun ω ↦ WithLp.toLp 2 fun i ↦ Z ω (Sum.inl i)
      let Z₂ : Ω → EuclideanSpace ℝ ι₂ := fun ω ↦ WithLp.toLp 2 fun j ↦ Z ω (Sum.inr (Sum.inl j))
      let Z₃ : Ω → EuclideanSpace ℝ ι₃ := fun ω ↦ WithLp.toLp 2 fun k ↦ Z ω (Sum.inr (Sum.inr k))
      have hZ₃m : Measurable Z₃ :=
        (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
      Z₁ ⟂ᵢ[Z₃, hZ₃m; P] Z₂) :
    let Z₁ : Ω → EuclideanSpace ℝ ι₁ := fun ω ↦ WithLp.toLp 2 fun i ↦ Z ω (Sum.inl i)
    let Z₂ : Ω → EuclideanSpace ℝ ι₂ := fun ω ↦ WithLp.toLp 2 fun j ↦ Z ω (Sum.inr (Sum.inl j))
    let Z₃ : Ω → EuclideanSpace ℝ ι₃ := fun ω ↦ WithLp.toLp 2 fun k ↦ Z ω (Sum.inr (Sum.inr k))
    let m₁ : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 fun i ↦ m (Sum.inl i)
    let m₃ : EuclideanSpace ℝ ι₃ := WithLp.toLp 2 fun k ↦ m (Sum.inr (Sum.inr k))
    let S₁₃ := S.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
    let S₃₃ := S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
    let R₁ : Ω → EuclideanSpace ℝ ι₁ :=
      fun ω ↦ Z₁ ω - m₁ - (S₁₃ * S₃₃.covariancePseudoInverse).toEuclideanLin (Z₃ ω - m₃)
    IndepFun R₁ (fun ω ↦ (Z₂ ω, Z₃ ω)) P := by
  intro Z₁ Z₂ Z₃ m₁ m₃ S₁₃ S₃₃ R₁
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hschur := (condIndepFun_triple_of_hasLaw_multivariateGaussian_iff hZm hZ hS).mp hci
  let K : Matrix ι₁ ι₃ ℝ := S₁₃ * S₃₃.covariancePseudoInverse
  let A : Matrix ι₁ (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ :=
    Matrix.fromCols (1 : Matrix ι₁ ι₁ ℝ) (Matrix.fromCols (0 : Matrix ι₁ ι₂ ℝ) (-K))
  let B : Matrix (ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ :=
    Matrix.fromCols (0 : Matrix (ι₂ ⊕ ι₃) ι₁ ℝ) (1 : Matrix (ι₂ ⊕ ι₃) (ι₂ ⊕ ι₃) ℝ)
  have hZm_law : HasLaw (fun ω ↦ Z ω - m) (multivariateGaussian 0 S) P := by
    have hone : ∀ v : EuclideanSpace ℝ (ι₁ ⊕ ι₂ ⊕ ι₃),
        (1 : Matrix (ι₁ ⊕ ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ).toEuclideanLin v = v := fun v ↦ by
      ext u
      have hm := Matrix.ofLp_toLpLin (p := 2) (q := 2)
        (1 : Matrix (ι₁ ⊕ ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ) v
      change ((1 : Matrix (ι₁ ⊕ ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) ℝ).toEuclideanLin v).ofLp u = v.ofLp u
      rw [Matrix.toLin'_apply] at hm
      rw [hm, Matrix.one_mulVec]
    have h := HasLaw.comp ⟨by fun_prop, map_affine_multivariateGaussian m hS 1 (-m)⟩ hZ
    simp only [hone, add_neg_cancel, Matrix.transpose_one, one_mul, mul_one,
      Function.comp_def, ← sub_eq_add_neg] at h
    exact h
  have hA : ∀ ω, A.toEuclideanLin (Z ω - m) = R₁ ω := fun ω ↦ by
    ext i
    have hm : (A.toEuclideanLin (Z ω - m)).ofLp = A.mulVec (Z ω - m).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A (Z ω - m)
    have hK : (K.toEuclideanLin (Z₃ ω - m₃)).ofLp = K.mulVec (Z₃ ω - m₃).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) K (Z₃ ω - m₃)
    change (A.toEuclideanLin (Z ω - m)).ofLp i =
      (Z ω (Sum.inl i) - m (Sum.inl i)) - (K.toEuclideanLin (Z₃ ω - m₃)).ofLp i
    rw [hm, hK]
    simp only [A, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec,
      zero_add, WithLp.ofLp_sub]
    rfl
  have hB : ∀ ω, B.toEuclideanLin (Z ω - m) =
      WithLp.toLp 2 (Sum.elim (fun j ↦ Z₂ ω j - m (Sum.inr (Sum.inl j)))
        (fun k ↦ Z₃ ω k - m (Sum.inr (Sum.inr k)))) := fun ω ↦ by
    ext (j | k) <;>
    · have hm : (B.toEuclideanLin (Z ω - m)).ofLp = B.mulVec (Z ω - m).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B (Z ω - m)
      change (B.toEuclideanLin (Z ω - m)).ofLp _ = _
      rw [hm]
      simp [B, Matrix.fromCols_mulVec, Z₂, Z₃]
  have horth33 : K * S₃₃ = S₁₃ := by
    let e23 : (ι₁ ⊕ ι₂) ⊕ ι₃ ≃ ι₁ ⊕ ι₂ ⊕ ι₃ := Equiv.sumAssoc ι₁ ι₂ ι₃
    have hSe23 : (S.submatrix e23 e23).PosSemidef := hS.submatrix e23
    have h22 := hSe23.toBlocks₁₂_mul_covariancePseudoInverse_mul
    have heq33 : (S.submatrix e23 e23).submatrix Sum.inr Sum.inr = S₃₃ := rfl
    ext i k
    have := congrFun (congrFun h22 (Sum.inl i)) k
    rw [Matrix.toBlocks₂₂_eq_submatrix, heq33] at this
    simpa [Matrix.toBlocks₁₂_eq_submatrix, K, S₁₃, e23, Matrix.mul_apply] using this
  have hAS : ∀ (i : ι₁) (v : ι₁ ⊕ ι₂ ⊕ ι₃),
      (A * S) i v = S (Sum.inl i) v - ∑ k : ι₃, K i k * S (Sum.inr (Sum.inr k)) v := fun i v ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ x : ι₁, A i (Sum.inl x) * S (Sum.inl x) v) = S (Sum.inl i) v := by
      simp [A, Matrix.fromCols_apply_inl, Matrix.one_apply]
    have h2 : (∑ y : ι₂, A i (Sum.inr (Sum.inl y)) * S (Sum.inr (Sum.inl y)) v) = 0 := by
      simp [A, Matrix.fromCols_apply_inr, Matrix.fromCols_apply_inl]
    have h3 : (∑ k : ι₃, A i (Sum.inr (Sum.inr k)) * S (Sum.inr (Sum.inr k)) v) =
        -∑ k : ι₃, K i k * S (Sum.inr (Sum.inr k)) v := by
      simp [A, Matrix.fromCols_apply_inr, neg_mul, Finset.sum_neg_distrib]
    rw [h1, h2, h3, zero_add, ← sub_eq_add_neg]
  have hAB : A * S * B.transpose = 0 := by
    ext i (j | k)
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hb1 : (∑ x : ι₁, (A * S) i (Sum.inl x) * B.transpose (Sum.inl x) (Sum.inl j)) = 0 := by
        simp [B, Matrix.fromCols_apply_inl]
      have hb2 : (∑ y : ι₂, (A * S) i (Sum.inr (Sum.inl y)) *
          B.transpose (Sum.inr (Sum.inl y)) (Sum.inl j)) = (A * S) i (Sum.inr (Sum.inl j)) := by
        simp [B, Matrix.fromCols_apply_inr, Matrix.one_apply]
      have hb3 : (∑ z : ι₃, (A * S) i (Sum.inr (Sum.inr z)) *
          B.transpose (Sum.inr (Sum.inr z)) (Sum.inl j)) = 0 := by
        simp [B, Matrix.fromCols_apply_inr]
      rw [hb1, hb2, hb3, zero_add, add_zero, hAS, Matrix.zero_apply, sub_eq_zero]
      exact congrFun (congrFun hschur i) j
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hb1 : (∑ x : ι₁, (A * S) i (Sum.inl x) * B.transpose (Sum.inl x) (Sum.inr k)) = 0 := by
        simp [B, Matrix.fromCols_apply_inl]
      have hb2 : (∑ y : ι₂, (A * S) i (Sum.inr (Sum.inl y)) *
          B.transpose (Sum.inr (Sum.inl y)) (Sum.inr k)) = 0 := by
        simp [B, Matrix.fromCols_apply_inr]
      have hb3 : (∑ z : ι₃, (A * S) i (Sum.inr (Sum.inr z)) *
          B.transpose (Sum.inr (Sum.inr z)) (Sum.inr k)) = (A * S) i (Sum.inr (Sum.inr k)) := by
        simp [B, Matrix.fromCols_apply_inr, Matrix.one_apply]
      rw [hb1, hb2, hb3, zero_add, zero_add, hAS, Matrix.zero_apply, sub_eq_zero]
      exact (congrFun (congrFun horth33 i) k).symm
  have hind_lin := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hZm_law A B).mpr hAB
  let φ : EuclideanSpace ℝ (ι₂ ⊕ ι₃) → EuclideanSpace ℝ ι₂ × EuclideanSpace ℝ ι₃ := fun v ↦
    (WithLp.toLp 2 fun j ↦ v (Sum.inl j) + m (Sum.inr (Sum.inl j)),
     WithLp.toLp 2 fun k ↦ v (Sum.inr k) + m (Sum.inr (Sum.inr k)))
  have hφ_comp : (fun ω ↦ φ (B.toEuclideanLin (Z ω - m))) = fun ω ↦ (Z₂ ω, Z₃ ω) := by
    ext ω <;> simp [φ, hB ω, Z₂, Z₃]
  have hfin : IndepFun (fun ω ↦ A.toEuclideanLin (Z ω - m))
      (fun ω ↦ φ (B.toEuclideanLin (Z ω - m))) P :=
    hind_lin.comp measurable_id (by fun_prop : Measurable φ)
  have hA' : (fun ω ↦ A.toEuclideanLin (Z ω - m)) = R₁ := funext hA
  rwa [hA', hφ_comp] at hfin

end TripleCondIndep

end Papers.arxiv_2404_00784
