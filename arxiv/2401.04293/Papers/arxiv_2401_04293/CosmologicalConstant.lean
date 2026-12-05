/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Carfora, Francesca Familiari, "How
   Dark is Dark Energy?", arXiv:2401.04293 (v1), https://arxiv.org/abs/2401.04293v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2401_04293.RedshiftAsymptotics
public import Papers.arxiv_2401_04293.SkyFluctuations

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Trace Einstein Decomposition and Cosmological Constant Correction

Formalizes the trace Einstein equation factorization into matter-contrast and dark-energy
contributions (`Eqs. 6–7`, `\label{mattertermsCorr}` and `\label{OmegatermsCorr}`, lines 233–248)
and the pre-homogeneity cosmological constant correction bounds (`Eqs. 8–9`, lines 250–295) from
Sections 4, 5, and 6 of Carfora and Familiari (`arXiv:2401.04293v1`).

## Main declarations

* `Papers.arxiv_2401_04293.omegaLambda`, `Papers.arxiv_2401_04293.omegaMatter`: the Hubble
  normalized cosmological parameters `Ω_Λ = Λ / (3 H₀²)` and `Ω_m = 8π ρ / (3 H₀²)`.
* `Papers.arxiv_2401_04293.omegaLambdaCorr`, `Papers.arxiv_2401_04293.lambdaCorr`: the
  inhomogeneity-induced cosmological constant corrections
  `Ω^{(corr)}_Λ = Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ` and `Λ^{(corr)} = Λ^{(FLRW)} - Λ^{(phys)}`.
* `Papers.arxiv_2401_04293.trace_einstein_scalarCurvature`,
  `Papers.arxiv_2401_04293.scalarCurvature_diff_eq_trace_einstein`: derivation of the trace
  Einstein identity `R̂(p) - R(p) = 4 (Λ^{(FLRW)} - Λ^{(phys)}) + 8π (ρ̂(p) - ρ(p))` from the
  four-dimensional Lorentzian Einstein field equations with pure-matter source.
* `Papers.arxiv_2401_04293.matterContrastTerm`, `Papers.arxiv_2401_04293.darkEnergyCorrTerm`:
  the right-hand fluctuation terms of `Eqs. 6–7`.
* `Papers.arxiv_2401_04293.omegaLambdaCorr_pos_of_not_ae_eq`: strict positivity of the effective
  dark-energy correction `Ω^{(corr)}_Λ > 0` and `Λ^{(corr)} > 0` whenever the physical area
  distance `D` differs from the FLRW area distance `D̂` on a set of positive solid angle.
* `Papers.arxiv_2401_04293.cluster_abs_mean_ge`,
  `Papers.arxiv_2401_04293.cluster_meanSq_ge`,
  `Papers.arxiv_2401_04293.fractional_omegaLambdaCorr_ge_one_third`: quantitative bounds at the
  inner cosmological boundary (`ẑ = 10⁻⁴`, `q₀ = -0.55`, `|(ρ̂ - ρ)/ρ̂| = 10⁶`,
  `Ω^{(FLRW)}_m = 0.3`, `Ω^{(FLRW)}_Λ = 0.69`), establishing `|δ^{(1)}| ≥ 10⁻⁵`,
  `δ^{(2)} ≥ 10⁻¹⁰`, and `Eq. 8` (`(Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ) / Ω^{(FLRW)}_Λ ≥ 1/3`).
* `Papers.arxiv_2401_04293.supercluster_omegaLambdaCorr_bound`,
  `Papers.arxiv_2401_04293.homogeneity_omegaLambdaCorr_bound`: scale-dependence bounds at the
  supercluster scale (`ẑ = 10⁻³`) and homogeneity scale (`ẑ = 10⁻²`).

## Source correspondence

* `Carfora_Familiari_Dark.tex`: Section 4 (`Eqs. 6–7` /
  `\label{mattertermsCorr}` and `\label{OmegatermsCorr}`, lines 233–248), Section 5 (`Eqs. 8–9` /
  `\label{OmegatermsCorr2}`, lines 250–291), and Section 6 (positivity for non-trivial density
  contrast, line 293).

## Formalization Notes

* None in Sections 4 (`Eqs. 6–7`), 5 (`Eqs. 8–9`), or 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04293

open Bundle CovariantDerivative FiberBundle Filter Manifold MeasureTheory Set TauCeti.Manifold
  Topology
open scoped ContDiff Manifold Topology

section CosmologicalParameters

/-- The **normalized cosmological constant density parameter** `Ω_Λ := Λ / (3 H₀²)` in
geometrical units `c = 1 = G / c²` (`Section 4`, line 248). -/
@[expose]
def omegaLambda (Lambda H₀ : ℝ) : ℝ :=
  Lambda / (3 * H₀ ^ 2)

theorem omegaLambda_def (Lambda H₀ : ℝ) : omegaLambda Lambda H₀ = Lambda / (3 * H₀ ^ 2) :=
  rfl

/-- The **normalized matter density parameter** `Ω_m := 8π ρ / (3 H₀²)` in geometrical units
`c = 1 = G / c²` (`Section 4`, line 248). -/
@[expose]
def omegaMatter (rho H₀ : ℝ) : ℝ :=
  8 * Real.pi * rho / (3 * H₀ ^ 2)

theorem omegaMatter_def (rho H₀ : ℝ) : omegaMatter rho H₀ = 8 * Real.pi * rho / (3 * H₀ ^ 2) :=
  rfl

/-- The **normalized cosmological constant correction**
`Ω^{(corr)}_Λ := Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ` (`Section 5`, line 276). -/
@[expose]
def omegaLambdaCorr (Lambda_flrw Lambda_phys H₀ : ℝ) : ℝ :=
  omegaLambda Lambda_flrw H₀ - omegaLambda Lambda_phys H₀

theorem omegaLambdaCorr_def (Lambda_flrw Lambda_phys H₀ : ℝ) :
    omegaLambdaCorr Lambda_flrw Lambda_phys H₀ =
      omegaLambda Lambda_flrw H₀ - omegaLambda Lambda_phys H₀ :=
  rfl

/-- The **cosmological constant correction** `Λ^{(corr)} := Λ^{(FLRW)} - Λ^{(phys)}`
(`Section 5`, line 278). -/
@[expose]
def lambdaCorr (Lambda_flrw Lambda_phys : ℝ) : ℝ :=
  Lambda_flrw - Lambda_phys

theorem lambdaCorr_def (Lambda_flrw Lambda_phys : ℝ) :
    lambdaCorr Lambda_flrw Lambda_phys = Lambda_flrw - Lambda_phys :=
  rfl

/-- Relation `Λ^{(corr)} = 3 H₀² Ω^{(corr)}_Λ` for `H₀ ≠ 0`. -/
theorem lambdaCorr_eq_three_mul_sq_mul_omegaLambdaCorr (Lambda_flrw Lambda_phys : ℝ) {H₀ : ℝ}
    (hH₀ : H₀ ≠ 0) :
    lambdaCorr Lambda_flrw Lambda_phys =
      3 * H₀ ^ 2 * omegaLambdaCorr Lambda_flrw Lambda_phys H₀ := by
  rw [lambdaCorr_def, omegaLambdaCorr_def, omegaLambda_def, omegaLambda_def]
  have hH₀2 : H₀ ^ 2 ≠ 0 := pow_ne_zero 2 hH₀
  field_simp [hH₀2]

end CosmologicalParameters

section TraceEinsteinEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

/-- **Trace of the four-dimensional Einstein field equations with dust matter**: on a
four-dimensional Lorentzian spacetime `(X, g)` (`IsLorentzianMetric 3 g`), if the Einstein tensor
`Ric_p - (1/2) R_p g_p` plus cosmological constant term `Λ g_p` equals `8π ρ (g_p^♭ u ⊗ g_p^♭ u)`
for a unit timelike observer four-velocity `u` (`g p u u = -1`), then the scalar curvature
satisfies `R_p = 4 Λ + 8π ρ` (`Section 4`, line 233). -/
theorem trace_einstein_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (hg : IsLorentzianMetric 3 g)
    (cov : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (p : X)
    (u : TangentSpace I p) (hu : g p u u = -1)
    (Lambda rho : ℝ)
    (heinstein :
      cov.ricciTensor p - ((1 / 2 : ℝ) * g.scalarCurvature cov p) • (g p).toBilinForm +
          Lambda • (g p).toBilinForm =
        (8 * Real.pi * rho) •
          (((g p).toBilinForm.toDual (g.nondegenerate p) u).smulRight
            ((g p).toBilinForm.toDual (g.nondegenerate p) u))) :
    g.scalarCurvature cov p = 4 * Lambda + 8 * Real.pi * rho := by
  have hdim : Module.finrank ℝ (TangentSpace I p) = 4 := by
    have hflip : LinearMap.flip (g p).toBilinForm = (g p).toBilinForm := by
      ext u v; exact g.apply_comm p v u
    have hq_nd : (g p).toBilinForm.toQuadraticMap.Nondegenerate :=
      (g.nondegenerate p).toQuadraticMap hflip
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
      (g p).toBilinForm.toQuadraticMap hq_nd
    rw [isLorentzianMetric_iff] at hg
    rw [← ContMDiffNondegenerateMetric.signature_fst g p,
      ← ContMDiffNondegenerateMetric.signature_snd g p, hg p] at hsum
    omega
  let gb := (g p).toBilinForm
  let hnd := g.nondegenerate p
  have htrace_eq := congrArg (gb.metricTrace hnd) heinstein
  have htrace_lhs :
      gb.metricTrace hnd
        (cov.ricciTensor p - ((1 / 2 : ℝ) * g.scalarCurvature cov p) • gb + Lambda • gb) =
      -g.scalarCurvature cov p + 4 * Lambda := by
    rw [gb.metricTrace_add, gb.metricTrace_sub, gb.metricTrace_smul, gb.metricTrace_smul,
      gb.metricTrace_self, ← g.scalarCurvature_def cov p, hdim]
    norm_num
    ring
  have htrace_rhs :
      gb.metricTrace hnd
        ((8 * Real.pi * rho) • ((gb.toDual hnd u).smulRight (gb.toDual hnd u))) =
      -(8 * Real.pi * rho) := by
    rw [gb.metricTrace_smul, gb.metricTrace_smulRight, gb.metricSharp_toDual_apply]
    change (8 * Real.pi * rho) * g p u u = -(8 * Real.pi * rho)
    rw [hu]
    ring
  rw [htrace_lhs, htrace_rhs] at htrace_eq
  linarith

/-- **Difference of trace Einstein equations** (`Section 4`, line 233): for physical and
reference FLRW four-dimensional Lorentzian metrics `g` and `g_hat` solving the Einstein equations
at `p` with cosmological constants `Λ_phys`, `Λ_flrw` and matter densities `ρ_phys`, `ρ_flrw`,
`R̂(p) - R(p) = 4 (Λ_flrw - Λ_phys) + 8π (ρ_flrw - ρ_phys)`. -/
theorem scalarCurvature_diff_eq_trace_einstein
    (g g_hat : ContMDiffNondegenerateMetric (I := I) (M := X))
    (hg : IsLorentzianMetric 3 g) (hg_hat : IsLorentzianMetric 3 g_hat)
    (cov cov_hat : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov_hat ∞]
    (p : X)
    (u u_hat : TangentSpace I p) (hu : g p u u = -1) (hu_hat : g_hat p u_hat u_hat = -1)
    (Lambda_phys Lambda_flrw rho_phys rho_flrw : ℝ)
    (heinstein_phys :
      cov.ricciTensor p - ((1 / 2 : ℝ) * g.scalarCurvature cov p) • (g p).toBilinForm +
          Lambda_phys • (g p).toBilinForm =
        (8 * Real.pi * rho_phys) •
          (((g p).toBilinForm.toDual (g.nondegenerate p) u).smulRight
            ((g p).toBilinForm.toDual (g.nondegenerate p) u)))
    (heinstein_flrw :
      cov_hat.ricciTensor p -
          ((1 / 2 : ℝ) * g_hat.scalarCurvature cov_hat p) • (g_hat p).toBilinForm +
          Lambda_flrw • (g_hat p).toBilinForm =
        (8 * Real.pi * rho_flrw) •
          (((g_hat p).toBilinForm.toDual (g_hat.nondegenerate p) u_hat).smulRight
            ((g_hat p).toBilinForm.toDual (g_hat.nondegenerate p) u_hat))) :
    g_hat.scalarCurvature cov_hat p - g.scalarCurvature cov p =
      4 * (Lambda_flrw - Lambda_phys) + 8 * Real.pi * (rho_flrw - rho_phys) := by
  have hR := trace_einstein_scalarCurvature g hg cov p u hu Lambda_phys rho_phys heinstein_phys
  have hR_hat :=
    trace_einstein_scalarCurvature g_hat hg_hat cov_hat p u_hat hu_hat Lambda_flrw rho_flrw
      heinstein_flrw
  linarith

end TraceEinsteinEquation

section OmegaFactorization

/-- The **matter-contrast fluctuation term**
`192 δ^{(1)} (1 + q₀)² / ((1 + ẑ)² ln²(1 + (1 + q₀) ẑ))` on the right-hand side of `Eq. 6`. -/
@[expose]
def matterContrastTerm (q₀ z_hat delta1 : ℝ) : ℝ :=
  192 * delta1 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat

theorem matterContrastTerm_def (q₀ z_hat delta1 : ℝ) :
    matterContrastTerm q₀ z_hat delta1 =
      192 * delta1 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat :=
  rfl

/-- The **dark-energy correction term**
`24 δ^{(2)} (1 + q₀)² / ((1 + ẑ)² ln²(1 + (1 + q₀) ẑ))` on the right-hand side of `Eq. 7`. -/
@[expose]
def darkEnergyCorrTerm (q₀ z_hat delta2 : ℝ) : ℝ :=
  24 * delta2 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat

theorem darkEnergyCorrTerm_def (q₀ z_hat delta2 : ℝ) :
    darkEnergyCorrTerm q₀ z_hat delta2 =
      24 * delta2 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat :=
  rfl

/-- **Normalized trace Einstein decomposition** (`Section 4`, lines 233–248): for `H₀ ≠ 0` and
`ρ_flrw ≠ 0`, dividing the trace Einstein difference `4 (Λ_flrw - Λ_phys) + 8π (ρ_flrw - ρ_phys)`
by `12 H₀²` yields
`(Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ) + (1/4) ((ρ_flrw - ρ_phys) / ρ_flrw) Ω^{(FLRW)}_m`. -/
theorem trace_einstein_div_twelve_eq_omega_sum
    (Lambda_flrw Lambda_phys rho_flrw rho_phys : ℝ) {H₀ : ℝ} (hH₀ : H₀ ≠ 0)
    (hrho : rho_flrw ≠ 0) :
    (4 * (Lambda_flrw - Lambda_phys) + 8 * Real.pi * (rho_flrw - rho_phys)) / (12 * H₀ ^ 2) =
      (omegaLambda Lambda_flrw H₀ - omegaLambda Lambda_phys H₀) +
        (1 / 4) * (((rho_flrw - rho_phys) / rho_flrw) * omegaMatter rho_flrw H₀) := by
  rw [omegaLambda_def, omegaLambda_def, omegaMatter_def]
  have hH₀2 : H₀ ^ 2 ≠ 0 := pow_ne_zero 2 hH₀
  field_simp [hH₀2, hrho]
  ring

/-- **Consistency of the curvature memory decomposition (`Eqs. 4, 6, 7`)**: the left-hand side of
`Eq. 4` (`curvatureMemoryQuotient q₀ z_hat delta1 delta2`) equals
`darkEnergyCorrTerm q₀ z_hat delta2 + (1/4) * matterContrastTerm q₀ z_hat delta1`, matching the
factorization of `(R̂(p) - R(p)) / (12 H₀²)` into `Eq. 7` and `Eq. 6`. -/
theorem curvatureMemoryQuotient_eq_darkEnergy_add_quarter_matter (q₀ z_hat delta1 delta2 : ℝ) :
    curvatureMemoryQuotient q₀ z_hat delta1 delta2 =
      darkEnergyCorrTerm q₀ z_hat delta2 + (1 / 4) * matterContrastTerm q₀ z_hat delta1 := by
  rw [curvatureMemoryQuotient_eq_add, darkEnergyCorrTerm_def, matterContrastTerm_def]
  ring

/-- **Cosmological constant correction formula (`Eq. 7`)** (`Section 4`,
line 243; `Section 5`, lines 276–279): under `Eq. 7`, the normalized and unnormalized cosmological
constant corrections equal `darkEnergyCorrTerm q₀ z_hat delta2` and
`3 H₀² * darkEnergyCorrTerm q₀ z_hat delta2`. -/
theorem omegaLambdaCorr_eq_darkEnergyCorrTerm
    {Lambda_flrw Lambda_phys H₀ q₀ z_hat delta2 : ℝ}
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ + darkEnergyCorrTerm q₀ z_hat delta2) :
    omegaLambdaCorr Lambda_flrw Lambda_phys H₀ = darkEnergyCorrTerm q₀ z_hat delta2 := by
  rw [omegaLambdaCorr_def, h_eq7]
  ring

/-- Non-negativity of the dark-energy correction `Ω^{(corr)}_Λ ≥ 0` (`Section 5`, line 253). -/
theorem omegaLambdaCorr_nonneg
    {Lambda_flrw Lambda_phys H₀ q₀ z_hat delta2 : ℝ}
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ + darkEnergyCorrTerm q₀ z_hat delta2)
    (hdelta2 : 0 ≤ delta2) :
    0 ≤ omegaLambdaCorr Lambda_flrw Lambda_phys H₀ := by
  rw [omegaLambdaCorr_eq_darkEnergyCorrTerm h_eq7, darkEnergyCorrTerm_def]
  have hden : 0 ≤ redshiftLogDenominator q₀ z_hat := redshiftLogDenominator_nonneg q₀ z_hat
  positivity

/-- **Strict positivity of the dark-energy correction from non-trivial area-distance fluctuations**
(`Section 6`, line 293): in a three-dimensional rest space (`Module.finrank ℝ E = 3`), if
`D̂ ≠ 0`, `0 < 1 + q₀`, `0 < ẑ`, `H₀ ≠ 0`, and the physical area distance `D` is not
`μ_{𝕊²}`-almost everywhere equal to the FLRW area distance `D̂`, then both `Ω^{(corr)}_Λ > 0`
and `Λ^{(corr)} > 0`. -/
theorem omegaLambdaCorr_pos_of_not_ae_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 3)
    (D : CelestialSphere E → ℝ) {D_hat : ℝ} (hD : D_hat ≠ 0)
    (hint1 : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2) (celestialMeasure E))
    (hne : ¬ ∀ᵐ y ∂celestialMeasure E, D y = D_hat)
    {Lambda_flrw Lambda_phys H₀ q₀ z_hat : ℝ}
    (hH₀ : H₀ ≠ 0) (hq : 0 < 1 + q₀) (hz : 0 < z_hat)
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ +
        darkEnergyCorrTerm q₀ z_hat (skyFluctuationMeanSq E D D_hat)) :
    0 < omegaLambdaCorr Lambda_flrw Lambda_phys H₀ ∧
      0 < lambdaCorr Lambda_flrw Lambda_phys := by
  have hdelta2_ne : skyFluctuationMeanSq E D D_hat ≠ 0 := by
    intro h0
    have hcs := (skyFluctuationMeanSq_eq_zero_iff E D D_hat hdim hint1 hint2).mp h0
    have hae := (skyFluctuationMean_sq_eq_meanSq_iff E D D_hat hdim hint1 hint2).mp hcs.1
    apply hne
    filter_upwards [hae] with y hy
    rw [hcs.2, relAreaDistFluctuation_apply] at hy
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right hD)
  have hdelta2_pos : 0 < skyFluctuationMeanSq E D D_hat :=
    lt_of_le_of_ne (skyFluctuationMeanSq_nonneg E D D_hat) (Ne.symm hdelta2_ne)
  have hden_pos : 0 < redshiftLogDenominator q₀ z_hat := redshiftLogDenominator_pos hq hz
  have homega_pos : 0 < omegaLambdaCorr Lambda_flrw Lambda_phys H₀ := by
    rw [omegaLambdaCorr_eq_darkEnergyCorrTerm h_eq7, darkEnergyCorrTerm_def]
    positivity
  have hlambda_pos : 0 < lambdaCorr Lambda_flrw Lambda_phys := by
    rw [lambdaCorr_eq_three_mul_sq_mul_omegaLambdaCorr Lambda_flrw Lambda_phys hH₀]
    have hH₀2 : 0 < H₀ ^ 2 := sq_pos_of_ne_zero hH₀
    positivity
  exact ⟨homega_pos, hlambda_pos⟩

end OmegaFactorization

section PreHomogeneityBounds

/-- **Upper bound on `redshiftLogDenominator`**: for `0 < 1 + q₀` and `0 < ẑ`,
`redshiftLogDenominator q₀ ẑ ≤ (1 + ẑ)² (1 + q₀)² ẑ²`, deduced from `ln(1 + x) ≤ x`. -/
theorem redshiftLogDenominator_le {q₀ z_hat : ℝ} (hq : 0 < 1 + q₀) (hz : 0 < z_hat) :
    redshiftLogDenominator q₀ z_hat ≤ (1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2 := by
  rw [redshiftLogDenominator_def]
  have ha : 0 < (1 + q₀) * z_hat := mul_pos hq hz
  have hlog_pos : 0 < Real.log (1 + (1 + q₀) * z_hat) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + (1 + q₀) * z_hat) ≤ (1 + q₀) * z_hat := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (1 + q₀) * z_hat)]
  have hsq_le : (Real.log (1 + (1 + q₀) * z_hat)) ^ 2 ≤ ((1 + q₀) * z_hat) ^ 2 := by
    nlinarith
  have h1 : 0 ≤ (1 + z_hat) ^ 2 := sq_nonneg _
  calc (1 + z_hat) ^ 2 * (Real.log (1 + (1 + q₀) * z_hat)) ^ 2
      ≤ (1 + z_hat) ^ 2 * ((1 + q₀) * z_hat) ^ 2 := mul_le_mul_of_nonneg_left hsq_le h1
    _ = (1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2 := by ring

/-- **Lower bound on `redshiftLogDenominator`**: for `0 < 1 + q₀` and `0 < ẑ`,
`((1 + ẑ) (1 + q₀) ẑ / (1 + (1 + q₀) ẑ))² ≤ redshiftLogDenominator q₀ ẑ`, deduced from
`1 - (1 + x)⁻¹ ≤ ln(1 + x)`. -/
theorem le_redshiftLogDenominator {q₀ z_hat : ℝ} (hq : 0 < 1 + q₀) (hz : 0 < z_hat) :
    ((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2 ≤
      redshiftLogDenominator q₀ z_hat := by
  rw [redshiftLogDenominator_def]
  set a := (1 + q₀) * z_hat
  have ha : 0 < a := mul_pos hq hz
  have h1a : 0 < 1 + a := by linarith
  have hlog_lb : a / (1 + a) ≤ Real.log (1 + a) := by
    have h := Real.one_sub_inv_le_log_of_pos h1a
    have hid : 1 - (1 + a)⁻¹ = a / (1 + a) := by
      field_simp [h1a.ne']
      ring
    linarith
  have hlb_pos : 0 < a / (1 + a) := div_pos ha h1a
  have hsq_lb : (a / (1 + a)) ^ 2 ≤ (Real.log (1 + a)) ^ 2 := by
    nlinarith
  have h1z : 0 ≤ (1 + z_hat) ^ 2 := sq_nonneg _
  calc ((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2
      = (1 + z_hat) ^ 2 * (a / (1 + a)) ^ 2 := by
          dsimp only [a]; ring
    _ ≤ (1 + z_hat) ^ 2 * (Real.log (1 + a)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_lb h1z

/-- **Inner cosmological boundary bound on `|δ^{(1)}|`** (`Section 5`, lines 262–265):
at a galaxy cluster boundary (`ẑ = 10⁻⁴`, `q₀ = -0.55`, `Ω^{(FLRW)}_m = 0.3`, density contrast
`|(ρ̂ - ρ) / ρ̂| = 10⁶`), `Eq. 6` implies `|δ^{(1)}| ≥ 10⁻⁵`. -/
theorem cluster_abs_mean_ge
    {rho_flrw rho_phys H₀ delta1 : ℝ}
    (hcontrast : |(rho_flrw - rho_phys) / rho_flrw| = (10 : ℝ) ^ (6 : ℕ))
    (homega_m : omegaMatter rho_flrw H₀ = 3 / 10)
    (h_eq6 : ((rho_flrw - rho_phys) / rho_flrw) * omegaMatter rho_flrw H₀ =
      matterContrastTerm (-55 / 100) ((10 : ℝ) ^ (-4 : ℤ)) delta1) :
    (10 : ℝ) ^ (-5 : ℤ) ≤ |delta1| := by
  set q₀ : ℝ := -55 / 100
  set z_hat : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  have hq : 0 < 1 + q₀ := by norm_num [q₀]
  have hz : 0 < z_hat := by norm_num [z_hat]
  have hden_pos : 0 < redshiftLogDenominator q₀ z_hat := redshiftLogDenominator_pos hq hz
  have hq2_pos : 0 < (1 + q₀) ^ 2 := by norm_num [q₀]
  have h_abs_eq :
      192 * |delta1| * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat =
        (10 : ℝ) ^ (6 : ℕ) * (3 / 10) := by
    have habs := congrArg abs h_eq6
    rw [abs_mul, hcontrast, homega_m, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)] at habs
    rw [matterContrastTerm_def, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 192), abs_of_pos hq2_pos,
      abs_of_pos hden_pos] at habs
    exact habs.symm
  have h_delta1_eq :
      |delta1| =
        ((10 : ℝ) ^ (6 : ℕ) * (3 / 10)) * redshiftLogDenominator q₀ z_hat /
          (192 * (1 + q₀) ^ 2) := by
    have hden_ne : redshiftLogDenominator q₀ z_hat ≠ 0 := hden_pos.ne'
    have h192_ne : 192 * (1 + q₀) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff h192_ne]
    rw [div_eq_iff hden_ne] at h_abs_eq
    linarith
  have hden_lb := le_redshiftLogDenominator hq hz
  rw [h_delta1_eq]
  have hnum_lb :
      ((10 : ℝ) ^ (6 : ℕ) * (3 / 10)) *
          (((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2) /
        (192 * (1 + q₀) ^ 2) ≤
      ((10 : ℝ) ^ (6 : ℕ) * (3 / 10)) * redshiftLogDenominator q₀ z_hat /
        (192 * (1 + q₀) ^ 2) := by
    gcongr
  refine le_trans ?_ hnum_lb
  norm_num [q₀, z_hat]

/-- **Inner cosmological boundary bound on `δ^{(2)}`** (`Section 5`, lines 266–270):
combining `|δ^{(1)}| ≥ 10⁻⁵` with the Cauchy–Schwarz inequality `δ^{(2)} ≥ (δ^{(1)})²` yields
`δ^{(2)} ≥ 10⁻¹⁰`. -/
theorem cluster_meanSq_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 3)
    (D : CelestialSphere E → ℝ) (D_hat : ℝ)
    (hint1 : Integrable (relAreaDistFluctuation D D_hat) (celestialMeasure E))
    (hint2 : Integrable (fun y ↦ (relAreaDistFluctuation D D_hat y) ^ 2) (celestialMeasure E))
    {rho_flrw rho_phys H₀ : ℝ}
    (hcontrast : |(rho_flrw - rho_phys) / rho_flrw| = (10 : ℝ) ^ (6 : ℕ))
    (homega_m : omegaMatter rho_flrw H₀ = 3 / 10)
    (h_eq6 : ((rho_flrw - rho_phys) / rho_flrw) * omegaMatter rho_flrw H₀ =
      matterContrastTerm (-55 / 100) ((10 : ℝ) ^ (-4 : ℤ))
        (skyFluctuationMean E D D_hat)) :
    (10 : ℝ) ^ (-10 : ℤ) ≤ skyFluctuationMeanSq E D D_hat := by
  have h1 := cluster_abs_mean_ge hcontrast homega_m h_eq6
  have hcs := skyFluctuationMean_sq_le_meanSq E D D_hat hdim hint1 hint2
  have hsq : (10 : ℝ) ^ (-10 : ℤ) ≤ (skyFluctuationMean E D D_hat) ^ 2 := by
    have habs_sq : |skyFluctuationMean E D D_hat| ^ 2 = (skyFluctuationMean E D D_hat) ^ 2 :=
      sq_abs _
    have hpow : ((10 : ℝ) ^ (-5 : ℤ)) ^ 2 ≤ |skyFluctuationMean E D D_hat| ^ 2 := by
      gcongr
    have hten : (10 : ℝ) ^ (-10 : ℤ) = ((10 : ℝ) ^ (-5 : ℤ)) ^ 2 := by norm_num
    linarith
  exact le_trans hsq hcs

/-- **Exact fractional dark-energy correction identity (`Eq. 8`)**
(`Section 5`, lines 273–274):
`(Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ) / Ω^{(FLRW)}_Λ` equals
`24 δ^{(2)} (1 + q₀)² / (Ω^{(FLRW)}_Λ (1 + ẑ)² ln²(1 + (1 + q₀) ẑ))`. -/
theorem fractional_omegaLambdaCorr_eq
    {Lambda_flrw Lambda_phys H₀ q₀ z_hat delta2 : ℝ}
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ + darkEnergyCorrTerm q₀ z_hat delta2) :
    (omegaLambda Lambda_flrw H₀ - omegaLambda Lambda_phys H₀) / omegaLambda Lambda_flrw H₀ =
      24 * delta2 * (1 + q₀) ^ 2 /
        (omegaLambda Lambda_flrw H₀ * redshiftLogDenominator q₀ z_hat) := by
  have hcorr : omegaLambda Lambda_flrw H₀ - omegaLambda Lambda_phys H₀ =
      darkEnergyCorrTerm q₀ z_hat delta2 := by
    linarith
  rw [hcorr, darkEnergyCorrTerm_def, div_div, mul_comm (redshiftLogDenominator q₀ z_hat)]

/-- **One-third cosmological constant bound at the inner cosmological boundary (`Eq. 8`)**
(`Section 5`, lines 271–275): at `ẑ = 10⁻⁴`, `q₀ = -0.55`, `Ω^{(FLRW)}_Λ = 0.69`, and
`δ^{(2)} ≥ 10⁻¹⁰`, the inhomogeneity-induced correction accounts for at least one third of the FLRW
dark-energy density parameter: `(Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ) / Ω^{(FLRW)}_Λ ≥ 1 / 3`. -/
theorem fractional_omegaLambdaCorr_ge_one_third
    {Lambda_flrw Lambda_phys H₀ delta2 : ℝ}
    (homega_flrw : omegaLambda Lambda_flrw H₀ = 69 / 100)
    (hdelta2 : (10 : ℝ) ^ (-10 : ℤ) ≤ delta2)
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ +
        darkEnergyCorrTerm (-55 / 100) ((10 : ℝ) ^ (-4 : ℤ)) delta2) :
    (1 : ℝ) / 3 ≤
      (omegaLambda Lambda_flrw H₀ - omegaLambda Lambda_phys H₀) / omegaLambda Lambda_flrw H₀ := by
  set q₀ : ℝ := -55 / 100
  set z_hat : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  rw [fractional_omegaLambdaCorr_eq h_eq7, homega_flrw]
  have hq : 0 < 1 + q₀ := by norm_num [q₀]
  have hz : 0 < z_hat := by norm_num [z_hat]
  have hden_pos : 0 < redshiftLogDenominator q₀ z_hat := redshiftLogDenominator_pos hq hz
  have hden_ub : redshiftLogDenominator q₀ z_hat ≤ (1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2 :=
    redshiftLogDenominator_le hq hz
  have hnum_lb : 24 * (10 : ℝ) ^ (-10 : ℤ) * (1 + q₀) ^ 2 ≤ 24 * delta2 * (1 + q₀) ^ 2 := by
    have hq2 : 0 ≤ (1 + q₀) ^ 2 := sq_nonneg _
    nlinarith
  have hdenom_ub :
      (69 / 100 : ℝ) * redshiftLogDenominator q₀ z_hat ≤
        (69 / 100 : ℝ) * ((1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2) :=
    mul_le_mul_of_nonneg_left hden_ub (by norm_num)
  have hfrac_lb :
      24 * (10 : ℝ) ^ (-10 : ℤ) * (1 + q₀) ^ 2 /
          ((69 / 100 : ℝ) * ((1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2)) ≤
        24 * delta2 * (1 + q₀) ^ 2 / ((69 / 100 : ℝ) * redshiftLogDenominator q₀ z_hat) := by
    apply div_le_div₀ (by positivity) hnum_lb (by positivity) hdenom_ub
  refine le_trans ?_ hfrac_lb
  norm_num [q₀, z_hat]

/-- **Scale-dependence bound at the supercluster scale (`ẑ = 10⁻³`)** (`Section 5`, line 290):
for `q₀ = -0.55`, `ẑ = 10⁻³`, and `δ^{(2)} = 10⁻¹⁰`, the dark-energy correction satisfies
`23 · 10⁻⁴ ≤ Ω^{(corr)}_Λ ≤ 25 · 10⁻⁴` (confirming `Ω^{(corr)}_Λ(ẑ ~ 10⁻³) ~ 10⁻⁴`). -/
theorem supercluster_omegaLambdaCorr_bound
    {Lambda_flrw Lambda_phys H₀ : ℝ}
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ +
        darkEnergyCorrTerm (-55 / 100) ((10 : ℝ) ^ (-3 : ℤ)) ((10 : ℝ) ^ (-10 : ℤ))) :
    23 * (10 : ℝ) ^ (-4 : ℤ) ≤ omegaLambdaCorr Lambda_flrw Lambda_phys H₀ ∧
      omegaLambdaCorr Lambda_flrw Lambda_phys H₀ ≤ 25 * (10 : ℝ) ^ (-4 : ℤ) := by
  set q₀ : ℝ := -55 / 100
  set z_hat : ℝ := (10 : ℝ) ^ (-3 : ℤ)
  set delta2 : ℝ := (10 : ℝ) ^ (-10 : ℤ)
  have hq : 0 < 1 + q₀ := by norm_num [q₀]
  have hz : 0 < z_hat := by norm_num [z_hat]
  have hden_pos : 0 < redshiftLogDenominator q₀ z_hat := redshiftLogDenominator_pos hq hz
  have hden_ub := redshiftLogDenominator_le hq hz
  have hden_lb := le_redshiftLogDenominator hq hz
  rw [omegaLambdaCorr_eq_darkEnergyCorrTerm h_eq7, darkEnergyCorrTerm_def]
  constructor
  · have hstep :
        24 * delta2 * (1 + q₀) ^ 2 / ((1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2) ≤
          24 * delta2 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat := by
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ub
    refine le_trans ?_ hstep
    norm_num [q₀, z_hat, delta2]
  · have hlb_pos :
        0 < ((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2 := by
      positivity
    have hstep :
        24 * delta2 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat ≤
          24 * delta2 * (1 + q₀) ^ 2 /
            (((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2) := by
      exact div_le_div_of_nonneg_left (by positivity) hlb_pos hden_lb
    refine le_trans hstep ?_
    norm_num [q₀, z_hat, delta2]

/-- **Scale-dependence bound at the cosmic homogeneity scale (`ẑ = 10⁻²`, `100 h⁻¹ Mpc`)**
(`Section 5`, line 290): for `q₀ = -0.55`, `ẑ = 10⁻²`, and `δ^{(2)} = 10⁻¹²` (with
`|δ^{(1)}| ~ 10⁻⁶` as fluctuations decay toward homogeneity),
`23 · 10⁻⁸ ≤ Ω^{(corr)}_Λ ≤ 25 · 10⁻⁸` (confirming `Ω^{(corr)}_Λ(ẑ ~ 10⁻²) ~ 10⁻⁸`). -/
theorem homogeneity_omegaLambdaCorr_bound
    {Lambda_flrw Lambda_phys H₀ : ℝ}
    (h_eq7 : omegaLambda Lambda_flrw H₀ =
      omegaLambda Lambda_phys H₀ +
        darkEnergyCorrTerm (-55 / 100) ((10 : ℝ) ^ (-2 : ℤ)) ((10 : ℝ) ^ (-12 : ℤ))) :
    23 * (10 : ℝ) ^ (-8 : ℤ) ≤ omegaLambdaCorr Lambda_flrw Lambda_phys H₀ ∧
      omegaLambdaCorr Lambda_flrw Lambda_phys H₀ ≤ 25 * (10 : ℝ) ^ (-8 : ℤ) := by
  set q₀ : ℝ := -55 / 100
  set z_hat : ℝ := (10 : ℝ) ^ (-2 : ℤ)
  set delta2 : ℝ := (10 : ℝ) ^ (-12 : ℤ)
  have hq : 0 < 1 + q₀ := by norm_num [q₀]
  have hz : 0 < z_hat := by norm_num [z_hat]
  have hden_pos : 0 < redshiftLogDenominator q₀ z_hat := redshiftLogDenominator_pos hq hz
  have hden_ub := redshiftLogDenominator_le hq hz
  have hden_lb := le_redshiftLogDenominator hq hz
  rw [omegaLambdaCorr_eq_darkEnergyCorrTerm h_eq7, darkEnergyCorrTerm_def]
  constructor
  · have hstep :
        24 * delta2 * (1 + q₀) ^ 2 / ((1 + z_hat) ^ 2 * (1 + q₀) ^ 2 * z_hat ^ 2) ≤
          24 * delta2 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat := by
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ub
    refine le_trans ?_ hstep
    norm_num [q₀, z_hat, delta2]
  · have hlb_pos :
        0 < ((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2 := by
      positivity
    have hstep :
        24 * delta2 * (1 + q₀) ^ 2 / redshiftLogDenominator q₀ z_hat ≤
          24 * delta2 * (1 + q₀) ^ 2 /
            (((1 + z_hat) * (1 + q₀) * z_hat / (1 + (1 + q₀) * z_hat)) ^ 2) := by
      exact div_le_div_of_nonneg_left (by positivity) hlb_pos hden_lb
    refine le_trans hstep ?_
    norm_num [q₀, z_hat, delta2]

end PreHomogeneityBounds

end Papers.arxiv_2401_04293
