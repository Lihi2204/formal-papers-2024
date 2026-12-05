module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alcántara-Ávila, Luis Miguel
   García-Raffi, Sergio Hoyas, Martin Oberlack, "Validation of symmetry-induced high moment
   velocity and temperature scaling laws in a turbulent channel flow", arXiv:2401.16047 (v1),
   https://arxiv.org/abs/2401.16047v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2401_16047.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Reynolds Averaging, Two-Point Correlation Limits, and Channel Mean Equations

Formalization of the Reynolds decomposition identities, two-point velocity correlation identities
and one-point coincidence limit, developed turbulent channel mean momentum and thermal energy
equations, and uniform heat flux (UHF) transformed temperature properties from Section 2 of
Alcántara-Ávila, García-Raffi, Hoyas, and Oberlack (`arXiv:2401.16047v1`).

## Main declarations

* `Papers.arxiv_2401_16047.theta_eq_wallAvg_sub_transformedTemp`,
  `Papers.arxiv_2401_16047.coordDeriv_transformedTemp_wallNormal`,
  `Papers.arxiv_2401_16047.coordSecondDeriv_transformedTemp_wallNormal`,
  `Papers.arxiv_2401_16047.transformedTemp_defect_eq`: UHF temperature transformation
  identities and wall-normal scaling equivalence.
* `Papers.arxiv_2401_16047.ensembleAvg_const`,
  `Papers.arxiv_2401_16047.ensembleAvg_ensembleAvg`,
  `Papers.arxiv_2401_16047.ensembleAvg_fluctuation_eq_zero`,
  `Papers.arxiv_2401_16047.ensembleAvg_add`, `Papers.arxiv_2401_16047.ensembleAvg_smul`,
  `Papers.arxiv_2401_16047.ensembleAvg_mul_const_left`,
  `Papers.arxiv_2401_16047.ensembleAvg_mul_const_right`,
  `Papers.arxiv_2401_16047.reynolds_product_decomp`: Reynolds averaging rules.
* `Papers.arxiv_2401_16047.twoPointFluctCorr_eq_sub_mean`,
  `Papers.arxiv_2401_16047.onePointFluctCorr_eq_sub_mean`,
  `Papers.arxiv_2401_16047.tendsto_twoPointInstCorr_zero`,
  `Papers.arxiv_2401_16047.tendsto_twoPointFluctCorr_zero`: two-point correlation relation
  and one-point limit under dominated convergence.
* `Papers.arxiv_2401_16047.HasTimeDerivDominated`,
  `Papers.arxiv_2401_16047.HasSpatialFDerivDominated`,
  `Papers.arxiv_2401_16047.HasSpatialSecondDerivDominated`: dominated parametric
  differentiation predicates proving commutation of `ensembleAvg` with `timeDeriv`, `coordDeriv`,
  and `Δ`.
* `Papers.arxiv_2401_16047.reynoldsStress`, `Papers.arxiv_2401_16047.turbHeatFlux`,
  `Papers.arxiv_2401_16047.IsDevelopedChannelEnsemble`,
  `Papers.arxiv_2401_16047.channel_mean_mom_1`,
  `Papers.arxiv_2401_16047.channel_mean_mom_2`,
  `Papers.arxiv_2401_16047.channel_mean_mom_3`,
  `Papers.arxiv_2401_16047.channel_mean_energy`,
  `Papers.arxiv_2401_16047.exists_nontrivial_developedChannelEnsemble`: mean channel equations
  and a nontrivial Bernoulli-perturbed Poiseuille witness.

## Source correspondence

* `sec2` (`thermal_symmetries_review.tex:138-145`, `\eqref{equation_tranformed_temperature}`):
  UHF transformed temperature identities.
* `sec2` (`thermal_symmetries_review.tex:147-148`): Reynolds averaging identities.
* `sec2` (`thermal_symmetries_review.tex:149-162`, `\eqref{conditions}`,
  `\eqref{mom_1_pro}`–`\eqref{ener_pro}`): developed turbulent channel flow simplifications and
  mean equations.
* `sec2` (`thermal_symmetries_review.tex:166-182`, `\eqref{two_p_corr_ins}`, `\eqref{def1}`):
  two-point correlation decomposition and one-point limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16047

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Set
open TauCeti.PDE
open scoped Gradient Laplacian Topology

/-! ### 1. UHF transformed temperature identities -/

section TransformedTemp

/-- Recovery of the physical temperature from the wall-averaged streamwise temperature and the
UHF transformed temperature: $\Theta = \langle \Theta_w \rangle_{x_3} - \Theta_{tr}$. -/
theorem theta_eq_wallAvg_sub_transformedTemp (thetaWallAvg : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ)
    (x : Vec3) (t : ℝ) :
    theta x t = thetaWallAvg (x 0) - transformedTemp thetaWallAvg theta x t := by
  simp only [transformedTemp_apply]; ring

private lemma differentiableAt_wallAvg_comp {thetaWallAvg : ℝ → ℝ} {x : Vec3}
    (hw : DifferentiableAt ℝ thetaWallAvg (x 0)) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ thetaWallAvg (y 0)) x :=
  hw.comp x (proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt

private lemma coordDeriv_wallAvg_of_ne_zero {thetaWallAvg : ℝ → ℝ} {x : Vec3} {k : Fin 3}
    (hk : k ≠ 0) (hw : DifferentiableAt ℝ thetaWallAvg (x 0)) :
    coordDeriv (fun y : Vec3 ↦ thetaWallAvg (y 0)) k x = 0 := by
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ thetaWallAvg (y 0))
      (deriv thetaWallAvg (x 0) • (proj (𝕜 := ℝ) (0 : Fin 3))) x :=
    hw.hasDerivAt.comp_hasFDerivAt x (proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  rw [coordDeriv_apply, hcomp.fderiv]
  simp [hk.symm]

/-- Any non-streamwise coordinate derivative (`k ≠ 0`) of the UHF transformed temperature is the
negative of the corresponding coordinate derivative of the physical temperature. -/
theorem coordDeriv_transformedTemp_of_ne_zero {thetaWallAvg : ℝ → ℝ}
    {theta : Vec3 → ℝ → ℝ} {x : Vec3} {t : ℝ} {k : Fin 3} (hk : k ≠ 0)
    (hw : DifferentiableAt ℝ thetaWallAvg (x 0))
    (htheta : DifferentiableAt ℝ (fun y ↦ theta y t) x) :
    coordDeriv (fun y ↦ transformedTemp thetaWallAvg theta y t) k x =
      -coordDeriv (fun y ↦ theta y t) k x := by
  have hfun : (fun y ↦ transformedTemp thetaWallAvg theta y t) =
      fun y ↦ thetaWallAvg (y 0) - theta y t := funext fun y ↦ transformedTemp_apply _ _ y t
  rw [hfun, coordDeriv_apply, fderiv_fun_sub (differentiableAt_wallAvg_comp hw) htheta]
  simp only [sub_apply]
  have h0 : fderiv ℝ (fun y : Vec3 ↦ thetaWallAvg (y 0)) x (single k 1) = 0 := by
    simpa only [coordDeriv_apply] using coordDeriv_wallAvg_of_ne_zero hk hw
  rw [h0, zero_sub, coordDeriv_apply]

/-- Wall-normal derivative (`x₂`, index `1`) of the UHF transformed temperature equals the
negative wall-normal derivative of the physical temperature. -/
theorem coordDeriv_transformedTemp_wallNormal {thetaWallAvg : ℝ → ℝ}
    {theta : Vec3 → ℝ → ℝ} {x : Vec3} {t : ℝ}
    (hw : DifferentiableAt ℝ thetaWallAvg (x 0))
    (htheta : DifferentiableAt ℝ (fun y ↦ theta y t) x) :
    coordDeriv (fun y ↦ transformedTemp thetaWallAvg theta y t) 1 x =
      -coordDeriv (fun y ↦ theta y t) 1 x :=
  coordDeriv_transformedTemp_of_ne_zero (by decide) hw htheta

/-- Second wall-normal derivative (`x₂`, index `1`) of the UHF transformed temperature equals the
negative second wall-normal derivative of the physical temperature. -/
theorem coordSecondDeriv_transformedTemp_wallNormal {thetaWallAvg : ℝ → ℝ}
    {theta : Vec3 → ℝ → ℝ} {x : Vec3} {t : ℝ}
    (hw : ∀ᶠ s in 𝓝 (x 0), DifferentiableAt ℝ thetaWallAvg s)
    (htheta : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ theta z t) y) :
    coordSecondDeriv (fun y ↦ transformedTemp thetaWallAvg theta y t) 1 x =
      -coordSecondDeriv (fun y ↦ theta y t) 1 x := by
  have hw_nhds : ∀ᶠ y : Vec3 in 𝓝 x, DifferentiableAt ℝ thetaWallAvg (y 0) :=
    (proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually hw
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ transformedTemp thetaWallAvg theta z t) y (single 1 1))
      =ᶠ[𝓝 x] fun y ↦ -fderiv ℝ (fun z ↦ theta z t) y (single 1 1) := by
    filter_upwards [hw_nhds, htheta] with y hyw hyth
    simpa only [coordDeriv_apply] using coordDeriv_transformedTemp_wallNormal hyw hyth
  rw [coordSecondDeriv_apply, heq.fderiv_eq, fderiv_fun_neg, neg_apply, coordSecondDeriv_apply]

/-- Defect invariance at fixed streamwise coordinate `x 0 = xCl 0`: temperature defects agree up
to sign between the physical temperature and the UHF transformed temperature. -/
theorem transformedTemp_defect_eq (thetaWallAvg : ℝ → ℝ) (theta : Vec3 → ℝ → ℝ)
    {x xCl : Vec3} (hx : x 0 = xCl 0) (t : ℝ) :
    transformedTemp thetaWallAvg theta xCl t - transformedTemp thetaWallAvg theta x t =
      -(theta xCl t - theta x t) := by
  simp only [transformedTemp_apply, hx]; ring

end TransformedTemp

/-! ### 2. Reynolds averaging laws -/

section ReynoldsLaws

variable {Ωp : Type*} [MeasureSpace Ωp] {μ : Measure Ωp}

/-- Ensemble average of a constant field over a probability space equals that constant. -/
theorem ensembleAvg_const [IsProbabilityMeasure μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (c : F) :
    ensembleAvg μ (fun _ ↦ c) = c := by
  rw [ensembleAvg_apply, integral_const]; simp

/-- Idempotence of ensemble averaging over a probability space:
$\overline{\overline{\Phi}} = \overline{\Phi}$. -/
theorem ensembleAvg_ensembleAvg [IsProbabilityMeasure μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : Ωp → F) :
    ensembleAvg μ (fun _ ↦ ensembleAvg μ Φ) = ensembleAvg μ Φ := by
  by_cases hF : CompleteSpace F
  · exact ensembleAvg_const (ensembleAvg μ Φ)
  · simp [ensembleAvg_apply, integral_of_not_completeSpace hF]

/-- Ensemble average of the Reynolds fluctuation $\phi = \Phi - \overline{\Phi}$ vanishes:
$\overline{\phi} = 0$. -/
theorem ensembleAvg_fluctuation_eq_zero [IsProbabilityMeasure μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : Ωp → F} (hΦ : Integrable Φ μ) :
    ensembleAvg μ (fluctuation μ Φ) = 0 := by
  have hfun : fluctuation μ Φ = fun w ↦ Φ w - ensembleAvg μ Φ :=
    funext fun w ↦ fluctuation_apply μ Φ w
  rw [ensembleAvg_apply, hfun, integral_sub hΦ (integrable_const _)]
  have havg : (∫ _ : Ωp, ensembleAvg μ Φ ∂μ) = ensembleAvg μ Φ := by
    simpa only [ensembleAvg_apply] using ensembleAvg_ensembleAvg (μ := μ) Φ
  rw [havg, ← ensembleAvg_apply, sub_self]

/-- Additivity of the ensemble average for integrable fields. -/
theorem ensembleAvg_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ Ψ : Ωp → F} (hΦ : Integrable Φ μ) (hΨ : Integrable Ψ μ) :
    ensembleAvg μ (fun w ↦ Φ w + Ψ w) = ensembleAvg μ Φ + ensembleAvg μ Ψ := by
  simpa only [ensembleAvg_apply] using integral_add hΦ hΨ

/-- Subtracting two integrable fields under the ensemble average. -/
theorem ensembleAvg_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ Ψ : Ωp → F} (hΦ : Integrable Φ μ) (hΨ : Integrable Ψ μ) :
    ensembleAvg μ (fun w ↦ Φ w - Ψ w) = ensembleAvg μ Φ - ensembleAvg μ Ψ := by
  simpa only [ensembleAvg_apply] using integral_sub hΦ hΨ

/-- Scalar homogeneity of the ensemble average. -/
theorem ensembleAvg_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (Φ : Ωp → F) :
    ensembleAvg μ (fun w ↦ c • Φ w) = c • ensembleAvg μ Φ := by
  simpa only [ensembleAvg_apply] using integral_smul c Φ

/-- Pulling a left constant scalar factor out of a real-valued ensemble average. -/
theorem ensembleAvg_mul_const_left (c : ℝ) (A : Ωp → ℝ) :
    ensembleAvg μ (fun w ↦ c * A w) = c * ensembleAvg μ A := by
  simpa only [ensembleAvg_apply] using integral_const_mul c A

/-- Pulling a right constant scalar factor out of a real-valued ensemble average. -/
theorem ensembleAvg_mul_const_right (A : Ωp → ℝ) (c : ℝ) :
    ensembleAvg μ (fun w ↦ A w * c) = ensembleAvg μ A * c := by
  simpa only [ensembleAvg_apply] using integral_mul_const c A

/-- Reynolds decomposition of a product average:
$\overline{A B} = \overline{A}\,\overline{B} + \overline{a b}$, where $a = A - \overline{A}$ and
$b = B - \overline{B}$. -/
theorem reynolds_product_decomp [IsProbabilityMeasure μ] {A B : Ωp → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hAB : Integrable (fun w ↦ A w * B w) μ) :
    ensembleAvg μ (fun w ↦ A w * B w) =
      ensembleAvg μ A * ensembleAvg μ B +
        ensembleAvg μ (fun w ↦ fluctuation μ A w * fluctuation μ B w) := by
  set aBar := ensembleAvg μ A
  set bBar := ensembleAvg μ B
  have h1 : Integrable (fun w ↦ A w * B w - aBar * B w) μ := hAB.sub (hB.const_mul aBar)
  have h2 : Integrable (fun w ↦ bBar * A w - aBar * bBar) μ :=
    (hA.const_mul bBar).sub (integrable_const _)
  have hexpand : (fun w ↦ fluctuation μ A w * fluctuation μ B w) =
      fun w ↦ (A w * B w - aBar * B w) - (bBar * A w - aBar * bBar) := by
    ext w; rw [fluctuation_apply, fluctuation_apply]; ring
  rw [hexpand, ensembleAvg_sub h1 h2, ensembleAvg_sub hAB (hB.const_mul aBar),
    ensembleAvg_sub (hA.const_mul bBar) (integrable_const _),
    ensembleAvg_mul_const_left, ensembleAvg_mul_const_left, ensembleAvg_const]
  change ensembleAvg μ (fun w ↦ A w * B w) =
    aBar * bBar +
      ((ensembleAvg μ (fun w ↦ A w * B w) - aBar * bBar) - (bBar * aBar - aBar * bBar))
  ring

end ReynoldsLaws

/-! ### 3. Two-point correlation identities and one-point limit -/

section TwoPointCorrelations

variable {Ωp : Type*} [MeasureSpace Ωp] {μ : Measure Ωp}

/-- Relation between the two-point fluctuation correlation $R_{ij}$ and the two-point
instantaneous correlation $H_{ij}$:
$R_{ij}(x, r, t) = H_{ij}(x, r, t) - \overline{U_i}(x, t)\,\overline{U_j}(x + r, t)$. -/
theorem twoPointFluctCorr_eq_sub_mean [IsProbabilityMeasure μ]
    {u : Ωp → Vec3 → ℝ → Vec3} {i j : Fin 3} {x r : Vec3} {t : ℝ}
    (hu_i : Integrable (fun w ↦ u w x t i) μ)
    (hu_j : Integrable (fun w ↦ u w (x + r) t j) μ)
    (hu_ij : Integrable (fun w ↦ u w x t i * u w (x + r) t j) μ) :
    twoPointFluctCorr μ u i j x r t =
      twoPointInstCorr μ u i j x r t -
        (ensembleAvg μ fun w ↦ u w x t i) * (ensembleAvg μ fun w ↦ u w (x + r) t j) := by
  have hdecomp := reynolds_product_decomp hu_i hu_j hu_ij
  rw [twoPointFluctCorr_apply, twoPointInstCorr_apply]
  linarith

/-- One-point fluctuation correlation identity at zero separation $r = 0$:
$R^0_{ij}(x, t) = H^0_{ij}(x, t) - \overline{U_i}(x, t)\,\overline{U_j}(x, t)$. -/
theorem onePointFluctCorr_eq_sub_mean [IsProbabilityMeasure μ]
    {u : Ωp → Vec3 → ℝ → Vec3} {i j : Fin 3} {x : Vec3} {t : ℝ}
    (hu_i : Integrable (fun w ↦ u w x t i) μ)
    (hu_j : Integrable (fun w ↦ u w x t j) μ)
    (hu_ij : Integrable (fun w ↦ u w x t i * u w x t j) μ) :
    onePointFluctCorr μ u i j x t =
      onePointInstCorr μ u i j x t -
        (ensembleAvg μ fun w ↦ u w x t i) * (ensembleAvg μ fun w ↦ u w x t j) := by
  have h := twoPointFluctCorr_eq_sub_mean (r := 0) hu_i (by simpa using hu_j)
    (by simpa using hu_ij)
  simpa [onePointFluctCorr_apply, onePointInstCorr_apply] using h

/-- One-point limit of the two-point instantaneous velocity correlation tensor:
$\lim_{r \to 0} H_{ij}(x, r, t) = H^0_{ij}(x, t)$ under continuity in $r$ at $0$ and
dominated integrability near $r = 0$. -/
theorem tendsto_twoPointInstCorr_zero {u : Ωp → Vec3 → ℝ → Vec3}
    {i j : Fin 3} {x : Vec3} {t : ℝ} {bound : Ωp → ℝ}
    (hmeas_i : AEStronglyMeasurable (fun w ↦ u w x t i) μ)
    (hmeas_j : ∀ᶠ r in 𝓝 (0 : Vec3), AEStronglyMeasurable (fun w ↦ u w (x + r) t j) μ)
    (hcont : ∀ᵐ w ∂μ, ContinuousAt (fun r ↦ u w (x + r) t j) 0)
    (hb_int : Integrable bound μ)
    (hb_le : ∀ᶠ r in 𝓝 (0 : Vec3), ∀ᵐ w ∂μ, ‖u w x t i * u w (x + r) t j‖ ≤ bound w) :
    Tendsto (fun r ↦ twoPointInstCorr μ u i j x r t) (𝓝 0)
      (𝓝 (onePointInstCorr μ u i j x t)) := by
  simp_rw [twoPointInstCorr_apply, onePointInstCorr_apply, twoPointInstCorr_apply,
    ensembleAvg_apply]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ hb_le hb_int ?_
  · exact hmeas_j.mono fun r hr ↦ hmeas_i.mul hr
  · filter_upwards [hcont] with w hw
    simpa only [add_zero] using (tendsto_const_nhds.mul hw.tendsto)

/-- One-point limit of the two-point velocity fluctuation correlation tensor:
$\lim_{r \to 0} R_{ij}(x, r, t) = R^0_{ij}(x, t)$ under continuity in $r$ at $0$ and
dominated integrability near $r = 0$. -/
theorem tendsto_twoPointFluctCorr_zero [IsProbabilityMeasure μ] {u : Ωp → Vec3 → ℝ → Vec3}
    {i j : Fin 3} {x : Vec3} {t : ℝ} {boundJ bound : Ωp → ℝ}
    (hu_i : Integrable (fun w ↦ u w x t i) μ)
    (hmeas_j : ∀ᶠ r in 𝓝 (0 : Vec3), AEStronglyMeasurable (fun w ↦ u w (x + r) t j) μ)
    (hcont : ∀ᵐ w ∂μ, ContinuousAt (fun r ↦ u w (x + r) t j) 0)
    (hbJ_int : Integrable boundJ μ)
    (hbJ_le : ∀ᶠ r in 𝓝 (0 : Vec3), ∀ᵐ w ∂μ, ‖u w (x + r) t j‖ ≤ boundJ w)
    (hb_int : Integrable bound μ)
    (hb_le : ∀ᶠ r in 𝓝 (0 : Vec3), ∀ᵐ w ∂μ, ‖u w x t i * u w (x + r) t j‖ ≤ bound w) :
    Tendsto (fun r ↦ twoPointFluctCorr μ u i j x r t) (𝓝 0)
      (𝓝 (onePointFluctCorr μ u i j x t)) := by
  have hinst := tendsto_twoPointInstCorr_zero hu_i.aestronglyMeasurable hmeas_j hcont hb_int hb_le
  have hmean_j : Tendsto (fun r ↦ ensembleAvg μ fun w ↦ u w (x + r) t j) (𝓝 0)
      (𝓝 (ensembleAvg μ fun w ↦ u w (x + 0) t j)) := by
    simp_rw [ensembleAvg_apply]
    refine tendsto_integral_filter_of_dominated_convergence boundJ hmeas_j hbJ_le hbJ_int ?_
    filter_upwards [hcont] with w hw
    exact hw.tendsto
  have hrhs := hinst.sub ((tendsto_const_nhds (x := ensembleAvg μ fun w ↦ u w x t i)).mul hmean_j)
  have heq : (fun r ↦ twoPointFluctCorr μ u i j x r t) =ᶠ[𝓝 (0 : Vec3)]
      fun r ↦ twoPointInstCorr μ u i j x r t -
        (ensembleAvg μ fun w ↦ u w x t i) * (ensembleAvg μ fun w ↦ u w (x + r) t j) := by
    filter_upwards [hmeas_j, hbJ_le, hb_le] with r hmr hbrJ hbr
    exact twoPointFluctCorr_eq_sub_mean hu_i (hbJ_int.mono' hmr hbrJ)
      (hb_int.mono' (hu_i.aestronglyMeasurable.mul hmr) hbr)
  have h0_eq : onePointFluctCorr μ u i j x t = onePointInstCorr μ u i j x t -
      (ensembleAvg μ fun w ↦ u w x t i) * (ensembleAvg μ fun w ↦ u w (x + 0) t j) := by
    rw [onePointFluctCorr_apply, onePointInstCorr_apply]
    exact twoPointFluctCorr_eq_sub_mean hu_i
      (hbJ_int.mono' hmeas_j.self_of_nhds hbJ_le.self_of_nhds)
      (hb_int.mono' (hu_i.aestronglyMeasurable.mul hmeas_j.self_of_nhds) hb_le.self_of_nhds)
  rw [h0_eq]
  exact hrhs.congr' heq.symm

end TwoPointCorrelations

/-! ### 4. Dominated differentiation under ensemble averaging -/

section ParametricEnsemble

variable {Ωp : Type*} [MeasureSpace Ωp] {μ : Measure Ωp}

private lemma aestronglyMeasurable_deriv_of_nhds {f : Ωp → ℝ → ℝ} {t : ℝ}
    (hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun w ↦ f w s) μ)
    (hdiff : ∀ᵐ w ∂μ, DifferentiableAt ℝ (f w) t) :
    AEStronglyMeasurable (fun w ↦ deriv (f w) t) μ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmeas
  let sSeq : ℕ → ℝ := fun n ↦ t + δ / (2 * ((n : ℝ) + 1))
  have hs_mem : ∀ n : ℕ, sSeq n ∈ Metric.ball t δ := fun n ↦ by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    simp only [sSeq, add_sub_cancel_left]
    have hpos : 0 < δ / (2 * ((n : ℝ) + 1)) := by positivity
    rw [abs_of_pos hpos, div_lt_iff₀ (by positivity)]
    nlinarith
  have hs_ne : ∀ n : ℕ, sSeq n ≠ t := fun n ↦ by
    have hpos : 0 < δ / (2 * ((n : ℝ) + 1)) := by positivity
    simp only [sSeq, ne_eq, add_eq_left]; exact hpos.ne'
  have hs_tend : Tendsto sSeq atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ ↦ δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    simpa [sSeq] using tendsto_const_nhds.add h0
  have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun w ↦ (sSeq n - t)⁻¹ * (f w (sSeq n) - f w t)) μ := fun n ↦
    ((hball (hs_mem n)).sub (hball (Metric.mem_ball_self hδ))).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas ?_
  filter_upwards [hdiff] with w hw
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hw.hasDerivAt).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
      (Filter.Eventually.of_forall fun n ↦ hs_ne n))
  simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul] using hslope

private lemma vec3_clm_eq_sum_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec3 →L[ℝ] E) :
    L = ∑ k : Fin 3, (proj (𝕜 := ℝ) k).smulRight (L (single k 1)) := by
  ext v
  have hv : v = ∑ k : Fin 3, v k • single k (1 : ℝ) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm.trans (by simp)
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

private lemma aestronglyMeasurable_fderiv_of_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Ωp → Vec3 → E} {x : Vec3}
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun w ↦ f w y) μ)
    (hdiff : ∀ᵐ w ∂μ, DifferentiableAt ℝ (f w) x) :
    AEStronglyMeasurable (fun w ↦ fderiv ℝ (f w) x) μ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmeas
  have hdir : ∀ k : Fin 3, AEStronglyMeasurable (fun w ↦ fderiv ℝ (f w) x (single k 1)) μ := by
    intro k
    let c : ℕ → ℝ := fun n ↦ δ / (2 * ((n : ℝ) + 1))
    let ySeq : ℕ → Vec3 := fun n ↦ x + c n • single k (1 : ℝ)
    have hnorm_single : ‖single k (1 : ℝ)‖ = 1 := by simp
    have hy_mem : ∀ n : ℕ, ySeq n ∈ Metric.ball x δ := fun n ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [ySeq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnorm_single, mul_one]
      have hpos : 0 < c n := by dsimp [c]; positivity
      rw [abs_of_pos hpos, div_lt_iff₀ (by positivity)]
      nlinarith
    have hc_tend : Tendsto c atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n ↦ by
          change 0 < δ / (2 * ((n : ℝ) + 1)); positivity)
      exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun w ↦ (c n)⁻¹ • (f w (ySeq n) - f w x)) μ := fun n ↦
      ((hball (hy_mem n)).sub (hball (Metric.mem_ball_self hδ))).const_smul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas ?_
    filter_upwards [hdiff] with w hw
    have hline := hw.hasFDerivAt.hasLineDerivAt (single k (1 : ℝ))
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f w (x + t • single k 1) - f w x)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (f w) x (single k 1))) := by
      have hs : Tendsto (fun t : ℝ ↦ slope (fun s ↦ f w (x + s • single k 1)) 0 t) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ (f w) x (single k 1))) := hasDerivAt_iff_tendsto_slope.mp hline
      simpa only [slope_def_module, vsub_eq_sub, sub_zero, zero_smul, add_zero] using hs
    exact htend.comp (hc_tend.mono_right (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
  have heq : (fun w ↦ fderiv ℝ (f w) x) =
      fun w ↦ ∑ k : Fin 3, (proj (𝕜 := ℝ) k).smulRight (fderiv ℝ (f w) x (single k 1)) :=
    funext fun w ↦ vec3_clm_eq_sum_proj (fderiv ℝ (f w) x)
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  let smulL : E →L[ℝ] Vec3 →L[ℝ] E := ContinuousLinearMap.smulRightL ℝ Vec3 E (proj (𝕜 := ℝ) k)
  exact smulL.continuous.comp_aestronglyMeasurable (hdir k)

/-- Local dominated-integrability condition justifying differentiation under `ensembleAvg` with
respect to time on `I`. -/
def HasTimeDerivDominated (μ : Measure Ωp) (I : Set ℝ) (f : Ωp → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∃ s ∈ 𝓝 t, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
    (∀ r ∈ s, AEStronglyMeasurable (fun w ↦ f w r) μ) ∧ Integrable (fun w ↦ f w t) μ ∧
    ∀ᵐ w ∂μ, ∀ r ∈ s, DifferentiableAt ℝ (f w) r ∧ ‖deriv (f w) r‖ ≤ bound w

lemma hasTimeDerivDominated_def (μ : Measure Ωp) (I : Set ℝ) (f : Ωp → ℝ → ℝ) :
    HasTimeDerivDominated μ I f = (∀ t ∈ I, ∃ s ∈ 𝓝 t, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
      (∀ r ∈ s, AEStronglyMeasurable (fun w ↦ f w r) μ) ∧ Integrable (fun w ↦ f w t) μ ∧
      ∀ᵐ w ∂μ, ∀ r ∈ s, DifferentiableAt ℝ (f w) r ∧ ‖deriv (f w) r‖ ≤ bound w) := by rfl

@[grind =]
lemma hasTimeDerivDominated_iff {μ : Measure Ωp} {I : Set ℝ} {f : Ωp → ℝ → ℝ} :
    HasTimeDerivDominated μ I f ↔ ∀ t ∈ I, ∃ s ∈ 𝓝 t, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
      (∀ r ∈ s, AEStronglyMeasurable (fun w ↦ f w r) μ) ∧ Integrable (fun w ↦ f w t) μ ∧
      ∀ᵐ w ∂μ, ∀ r ∈ s, DifferentiableAt ℝ (f w) r ∧ ‖deriv (f w) r‖ ≤ bound w := by exact Iff.rfl

/-- Differentiation of `ensembleAvg μ (fun w ↦ f w r)` in time at `t ∈ I` under
`HasTimeDerivDominated`. -/
theorem HasTimeDerivDominated.hasDerivAt_ensembleAvg {I : Set ℝ} {f : Ωp → ℝ → ℝ}
    (hf : HasTimeDerivDominated μ I f) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun w ↦ deriv (f w) t) μ ∧
      HasDerivAt (fun r ↦ ensembleAvg μ (fun w ↦ f w r))
        (ensembleAvg μ (fun w ↦ deriv (f w) t)) t := by
  obtain ⟨s, hs, bound, hb_int, hmeas, hf_int, hbound⟩ := (hasTimeDerivDominated_iff.mp hf) t ht
  have hmeas_nhds := Filter.eventually_of_mem hs hmeas
  have hderiv_meas := aestronglyMeasurable_deriv_of_nhds hmeas_nhds
    (hbound.mono fun w hw ↦ (hw t (mem_of_mem_nhds hs)).1)
  simpa only [ensembleAvg_apply] using hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hmeas_nhds hf_int hderiv_meas (hbound.mono fun w hw r hr ↦ (hw r hr).2) hb_int
    (hbound.mono fun w hw r hr ↦ (hw r hr).1.hasDerivAt)

/-- Commutation of `deriv` with `ensembleAvg` under `HasTimeDerivDominated`. -/
theorem HasTimeDerivDominated.deriv_ensembleAvg {I : Set ℝ} {f : Ωp → ℝ → ℝ}
    (hf : HasTimeDerivDominated μ I f) {t : ℝ} (ht : t ∈ I) :
    deriv (fun r ↦ ensembleAvg μ (fun w ↦ f w r)) t = ensembleAvg μ (fun w ↦ deriv (f w) t) :=
  (hf.hasDerivAt_ensembleAvg ht).2.deriv

/-- Local dominated-integrability condition justifying first-order spatial Fréchet
differentiation under `ensembleAvg` on `Ω ⊆ Vec3`. -/
def HasSpatialFDerivDominated (μ : Measure Ωp) (Ω : Set Vec3) (f : Ωp → Vec3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ s ∈ 𝓝 x, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
    (∀ y ∈ s, AEStronglyMeasurable (fun w ↦ f w y) μ) ∧ Integrable (fun w ↦ f w x) μ ∧
    ∀ᵐ w ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (f w) y ∧ ‖fderiv ℝ (f w) y‖ ≤ bound w

lemma hasSpatialFDerivDominated_def (μ : Measure Ωp) (Ω : Set Vec3) (f : Ωp → Vec3 → ℝ) :
    HasSpatialFDerivDominated μ Ω f = (∀ x ∈ Ω, ∃ s ∈ 𝓝 x, ∃ bound : Ωp → ℝ,
      Integrable bound μ ∧ (∀ y ∈ s, AEStronglyMeasurable (fun w ↦ f w y) μ) ∧
      Integrable (fun w ↦ f w x) μ ∧
      ∀ᵐ w ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (f w) y ∧ ‖fderiv ℝ (f w) y‖ ≤ bound w) := by rfl

@[grind =]
lemma hasSpatialFDerivDominated_iff {μ : Measure Ωp} {Ω : Set Vec3} {f : Ωp → Vec3 → ℝ} :
    HasSpatialFDerivDominated μ Ω f ↔ ∀ x ∈ Ω, ∃ s ∈ 𝓝 x, ∃ bound : Ωp → ℝ,
      Integrable bound μ ∧ (∀ y ∈ s, AEStronglyMeasurable (fun w ↦ f w y) μ) ∧
      Integrable (fun w ↦ f w x) μ ∧
      ∀ᵐ w ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (f w) y ∧ ‖fderiv ℝ (f w) y‖ ≤ bound w := by
  exact Iff.rfl

/-- Integrability of `fun w ↦ f w x` for `x ∈ Ω` under `HasSpatialFDerivDominated`. -/
theorem HasSpatialFDerivDominated.integrable {Ω : Set Vec3} {f : Ωp → Vec3 → ℝ}
    (hf : HasSpatialFDerivDominated μ Ω f) {x : Vec3} (hx : x ∈ Ω) :
    Integrable (fun w ↦ f w x) μ := by
  obtain ⟨_, _, _, _, _, hint, _⟩ := (hasSpatialFDerivDominated_iff.mp hf) x hx
  exact hint

/-- Spatial Fréchet differentiation under `ensembleAvg` at `x ∈ Ω` under
`HasSpatialFDerivDominated`. -/
theorem HasSpatialFDerivDominated.hasFDerivAt_ensembleAvg {Ω : Set Vec3} {f : Ωp → Vec3 → ℝ}
    (hf : HasSpatialFDerivDominated μ Ω f) {x : Vec3} (hx : x ∈ Ω) :
    Integrable (fun w ↦ fderiv ℝ (f w) x) μ ∧
      HasFDerivAt (fun y ↦ ensembleAvg μ (fun w ↦ f w y))
        (ensembleAvg μ (fun w ↦ fderiv ℝ (f w) x)) x := by
  obtain ⟨s, hs, bound, hb_int, hmeas, hf_int, hbound⟩ :=
    (hasSpatialFDerivDominated_iff.mp hf) x hx
  have hmeas_nhds := Filter.eventually_of_mem hs hmeas
  have hfderiv_meas := aestronglyMeasurable_fderiv_of_nhds hmeas_nhds
    (hbound.mono fun w hw ↦ (hw x (mem_of_mem_nhds hs)).1)
  have hfderiv_int := hb_int.mono' hfderiv_meas
    (hbound.mono fun w hw ↦ (hw x (mem_of_mem_nhds hs)).2)
  refine ⟨hfderiv_int, ?_⟩
  simpa only [ensembleAvg_apply] using hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    hmeas_nhds hf_int hfderiv_meas (hbound.mono fun w hw y hy ↦ (hw y hy).2) hb_int
    (hbound.mono fun w hw y hy ↦ (hw y hy).1.hasFDerivAt)

/-- Integrability of `coordDeriv (f w) k x` under `HasSpatialFDerivDominated`. -/
theorem HasSpatialFDerivDominated.integrable_coordDeriv {Ω : Set Vec3} {f : Ωp → Vec3 → ℝ}
    (hf : HasSpatialFDerivDominated μ Ω f) {x : Vec3} (hx : x ∈ Ω) (k : Fin 3) :
    Integrable (fun w ↦ coordDeriv (f w) k x) μ := by
  have hint := (hf.hasFDerivAt_ensembleAvg hx).1
  simpa only [coordDeriv_apply, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ (single k (1 : ℝ))).integrable_comp hint

/-- Commutation of `coordDeriv` with `ensembleAvg` under `HasSpatialFDerivDominated`. -/
theorem HasSpatialFDerivDominated.coordDeriv_ensembleAvg {Ω : Set Vec3} {f : Ωp → Vec3 → ℝ}
    (hf : HasSpatialFDerivDominated μ Ω f) {x : Vec3} (hx : x ∈ Ω) (k : Fin 3) :
    coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ f w y)) k x =
      ensembleAvg μ (fun w ↦ coordDeriv (f w) k x) := by
  obtain ⟨hint, hfd⟩ := hf.hasFDerivAt_ensembleAvg hx
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (single k (1 : ℝ))).integral_comp_comm hint
  simp only [ContinuousLinearMap.apply_apply] at hcomm
  rw [coordDeriv_apply, hfd.fderiv, ensembleAvg_apply, ← hcomm]
  simp only [coordDeriv_apply, ensembleAvg_apply]

/-- Local dominated-integrability condition justifying second-order spatial differentiation and
Laplacian commutation under `ensembleAvg` on `Ω ⊆ Vec3`. -/
def HasSpatialSecondDerivDominated (μ : Measure Ωp) (Ω : Set Vec3) (f : Ωp → Vec3 → ℝ) : Prop :=
  HasSpatialFDerivDominated μ Ω f ∧
    ∀ x ∈ Ω, ∃ s ∈ 𝓝 x, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
      ∀ᵐ w ∂μ, ∀ y ∈ s,
        DifferentiableAt ℝ (fderiv ℝ (f w)) y ∧ ‖fderiv ℝ (fderiv ℝ (f w)) y‖ ≤ bound w

lemma hasSpatialSecondDerivDominated_def (μ : Measure Ωp) (Ω : Set Vec3) (f : Ωp → Vec3 → ℝ) :
    HasSpatialSecondDerivDominated μ Ω f = (HasSpatialFDerivDominated μ Ω f ∧
      ∀ x ∈ Ω, ∃ s ∈ 𝓝 x, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
        ∀ᵐ w ∂μ, ∀ y ∈ s,
          DifferentiableAt ℝ (fderiv ℝ (f w)) y ∧
            ‖fderiv ℝ (fderiv ℝ (f w)) y‖ ≤ bound w) := by rfl

@[grind =]
lemma hasSpatialSecondDerivDominated_iff {μ : Measure Ωp} {Ω : Set Vec3} {f : Ωp → Vec3 → ℝ} :
    HasSpatialSecondDerivDominated μ Ω f ↔ HasSpatialFDerivDominated μ Ω f ∧
      ∀ x ∈ Ω, ∃ s ∈ 𝓝 x, ∃ bound : Ωp → ℝ, Integrable bound μ ∧
        ∀ᵐ w ∂μ, ∀ y ∈ s,
          DifferentiableAt ℝ (fderiv ℝ (f w)) y ∧ ‖fderiv ℝ (fderiv ℝ (f w)) y‖ ≤ bound w := by
  exact Iff.rfl

/-- Second spatial Fréchet differentiation under `ensembleAvg` at `x ∈ Ω` when `Ω` is open. -/
theorem HasSpatialSecondDerivDominated.hasFDerivAt_fderiv_ensembleAvg {Ω : Set Vec3}
    (hΩ : IsOpen Ω) {f : Ωp → Vec3 → ℝ} (hf : HasSpatialSecondDerivDominated μ Ω f)
    {x : Vec3} (hx : x ∈ Ω) :
    Integrable (fun w ↦ fderiv ℝ (fderiv ℝ (f w)) x) μ ∧
      HasFDerivAt (fderiv ℝ (fun y ↦ ensembleAvg μ (fun w ↦ f w y)))
        (ensembleAvg μ (fun w ↦ fderiv ℝ (fderiv ℝ (f w)) x)) x := by
  obtain ⟨hf1, hf2⟩ := hasSpatialSecondDerivDominated_iff.mp hf
  obtain ⟨s, hs, bound, hb_int, hbound⟩ := hf2 x hx
  have hΩs : Ω ∩ s ∈ 𝓝 x := Filter.inter_mem (hΩ.mem_nhds hx) hs
  have hmeas_fd : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun w ↦ fderiv ℝ (f w) y) μ :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
      (hf1.hasFDerivAt_ensembleAvg hy).1.aestronglyMeasurable
  have hfd_int_x := (hf1.hasFDerivAt_ensembleAvg hx).1
  have hmeas2_x := aestronglyMeasurable_fderiv_of_nhds hmeas_fd
    (hbound.mono fun w hw ↦ (hw x (mem_of_mem_nhds hs)).1)
  have hint2_x := hb_int.mono' hmeas2_x (hbound.mono fun w hw ↦ (hw x (mem_of_mem_nhds hs)).2)
  have hderiv_avg := hasFDerivAt_integral_of_dominated_of_fderiv_le hΩs hmeas_fd hfd_int_x
    hmeas2_x (hbound.mono fun w hw y hy ↦ (hw y hy.2).2) hb_int
    (hbound.mono fun w hw y hy ↦ (hw y hy.2).1.hasFDerivAt)
  have heq : fderiv ℝ (fun y ↦ ensembleAvg μ (fun w ↦ f w y)) =ᶠ[𝓝 x]
      fun y ↦ ∫ w, fderiv ℝ (f w) y ∂μ :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ by
      simpa only [ensembleAvg_apply] using (hf1.hasFDerivAt_ensembleAvg hy).2.fderiv
  refine ⟨hint2_x, ?_⟩
  simpa only [ensembleAvg_apply] using hderiv_avg.congr_of_eventuallyEq heq

/-- Integrability of `Δ (f w) x` and commutation of `Δ` with `ensembleAvg` on open `Ω`. -/
theorem HasSpatialSecondDerivDominated.laplacian_ensembleAvg {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {f : Ωp → Vec3 → ℝ} (hf : HasSpatialSecondDerivDominated μ Ω f) {x : Vec3} (hx : x ∈ Ω) :
    Integrable (fun w ↦ Δ (f w) x) μ ∧
      Δ (fun y ↦ ensembleAvg μ (fun w ↦ f w y)) x = ensembleAvg μ (fun w ↦ Δ (f w) x) := by
  obtain ⟨hint2, hfd2⟩ := hf.hasFDerivAt_fderiv_ensembleAvg hΩ hx
  have hint_lap : Integrable (fun w ↦ Δ (f w) x) μ := by
    simpa only [Function.comp_def, TauCeti.laplacian_eq_traceL] using
      (TauCeti.traceL (E := Vec3) (F := ℝ)).integrable_comp hint2
  refine ⟨hint_lap, ?_⟩
  rw [TauCeti.laplacian_eq_traceL, hfd2.fderiv, ensembleAvg_apply,
    ← (TauCeti.traceL (E := Vec3) (F := ℝ)).integral_comp_comm hint2]
  simp only [ensembleAvg_apply, TauCeti.laplacian_eq_traceL]

end ParametricEnsemble

/-! ### 5. Developed turbulent channel mean equations -/

section ChannelMeanEquations

variable {Ωp : Type*} [MeasureSpace Ωp] {μ : Measure Ωp}

/-- One-point Reynolds stress component
$\overline{u_i u_j}(x, t) = \overline{u_i(x, t) u_j(x, t)}$. -/
def reynoldsStress (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) : ℝ :=
  ensembleAvg μ fun w ↦
    fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ u w' x t j) w

lemma reynoldsStress_def (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) :
    reynoldsStress μ u i j x t = ensembleAvg μ fun w ↦
      fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ u w' x t j) w := by rfl

@[simp, grind =]
lemma reynoldsStress_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) :
    reynoldsStress μ u i j x t = ensembleAvg μ fun w ↦
      fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ u w' x t j) w := by rfl

/-- Equality between `reynoldsStress` and `onePointFluctCorr`. -/
theorem reynoldsStress_eq_onePointFluctCorr (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (i j : Fin 3) (x : Vec3) (t : ℝ) :
    reynoldsStress μ u i j x t = onePointFluctCorr μ u i j x t := by
  simp [reynoldsStress_apply, onePointFluctCorr_apply, twoPointFluctCorr_apply]

/-- One-point turbulent heat flux component
$\overline{u_i \theta}(x, t) = \overline{u_i(x, t) \theta(x, t)}$. -/
def turbHeatFlux (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3) (theta : Ωp → Vec3 → ℝ → ℝ)
    (i : Fin 3) (x : Vec3) (t : ℝ) : ℝ :=
  ensembleAvg μ fun w ↦
    fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ theta w' x t) w

lemma turbHeatFlux_def (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (theta : Ωp → Vec3 → ℝ → ℝ) (i : Fin 3) (x : Vec3) (t : ℝ) :
    turbHeatFlux μ u theta i x t = ensembleAvg μ fun w ↦
      fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ theta w' x t) w := by rfl

@[simp, grind =]
lemma turbHeatFlux_apply (μ : Measure Ωp) (u : Ωp → Vec3 → ℝ → Vec3)
    (theta : Ωp → Vec3 → ℝ → ℝ) (i : Fin 3) (x : Vec3) (t : ℝ) :
    turbHeatFlux μ u theta i x t = ensembleAvg μ fun w ↦
      fluctuation μ (fun w' ↦ u w' x t i) w * fluctuation μ (fun w' ↦ theta w' x t) w := by rfl

/-- Ensemble of classical incompressible fluid–thermal solutions satisfying the developed
turbulent channel flow symmetry conditions and dominated-differentiation bounds on `I × Ω`. -/
def IsDevelopedChannelEnsemble (μ : Measure Ωp) (nu alpha : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ)
    (u1Mean thetaMean : ℝ → ℝ) (pMean : ℝ → ℝ → ℝ)
    (tau : Fin 3 → Fin 3 → ℝ → ℝ) (qTheta : Fin 3 → ℝ → ℝ) : Prop :=
  IsOpen I ∧ IsOpen Ω ∧
  (∀ w : Ωp, IsClassicalChannelSystem nu alpha I Ω (u w) (p w) (theta w)) ∧
  (∀ x ∈ Ω, ∀ t ∈ I,
    ensembleAvg μ (fun w ↦ u w x t 0) = u1Mean (x 1) ∧
    ensembleAvg μ (fun w ↦ u w x t 1) = 0 ∧
    ensembleAvg μ (fun w ↦ u w x t 2) = 0 ∧
    ensembleAvg μ (fun w ↦ p w x t) = pMean (x 0) (x 1) ∧
    ensembleAvg μ (fun w ↦ theta w x t) = thetaMean (x 1) ∧
    (∀ i j : Fin 3, reynoldsStress μ u i j x t = tau i j (x 1)) ∧
    (∀ i : Fin 3, turbHeatFlux μ u theta i x t = qTheta i (x 1))) ∧
  (∀ x ∈ Ω, ∀ i : Fin 3, HasTimeDerivDominated μ I (fun w s ↦ u w x s i)) ∧
  (∀ x ∈ Ω, HasTimeDerivDominated μ I (fun w s ↦ theta w x s)) ∧
  (∀ t ∈ I, ∀ i : Fin 3, HasSpatialSecondDerivDominated μ Ω (fun w y ↦ u w y t i)) ∧
  (∀ t ∈ I, HasSpatialSecondDerivDominated μ Ω (fun w y ↦ theta w y t)) ∧
  (∀ t ∈ I, HasSpatialFDerivDominated μ Ω (fun w y ↦ p w y t)) ∧
  (∀ t ∈ I, ∀ i k : Fin 3, HasSpatialFDerivDominated μ Ω (fun w y ↦ u w y t i * u w y t k)) ∧
  (∀ t ∈ I, ∀ k : Fin 3, HasSpatialFDerivDominated μ Ω (fun w y ↦ theta w y t * u w y t k))

lemma isDevelopedChannelEnsemble_def (μ : Measure Ωp) (nu alpha : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ)
    (u1Mean thetaMean : ℝ → ℝ) (pMean : ℝ → ℝ → ℝ)
    (tau : Fin 3 → Fin 3 → ℝ → ℝ) (qTheta : Fin 3 → ℝ → ℝ) :
    IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta =
      (IsOpen I ∧ IsOpen Ω ∧
      (∀ w : Ωp, IsClassicalChannelSystem nu alpha I Ω (u w) (p w) (theta w)) ∧
      (∀ x ∈ Ω, ∀ t ∈ I, ensembleAvg μ (fun w ↦ u w x t 0) = u1Mean (x 1) ∧
        ensembleAvg μ (fun w ↦ u w x t 1) = 0 ∧ ensembleAvg μ (fun w ↦ u w x t 2) = 0 ∧
        ensembleAvg μ (fun w ↦ p w x t) = pMean (x 0) (x 1) ∧
        ensembleAvg μ (fun w ↦ theta w x t) = thetaMean (x 1) ∧
        (∀ i j : Fin 3, reynoldsStress μ u i j x t = tau i j (x 1)) ∧
        (∀ i : Fin 3, turbHeatFlux μ u theta i x t = qTheta i (x 1))) ∧
      (∀ x ∈ Ω, ∀ i : Fin 3, HasTimeDerivDominated μ I (fun w s ↦ u w x s i)) ∧
      (∀ x ∈ Ω, HasTimeDerivDominated μ I (fun w s ↦ theta w x s)) ∧
      (∀ t ∈ I, ∀ i : Fin 3, HasSpatialSecondDerivDominated μ Ω (fun w y ↦ u w y t i)) ∧
      (∀ t ∈ I, HasSpatialSecondDerivDominated μ Ω (fun w y ↦ theta w y t)) ∧
      (∀ t ∈ I, HasSpatialFDerivDominated μ Ω (fun w y ↦ p w y t)) ∧
      (∀ t ∈ I, ∀ i k : Fin 3, HasSpatialFDerivDominated μ Ω (fun w y ↦ u w y t i * u w y t k)) ∧
      (∀ t ∈ I, ∀ k : Fin 3,
        HasSpatialFDerivDominated μ Ω (fun w y ↦ theta w y t * u w y t k))) := by rfl

@[grind =]
lemma isDevelopedChannelEnsemble_iff {μ : Measure Ωp} {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ} :
    IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta ↔
      IsOpen I ∧ IsOpen Ω ∧
      (∀ w : Ωp, IsClassicalChannelSystem nu alpha I Ω (u w) (p w) (theta w)) ∧
      (∀ x ∈ Ω, ∀ t ∈ I, ensembleAvg μ (fun w ↦ u w x t 0) = u1Mean (x 1) ∧
        ensembleAvg μ (fun w ↦ u w x t 1) = 0 ∧ ensembleAvg μ (fun w ↦ u w x t 2) = 0 ∧
        ensembleAvg μ (fun w ↦ p w x t) = pMean (x 0) (x 1) ∧
        ensembleAvg μ (fun w ↦ theta w x t) = thetaMean (x 1) ∧
        (∀ i j : Fin 3, reynoldsStress μ u i j x t = tau i j (x 1)) ∧
        (∀ i : Fin 3, turbHeatFlux μ u theta i x t = qTheta i (x 1))) ∧
      (∀ x ∈ Ω, ∀ i : Fin 3, HasTimeDerivDominated μ I (fun w s ↦ u w x s i)) ∧
      (∀ x ∈ Ω, HasTimeDerivDominated μ I (fun w s ↦ theta w x s)) ∧
      (∀ t ∈ I, ∀ i : Fin 3, HasSpatialSecondDerivDominated μ Ω (fun w y ↦ u w y t i)) ∧
      (∀ t ∈ I, HasSpatialSecondDerivDominated μ Ω (fun w y ↦ theta w y t)) ∧
      (∀ t ∈ I, HasSpatialFDerivDominated μ Ω (fun w y ↦ p w y t)) ∧
      (∀ t ∈ I, ∀ i k : Fin 3, HasSpatialFDerivDominated μ Ω (fun w y ↦ u w y t i * u w y t k)) ∧
      (∀ t ∈ I, ∀ k : Fin 3,
        HasSpatialFDerivDominated μ Ω (fun w y ↦ theta w y t * u w y t k)) := by exact Iff.rfl

private lemma deriv_of_const_on_open_coord1 {g : ℝ → ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hdiff : DifferentiableAt ℝ f x) (heq : f =ᶠ[𝓝 x] fun y ↦ g (y 1)) {k : Fin 3} (hk : k ≠ 1) :
    coordDeriv f k x = 0 := by
  have heq' : (fun s : ℝ ↦ f (x + s • single k (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ g (x 1) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + s • single k (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : x + (0 : ℝ) • single k (1 : ℝ) = x := by simp
    refine (hcont.eventually (h0 ▸ heq)).mono fun s hs ↦ ?_
    simpa [hk.symm] using hs
  have h0 : x + (0 : ℝ) • single k (1 : ℝ) = x := by simp
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • single k (1 : ℝ)) := by
    simpa [h0] using hdiff.hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + s • single k (1 : ℝ)) (single k (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (single k (1 : ℝ))).const_add x
  have hder : deriv (fun s : ℝ ↦ f (x + s • single k (1 : ℝ))) 0 = fderiv ℝ f x (single k 1) :=
    (hfd.comp_hasDerivAt 0 hlin).deriv
  rw [coordDeriv_apply, ← hder, heq'.deriv_eq]; simp

private lemma coordDeriv_coord1_eq_deriv {g : ℝ → ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hdiff : DifferentiableAt ℝ f x) (heq : f =ᶠ[𝓝 x] fun y ↦ g (y 1)) :
    coordDeriv f 1 x = deriv g (x 1) := by
  have h0 : x + (x 1 - x 1) • single (1 : Fin 3) 1 = x := by simp
  have heq' : (fun s : ℝ ↦ f (x + (s - x 1) • single (1 : Fin 3) 1)) =ᶠ[𝓝 (x 1)] g := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + (s - x 1) • single (1 : Fin 3) 1) (x 1) :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).smul continuousAt_const)
    refine (hcont.eventually (h0 ▸ heq)).mono fun s hs ↦ ?_
    simpa using hs
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (x 1 - x 1) • single (1 : Fin 3) 1) := by
    simpa [h0] using hdiff.hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + (s - x 1) • single (1 : Fin 3) 1)
      (single (1 : Fin 3) 1) (x 1) := by
    simpa using (((hasDerivAt_id (x 1)).sub_const (x 1)).smul_const
      (single (1 : Fin 3) 1)).const_add x
  have hder : deriv (fun s : ℝ ↦ f (x + (s - x 1) • single (1 : Fin 3) 1)) (x 1) =
      fderiv ℝ f x (single (1 : Fin 3) 1) :=
    (hfd.comp_hasDerivAt (x 1) hlin).deriv
  rw [coordDeriv_apply, ← hder, heq'.deriv_eq]

private lemma laplacian_coord1_eq_secondDeriv {g : ℝ → ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hf_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) (heq : f =ᶠ[𝓝 x] fun y ↦ g (y 1)) :
    Δ f x = deriv (deriv g) (x 1) := by
  rw [laplacian_eq_sum_coordSecondDeriv hf2, Fin.sum_univ_three]
  have heq_nhds : ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] fun z ↦ g (z 1) := eventually_eventually_nhds.mpr heq
  have h0 : (fun y ↦ coordDeriv f 0 y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf_diff_nhds, heq_nhds] with y hy hy_eq
    exact deriv_of_const_on_open_coord1 hy hy_eq (by decide)
  have h2 : (fun y ↦ coordDeriv f 2 y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf_diff_nhds, heq_nhds] with y hy hy_eq
    exact deriv_of_const_on_open_coord1 hy hy_eq (by decide)
  have h1 : (fun y ↦ coordDeriv f 1 y) =ᶠ[𝓝 x] fun y ↦ deriv g (y 1) := by
    filter_upwards [hf_diff_nhds, heq_nhds] with y hy hy_eq
    exact coordDeriv_coord1_eq_deriv hy hy_eq
  have hc0 : coordSecondDeriv f 0 x = 0 := by
    rw [coordSecondDeriv_def, coordDeriv_apply, h0.fderiv_eq]; simp
  have hc2 : coordSecondDeriv f 2 x = 0 := by
    rw [coordSecondDeriv_def, coordDeriv_apply, h2.fderiv_eq]; simp
  have hcd1_diff : DifferentiableAt ℝ (fun y ↦ coordDeriv f 1 y) x := by
    have heq_cd : (fun y ↦ coordDeriv f 1 y) = fun y ↦ fderiv ℝ f y (single 1 1) :=
      funext fun y ↦ coordDeriv_apply f 1 y
    rw [heq_cd]; exact hf2.clm_apply (differentiableAt_const _)
  have hc1 : coordSecondDeriv f 1 x = deriv (deriv g) (x 1) := by
    rw [coordSecondDeriv_def]; exact coordDeriv_coord1_eq_deriv hcd1_diff h1
  rw [hc0, hc1, hc2]; ring

private lemma coordDeriv_pMean_0 {pMean : ℝ → ℝ → ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hdiff : DifferentiableAt ℝ f x) (heq : f =ᶠ[𝓝 x] fun y ↦ pMean (y 0) (y 1)) :
    coordDeriv f 0 x = deriv (fun s ↦ pMean s (x 1)) (x 0) := by
  have h0 : x + (x 0 - x 0) • single (0 : Fin 3) 1 = x := by simp
  have heq' : (fun s : ℝ ↦ f (x + (s - x 0) • single (0 : Fin 3) 1)) =ᶠ[𝓝 (x 0)]
      fun s ↦ pMean s (x 1) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + (s - x 0) • single (0 : Fin 3) 1) (x 0) :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).smul continuousAt_const)
    refine (hcont.eventually (h0 ▸ heq)).mono fun s hs ↦ ?_
    simpa using hs
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (x 0 - x 0) • single (0 : Fin 3) 1) := by
    simpa [h0] using hdiff.hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + (s - x 0) • single (0 : Fin 3) 1)
      (single (0 : Fin 3) 1) (x 0) := by
    simpa using (((hasDerivAt_id (x 0)).sub_const (x 0)).smul_const
      (single (0 : Fin 3) 1)).const_add x
  have hder : deriv (fun s : ℝ ↦ f (x + (s - x 0) • single (0 : Fin 3) 1)) (x 0) =
      fderiv ℝ f x (single (0 : Fin 3) 1) :=
    (hfd.comp_hasDerivAt (x 0) hlin).deriv
  rw [coordDeriv_apply, ← hder, heq'.deriv_eq]

private lemma coordDeriv_pMean_1 {pMean : ℝ → ℝ → ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hdiff : DifferentiableAt ℝ f x) (heq : f =ᶠ[𝓝 x] fun y ↦ pMean (y 0) (y 1)) :
    coordDeriv f 1 x = deriv (fun s ↦ pMean (x 0) s) (x 1) := by
  have h0 : x + (x 1 - x 1) • single (1 : Fin 3) 1 = x := by simp
  have heq' : (fun s : ℝ ↦ f (x + (s - x 1) • single (1 : Fin 3) 1)) =ᶠ[𝓝 (x 1)]
      fun s ↦ pMean (x 0) s := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + (s - x 1) • single (1 : Fin 3) 1) (x 1) :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).smul continuousAt_const)
    refine (hcont.eventually (h0 ▸ heq)).mono fun s hs ↦ ?_
    simpa using hs
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (x 1 - x 1) • single (1 : Fin 3) 1) := by
    simpa [h0] using hdiff.hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x + (s - x 1) • single (1 : Fin 3) 1)
      (single (1 : Fin 3) 1) (x 1) := by
    simpa using (((hasDerivAt_id (x 1)).sub_const (x 1)).smul_const
      (single (1 : Fin 3) 1)).const_add x
  have hder : deriv (fun s : ℝ ↦ f (x + (s - x 1) • single (1 : Fin 3) 1)) (x 1) =
      fderiv ℝ f x (single (1 : Fin 3) 1) :=
    (hfd.comp_hasDerivAt (x 1) hlin).deriv
  rw [coordDeriv_apply, ← hder, heq'.deriv_eq]

private lemma sum_coordDeriv_u_eq_zero {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta)
    {x : Vec3} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    (∑ k : Fin 3, coordDeriv (fun y ↦ u y t k) k x) = 0 := by
  obtain ⟨hu_cd, hdiv, _, _⟩ := (isClassicalChannelSystem_iff.mp hsys).1 t ht
  have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hu_cd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  have hpdiv := hdiv.pointwiseDiv_eq_zero hx
  rw [pointwiseDiv_apply] at hpdiv
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at hpdiv
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe] at hpdiv
  have hsum_eq : (∑ k : Fin 3, coordDeriv (fun y ↦ u y t k) k x) =
      ∑ k : Fin 3, (b.toBasis.repr (fderiv ℝ (fun y ↦ u y t) x (b.toBasis k))) k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : b.toBasis k = single k (1 : ℝ) := by simp [b, EuclideanSpace.basisFun_toBasis]
    have hcomp : HasFDerivAt (fun y ↦ u y t k)
        ((proj (𝕜 := ℝ) k).comp (fderiv ℝ (fun y ↦ u y t) x)) x :=
      (proj (𝕜 := ℝ) k).hasFDerivAt.comp x hu_diff.hasFDerivAt
    rw [coordDeriv_apply, hcomp.fderiv, hk]
    simp [b, EuclideanSpace.basisFun_toBasis]
  rw [hsum_eq, hpdiv]

private lemma realization_momentum_conservative {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta)
    {x : Vec3} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    timeDeriv (fun y s ↦ u y s i) x t +
      (∑ k : Fin 3, coordDeriv (fun y ↦ u y t i * u y t k) k x) +
      coordDeriv (fun y ↦ p y t) i x - nu * Δ (fun y ↦ u y t i) x = 0 := by
  obtain ⟨hu_cd, _, _, hmom⟩ := (isClassicalChannelSystem_iff.mp hsys).1 t ht
  obtain ⟨hut_diff, hmom_eq⟩ := hmom x hx
  have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hu_cd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  have hu_cd_at : ContDiffAt ℝ 2 (fun y ↦ u y t) x := hu_cd.contDiffAt (hΩ.mem_nhds hx)
  have hu_coord_diff : ∀ m : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t m) x := fun m ↦
    (proj (𝕜 := ℝ) m).differentiableAt.comp x hu_diff
  have hdt : (deriv (fun s ↦ u x s) t) i = timeDeriv (fun y s ↦ u y s i) x t := by
    have hd := (proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hut_diff.hasDerivAt
    rw [timeDeriv_apply]; exact hd.deriv.symm
  have hdiv0 := sum_coordDeriv_u_eq_zero hΩ hsys hx ht
  have hconv : (directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x) i =
      ∑ k : Fin 3, coordDeriv (fun y ↦ u y t i * u y t k) k x := by
    rw [directionalConvection_apply]
    have hcomp : HasFDerivAt (fun y ↦ u y t i)
        ((proj (𝕜 := ℝ) i).comp (fderiv ℝ (fun y ↦ u y t) x)) x :=
      (proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu_diff.hasFDerivAt
    have hvec : u x t = ∑ k : Fin 3, u x t k • single k (1 : ℝ) :=
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u x t)).symm.trans (by simp)
    have hlhs : (fderiv ℝ (fun y ↦ u y t) x (u x t)) i =
        ∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ u y t i) k x := by
      change (proj (𝕜 := ℝ) i) (fderiv ℝ (fun y ↦ u y t) x (u x t)) = _
      rw [← ContinuousLinearMap.comp_apply, ← hcomp.fderiv]
      conv_lhs => rw [hvec]
      simp [map_sum, map_smul, coordDeriv_apply]
    have hrhs : (∑ k : Fin 3, coordDeriv (fun y ↦ u y t i * u y t k) k x) =
        ∑ k : Fin 3, (coordDeriv (fun y ↦ u y t i) k x * u x t k +
          u x t i * coordDeriv (fun y ↦ u y t k) k x) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coordDeriv_apply, fderiv_fun_mul (hu_coord_diff i) (hu_coord_diff k)]
      simp only [coordDeriv_apply, add_apply, smul_apply, smul_eq_mul]; ring
    rw [hlhs, hrhs, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv0, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hlap : (nu • Δ (fun y ↦ u y t) x) i = nu * Δ (fun y ↦ u y t i) x := by
    have hl := (hu_cd_at.laplacian_CLM_comp_left (l := (proj (𝕜 := ℝ) i))).symm
    change nu * (proj (𝕜 := ℝ) i ∘ Δ (fun y ↦ u y t)) x = _
    rw [hl]; rfl
  have hgrad : (∇ (fun y ↦ p y t) x) i = coordDeriv (fun y ↦ p y t) i x := by
    have hi : (∇ (fun y ↦ p y t) x) i = ⟪∇ (fun y ↦ p y t) x, single i 1⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hi, inner_gradient_left, coordDeriv_apply]
  have hcomp_eq := congr_arg (fun v : Vec3 ↦ v i) hmom_eq
  simp only [PiLp.add_apply, PiLp.sub_apply, Pi.zero_apply, PiLp.zero_apply] at hcomp_eq
  rw [hdt, hconv, hlap, hgrad] at hcomp_eq
  linarith

private lemma realization_energy_conservative {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha I Ω u p theta)
    {x : Vec3} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) :
    timeDeriv theta x t +
      (∑ k : Fin 3, coordDeriv (fun y ↦ theta y t * u y t k) k x) -
      alpha * Δ (fun y ↦ theta y t) x = 0 := by
  obtain ⟨hu_cd, _, _, _⟩ := (isClassicalChannelSystem_iff.mp hsys).1 t ht
  have hener := hsys.thermalEnergy.energy_eq ht hx
  have hth_diff : DifferentiableAt ℝ (fun y ↦ theta y t) x :=
    ((hsys.thermalEnergy.contDiffOn ht).differentiableOn (by norm_num)).differentiableAt
      (hΩ.mem_nhds hx)
  have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hu_cd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  have hu_coord_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y t k) x := fun k ↦
    (proj (𝕜 := ℝ) k).differentiableAt.comp x hu_diff
  have hdiv0 := sum_coordDeriv_u_eq_zero hΩ hsys hx ht
  have hsum : (∑ k : Fin 3, coordDeriv (fun y ↦ theta y t * u y t k) k x) =
      ∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ theta y t) k x := by
    have hrhs : (∑ k : Fin 3, coordDeriv (fun y ↦ theta y t * u y t k) k x) =
        ∑ k : Fin 3, (coordDeriv (fun y ↦ theta y t) k x * u x t k +
          theta x t * coordDeriv (fun y ↦ u y t k) k x) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coordDeriv_apply, fderiv_fun_mul hth_diff (hu_coord_diff k)]
      simp only [coordDeriv_apply, add_apply, smul_apply, smul_eq_mul]; ring
    rw [hrhs, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv0, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]; exact hener

private lemma mean_momentum_eq_zero {nu alpha : ℝ} {I : Set ℝ}
    {Ω : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {x : Vec3} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ u w y s i)) x t +
      (∑ k : Fin 3, coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t k)) k x) +
      coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ p w y t)) i x -
      nu * Δ (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i)) x = 0 := by
  obtain ⟨hI, hΩ, hsys, _, htd_u, _, hsd_u, _, hsd_p, hsd_uu, _⟩ :=
    isDevelopedChannelEnsemble_iff.mp hens
  have hdt_int := (htd_u x hx i).hasDerivAt_ensembleAvg ht |>.1
  have hconv_int : ∀ k : Fin 3,
      Integrable (fun w ↦ coordDeriv (fun y ↦ u w y t i * u w y t k) k x) μ := fun k ↦
    (hsd_uu t ht i k).integrable_coordDeriv hx k
  have hp_int := (hsd_p t ht).integrable_coordDeriv hx i
  have hlap_int := ((hsd_u t ht i).laplacian_ensembleAvg hΩ hx).1
  have hsum_int : Integrable (fun w ↦ ∑ k : Fin 3,
      coordDeriv (fun y ↦ u w y t i * u w y t k) k x) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hconv_int k
  have h12 : Integrable (fun w ↦ deriv (fun s ↦ u w x s i) t +
      ∑ k : Fin 3, coordDeriv (fun y ↦ u w y t i * u w y t k) k x) μ :=
    hdt_int.add hsum_int
  have h123 : Integrable (fun w ↦ deriv (fun s ↦ u w x s i) t +
      (∑ k : Fin 3, coordDeriv (fun y ↦ u w y t i * u w y t k) k x) +
      coordDeriv (fun y ↦ p w y t) i x) μ :=
    h12.add hp_int
  have havg_zero : ensembleAvg μ (fun w ↦
      deriv (fun s ↦ u w x s i) t +
        (∑ k : Fin 3, coordDeriv (fun y ↦ u w y t i * u w y t k) k x) +
        coordDeriv (fun y ↦ p w y t) i x - nu * Δ (fun y ↦ u w y t i) x) = 0 := by
    have hfun : ∀ w, deriv (fun s ↦ u w x s i) t +
        (∑ k : Fin 3, coordDeriv (fun y ↦ u w y t i * u w y t k) k x) +
        coordDeriv (fun y ↦ p w y t) i x - nu * Δ (fun y ↦ u w y t i) x = 0 := fun w ↦ by
      simpa only [timeDeriv_apply] using realization_momentum_conservative hΩ (hsys w) hx ht i
    rw [ensembleAvg_apply, integral_eq_zero_of_ae (Filter.Eventually.of_forall hfun)]
  rw [ensembleAvg_sub h123 (hlap_int.const_mul nu),
    ensembleAvg_add h12 hp_int, ensembleAvg_add hdt_int hsum_int,
    ensembleAvg_mul_const_left] at havg_zero
  have hsum_avg : ensembleAvg μ (fun w ↦ ∑ k : Fin 3,
      coordDeriv (fun y ↦ u w y t i * u w y t k) k x) =
      ∑ k : Fin 3, ensembleAvg μ (fun w ↦ coordDeriv (fun y ↦ u w y t i * u w y t k) k x) := by
    simpa only [ensembleAvg_apply] using integral_finsetSum Finset.univ fun k _ ↦ hconv_int k
  have htd_avg : deriv (fun r ↦ ensembleAvg μ (fun w ↦ u w x r i)) t =
      timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ u w y s i)) x t :=
    (timeDeriv_apply (fun y s ↦ ensembleAvg μ (fun w ↦ u w y s i)) x t).symm
  rw [hsum_avg, ← (htd_u x hx i).deriv_ensembleAvg ht, htd_avg,
    ← (hsd_p t ht).coordDeriv_ensembleAvg hx i,
    ← ((hsd_u t ht i).laplacian_ensembleAvg hΩ hx).2] at havg_zero
  have hconv_comm : (∑ k : Fin 3, ensembleAvg μ
      (fun w ↦ coordDeriv (fun y ↦ u w y t i * u w y t k) k x)) =
      ∑ k : Fin 3, coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t k)) k x :=
    Finset.sum_congr rfl fun k _ ↦ ((hsd_uu t ht i k).coordDeriv_ensembleAvg hx k).symm
  rwa [hconv_comm] at havg_zero

private lemma mean_u_prod_eq_on [IsProbabilityMeasure μ] {nu alpha : ℝ} {I : Set ℝ}
    {Ω : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {t : ℝ} (ht : t ∈ I) (i k : Fin 3) {y : Vec3} (hy : y ∈ Ω) :
    ensembleAvg μ (fun w ↦ u w y t i * u w y t k) =
      (if i = 0 then u1Mean (y 1) else 0) * (if k = 0 then u1Mean (y 1) else 0) +
        tau i k (y 1) := by
  obtain ⟨_, _, _, hcond, _, _, hsd_u, _, _, hsd_uu, _⟩ := isDevelopedChannelEnsemble_iff.mp hens
  obtain ⟨h0, h1, h2, _, _, htau, _⟩ := hcond y hy t ht
  rw [reynolds_product_decomp ((hsd_u t ht i).1.integrable hy)
    ((hsd_u t ht k).1.integrable hy) ((hsd_uu t ht i k).integrable hy)]
  have hmi : ensembleAvg μ (fun w ↦ u w y t i) = if i = 0 then u1Mean (y 1) else 0 := by
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hmk : ensembleAvg μ (fun w ↦ u w y t k) = if k = 0 then u1Mean (y 1) else 0 := by
    fin_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2
  rw [hmi, hmk, ← reynoldsStress_apply, htau i k]

private lemma sum_coordDeriv_mean_u_prod [IsProbabilityMeasure μ] {nu alpha : ℝ} {I : Set ℝ}
    {Ω : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) (i : Fin 3) :
    (∑ k : Fin 3, coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t k)) k x) =
      deriv (tau i 1) (x 1) := by
  obtain ⟨_, hΩ, _, _, _, _, _, _, _, hsd_uu, _⟩ := isDevelopedChannelEnsemble_iff.mp hens
  have h_eq : ∀ k : Fin 3, (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t k)) =ᶠ[𝓝 x]
      fun y ↦ (if i = 0 ∧ k = 0 then u1Mean (y 1) * u1Mean (y 1) else 0) + tau i k (y 1) := by
    intro k
    refine Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ ?_
    dsimp only
    rw [mean_u_prod_eq_on hens ht i k hy]
    by_cases hi0 : i = 0 <;> by_cases hk0 : k = 0 <;> simp [hi0, hk0]
  have hc0 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t 0)) 0 x = 0 :=
    deriv_of_const_on_open_coord1
      (g := fun s ↦ (if i = 0 ∧ (0 : Fin 3) = 0 then u1Mean s * u1Mean s else 0) + tau i 0 s)
      (((hsd_uu t ht i 0).hasFDerivAt_ensembleAvg hx).2.differentiableAt) (h_eq 0) (by decide)
  have hc1 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t 1)) 1 x =
      deriv (tau i 1) (x 1) := by
    have heq1 : (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t 1)) =ᶠ[𝓝 x]
        fun y ↦ tau i 1 (y 1) := by
      filter_upwards [h_eq 1] with y hy; simpa using hy
    exact coordDeriv_coord1_eq_deriv
      (((hsd_uu t ht i 1).hasFDerivAt_ensembleAvg hx).2.differentiableAt) heq1
  have hc2 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ u w y t i * u w y t 2)) 2 x = 0 :=
    deriv_of_const_on_open_coord1
      (g := fun s ↦ (if i = 0 ∧ (2 : Fin 3) = 0 then u1Mean s * u1Mean s else 0) + tau i 2 s)
      (((hsd_uu t ht i 2).hasFDerivAt_ensembleAvg hx).2.differentiableAt) (h_eq 2) (by decide)
  rw [Fin.sum_univ_three, hc0, hc1, hc2, zero_add, add_zero]

/-- Streamwise mean momentum equation for a developed turbulent channel flow:
$\frac{d \overline{u_1 u_2}}{d x_2} + \frac{\partial \overline{P}}{\partial x_1} -
\nu \frac{d^2 \overline{U}_1}{d x_2^2} = 0$. -/
theorem channel_mean_mom_1 [IsProbabilityMeasure μ] {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    deriv (tau 0 1) (x 1) + deriv (fun s ↦ pMean s (x 1)) (x 0) -
      nu * deriv (deriv u1Mean) (x 1) = 0 := by
  have heq := mean_momentum_eq_zero hens hx ht 0
  obtain ⟨hI, hΩ, _, hcond, _, _, hsd_u, _, hsd_p, _, _⟩ := isDevelopedChannelEnsemble_iff.mp hens
  have ht0 : timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ u w y s 0)) x t = 0 := by
    have heq_t : (fun s ↦ ensembleAvg μ (fun w ↦ u w x s 0)) =ᶠ[𝓝 t] fun _ ↦ u1Mean (x 1) :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hcond x hx s hs).1
    rw [timeDeriv_apply, heq_t.deriv_eq]; simp
  have hp0 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ p w y t)) 0 x =
      deriv (fun s ↦ pMean s (x 1)) (x 0) :=
    coordDeriv_pMean_0 ((hsd_p t ht).hasFDerivAt_ensembleAvg hx).2.differentiableAt
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hcond y hy t ht).2.2.2.1)
  have hlap0 : Δ (fun y ↦ ensembleAvg μ (fun w ↦ u w y t 0)) x = deriv (deriv u1Mean) (x 1) :=
    laplacian_coord1_eq_secondDeriv
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
        ((hsd_u t ht 0).1.hasFDerivAt_ensembleAvg hy).2.differentiableAt)
      ((hsd_u t ht 0).hasFDerivAt_fderiv_ensembleAvg hΩ hx).2.differentiableAt
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hcond y hy t ht).1)
  rw [ht0, sum_coordDeriv_mean_u_prod hens ht hx 0, hp0, hlap0, zero_add] at heq
  exact heq

/-- Wall-normal mean momentum equation for a developed turbulent channel flow:
$\frac{d \overline{u_2 u_2}}{d x_2} + \frac{\partial \overline{P}}{\partial x_2} = 0$. -/
theorem channel_mean_mom_2 [IsProbabilityMeasure μ] {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    deriv (tau 1 1) (x 1) + deriv (fun s ↦ pMean (x 0) s) (x 1) = 0 := by
  have heq := mean_momentum_eq_zero hens hx ht 1
  obtain ⟨hI, hΩ, _, hcond, _, _, _, _, hsd_p, _, _⟩ := isDevelopedChannelEnsemble_iff.mp hens
  have ht1 : timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ u w y s 1)) x t = 0 := by
    have heq_t : (fun s ↦ ensembleAvg μ (fun w ↦ u w x s 1)) =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hcond x hx s hs).2.1
    rw [timeDeriv_apply, heq_t.deriv_eq]; simp
  have hp1 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ p w y t)) 1 x =
      deriv (fun s ↦ pMean (x 0) s) (x 1) :=
    coordDeriv_pMean_1 ((hsd_p t ht).hasFDerivAt_ensembleAvg hx).2.differentiableAt
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hcond y hy t ht).2.2.2.1)
  have hlap1 : Δ (fun y ↦ ensembleAvg μ (fun w ↦ u w y t 1)) x = 0 := by
    have heq_u : (fun y ↦ ensembleAvg μ (fun w ↦ u w y t 1)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hcond y hy t ht).2.1
    rw [(laplacian_congr_nhds heq_u).eq_of_nhds, laplacian_const, Pi.zero_apply]
  rw [ht1, sum_coordDeriv_mean_u_prod hens ht hx 1, hp1, hlap1] at heq
  linarith

/-- Spanwise mean momentum equation for a developed turbulent channel flow:
$\frac{d \overline{u_3 u_2}}{d x_2} = 0$. -/
theorem channel_mean_mom_3 [IsProbabilityMeasure μ] {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    deriv (tau 2 1) (x 1) = 0 := by
  have heq := mean_momentum_eq_zero hens hx ht 2
  obtain ⟨hI, hΩ, _, hcond, _, _, _, _, hsd_p, _, _⟩ := isDevelopedChannelEnsemble_iff.mp hens
  have ht2 : timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ u w y s 2)) x t = 0 := by
    have heq_t : (fun s ↦ ensembleAvg μ (fun w ↦ u w x s 2)) =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hcond x hx s hs).2.2.1
    rw [timeDeriv_apply, heq_t.deriv_eq]; simp
  have hp2 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ p w y t)) 2 x = 0 := by
    have h0 : x + (0 : ℝ) • single (2 : Fin 3) 1 = x := by simp
    have heq_p : (fun s : ℝ ↦ ensembleAvg μ (fun w ↦ p w (x + s • single (2 : Fin 3) 1) t))
        =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ pMean (x 0) (x 1) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ x + s • single (2 : Fin 3) 1) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      refine (hcont.eventually (h0 ▸ hΩ.mem_nhds hx)).mono fun s hs ↦ ?_
      simpa using (hcond _ hs t ht).2.2.2.1
    have hdiff := ((hsd_p t ht).hasFDerivAt_ensembleAvg hx).2.differentiableAt
    have hfd : HasFDerivAt (fun y ↦ ensembleAvg μ (fun w ↦ p w y t))
        (fderiv ℝ (fun y ↦ ensembleAvg μ (fun w ↦ p w y t)) x) (x + (0 : ℝ) • single 2 1) := by
      simpa [h0] using hdiff.hasFDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • single (2 : Fin 3) 1) (single 2 (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (single (2 : Fin 3) 1)).const_add x
    have hder := (hfd.comp_hasDerivAt 0 hlin).deriv
    change deriv (fun s : ℝ ↦ ensembleAvg μ (fun w ↦ p w (x + s • single (2 : Fin 3) 1) t)) 0 =
      fderiv ℝ (fun y ↦ ensembleAvg μ (fun w ↦ p w y t)) x (single 2 (1 : ℝ)) at hder
    rw [coordDeriv_apply, ← hder, heq_p.deriv_eq]; simp
  have hlap2 : Δ (fun y ↦ ensembleAvg μ (fun w ↦ u w y t 2)) x = 0 := by
    have heq_u : (fun y ↦ ensembleAvg μ (fun w ↦ u w y t 2)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hcond y hy t ht).2.2.1
    rw [(laplacian_congr_nhds heq_u).eq_of_nhds, laplacian_const, Pi.zero_apply]
  rw [ht2, sum_coordDeriv_mean_u_prod hens ht hx 2, hp2, hlap2] at heq
  linarith

/-- Mean thermal energy equation for a developed turbulent channel flow:
$\frac{d \overline{\theta u_2}}{d x_2} - \alpha \frac{d^2 \overline{\Theta}}{d x_2^2} = 0$. -/
theorem channel_mean_energy [IsProbabilityMeasure μ] {nu alpha : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {u1Mean thetaMean : ℝ → ℝ} {pMean : ℝ → ℝ → ℝ}
    {tau : Fin 3 → Fin 3 → ℝ → ℝ} {qTheta : Fin 3 → ℝ → ℝ}
    (hens : IsDevelopedChannelEnsemble μ nu alpha I Ω u p theta u1Mean thetaMean pMean tau qTheta)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    deriv (qTheta 1) (x 1) - alpha * deriv (deriv thetaMean) (x 1) = 0 := by
  obtain ⟨hI, hΩ, hsys, hcond, _, htd_th, hsd_u, hsd_th, _, _, hsd_thu⟩ :=
    isDevelopedChannelEnsemble_iff.mp hens
  have hdt_int := (htd_th x hx).hasDerivAt_ensembleAvg ht |>.1
  have hconv_int : ∀ k : Fin 3,
      Integrable (fun w ↦ coordDeriv (fun y ↦ theta w y t * u w y t k) k x) μ := fun k ↦
    (hsd_thu t ht k).integrable_coordDeriv hx k
  have hsum_int : Integrable (fun w ↦ ∑ k : Fin 3,
      coordDeriv (fun y ↦ theta w y t * u w y t k) k x) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hconv_int k
  have hlap_int := ((hsd_th t ht).laplacian_ensembleAvg hΩ hx).1
  have h12 : Integrable (fun w ↦ deriv (fun s ↦ theta w x s) t +
      ∑ k : Fin 3, coordDeriv (fun y ↦ theta w y t * u w y t k) k x) μ :=
    hdt_int.add hsum_int
  have havg_zero : ensembleAvg μ (fun w ↦
      deriv (fun s ↦ theta w x s) t +
        (∑ k : Fin 3, coordDeriv (fun y ↦ theta w y t * u w y t k) k x) -
        alpha * Δ (fun y ↦ theta w y t) x) = 0 := by
    have hfun : ∀ w, deriv (fun s ↦ theta w x s) t +
        (∑ k : Fin 3, coordDeriv (fun y ↦ theta w y t * u w y t k) k x) -
        alpha * Δ (fun y ↦ theta w y t) x = 0 := fun w ↦ by
      simpa only [timeDeriv_apply] using realization_energy_conservative hΩ (hsys w) hx ht
    rw [ensembleAvg_apply, integral_eq_zero_of_ae (Filter.Eventually.of_forall hfun)]
  rw [ensembleAvg_sub h12 (hlap_int.const_mul alpha),
    ensembleAvg_add hdt_int hsum_int, ensembleAvg_mul_const_left] at havg_zero
  have hsum_avg : ensembleAvg μ (fun w ↦ ∑ k : Fin 3,
      coordDeriv (fun y ↦ theta w y t * u w y t k) k x) =
      ∑ k : Fin 3, ensembleAvg μ (fun w ↦ coordDeriv (fun y ↦ theta w y t * u w y t k) k x) := by
    simpa only [ensembleAvg_apply] using integral_finsetSum Finset.univ fun k _ ↦ hconv_int k
  have htd_avg : deriv (fun r ↦ ensembleAvg μ (fun w ↦ theta w x r)) t =
      timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ theta w y s)) x t :=
    (timeDeriv_apply (fun y s ↦ ensembleAvg μ (fun w ↦ theta w y s)) x t).symm
  rw [hsum_avg, ← (htd_th x hx).deriv_ensembleAvg ht, htd_avg,
    ← ((hsd_th t ht).laplacian_ensembleAvg hΩ hx).2] at havg_zero
  have hconv_comm : (∑ k : Fin 3, ensembleAvg μ
      (fun w ↦ coordDeriv (fun y ↦ theta w y t * u w y t k) k x)) =
      ∑ k : Fin 3, coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t * u w y t k)) k x :=
    Finset.sum_congr rfl fun k _ ↦ ((hsd_thu t ht k).coordDeriv_ensembleAvg hx k).symm
  rw [hconv_comm] at havg_zero
  have hprod_eq : ∀ k : Fin 3, (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t * u w y t k)) =ᶠ[𝓝 x]
      fun y ↦ (if k = 0 then thetaMean (y 1) * u1Mean (y 1) else 0) + qTheta k (y 1) := by
    intro k
    refine Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ ?_
    obtain ⟨h0, h1, h2, _, hthm, _, hqt⟩ := hcond y hy t ht
    dsimp only
    rw [reynolds_product_decomp ((hsd_th t ht).1.integrable hy)
      ((hsd_u t ht k).1.integrable hy) ((hsd_thu t ht k).integrable hy)]
    have hfluct : (fun w ↦ fluctuation μ (fun w' ↦ theta w' y t) w *
        fluctuation μ (fun w' ↦ u w' y t k) w) =
        fun w ↦ fluctuation μ (fun w' ↦ u w' y t k) w *
          fluctuation μ (fun w' ↦ theta w' y t) w := funext fun w ↦ mul_comm _ _
    rw [hfluct, ← turbHeatFlux_apply, hqt k, hthm]
    fin_cases k
    · change thetaMean (y 1) * ensembleAvg μ (fun w ↦ u w y t 0) + qTheta 0 (y 1) =
        (if (0 : Fin 3) = 0 then thetaMean (y 1) * u1Mean (y 1) else 0) + qTheta 0 (y 1)
      rw [h0]; simp
    · change thetaMean (y 1) * ensembleAvg μ (fun w ↦ u w y t 1) + qTheta 1 (y 1) =
        (if (1 : Fin 3) = 0 then thetaMean (y 1) * u1Mean (y 1) else 0) + qTheta 1 (y 1)
      rw [h1]; simp
    · change thetaMean (y 1) * ensembleAvg μ (fun w ↦ u w y t 2) + qTheta 2 (y 1) =
        (if (2 : Fin 3) = 0 then thetaMean (y 1) * u1Mean (y 1) else 0) + qTheta 2 (y 1)
      rw [h2]; simp
  have ht_eq : timeDeriv (fun y s ↦ ensembleAvg μ (fun w ↦ theta w y s)) x t = 0 := by
    have heq_t : (fun s ↦ ensembleAvg μ (fun w ↦ theta w x s)) =ᶠ[𝓝 t] fun _ ↦ thetaMean (x 1) :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hcond x hx s hs).2.2.2.2.1
    rw [timeDeriv_apply, heq_t.deriv_eq]; simp
  have hlap_eq : Δ (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t)) x =
      deriv (deriv thetaMean) (x 1) :=
    laplacian_coord1_eq_secondDeriv
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
        ((hsd_th t ht).1.hasFDerivAt_ensembleAvg hy).2.differentiableAt)
      ((hsd_th t ht).hasFDerivAt_fderiv_ensembleAvg hΩ hx).2.differentiableAt
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hcond y hy t ht).2.2.2.2.1)
  have hc0 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t * u w y t 0)) 0 x = 0 :=
    deriv_of_const_on_open_coord1
      (g := fun s ↦ (if (0 : Fin 3) = 0 then thetaMean s * u1Mean s else 0) + qTheta 0 s)
      ((hsd_thu t ht 0).hasFDerivAt_ensembleAvg hx).2.differentiableAt (hprod_eq 0) (by decide)
  have hc1 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t * u w y t 1)) 1 x =
      deriv (qTheta 1) (x 1) := by
    have heq1 : (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t * u w y t 1)) =ᶠ[𝓝 x]
        fun y ↦ qTheta 1 (y 1) := by
      filter_upwards [hprod_eq 1] with y hy; simpa using hy
    exact coordDeriv_coord1_eq_deriv
      ((hsd_thu t ht 1).hasFDerivAt_ensembleAvg hx).2.differentiableAt heq1
  have hc2 : coordDeriv (fun y ↦ ensembleAvg μ (fun w ↦ theta w y t * u w y t 2)) 2 x = 0 :=
    deriv_of_const_on_open_coord1
      (g := fun s ↦ (if (2 : Fin 3) = 0 then thetaMean s * u1Mean s else 0) + qTheta 2 s)
      ((hsd_thu t ht 2).hasFDerivAt_ensembleAvg hx).2.differentiableAt (hprod_eq 2) (by decide)
  rw [ht_eq, Fin.sum_univ_three, hc0, hc1, hc2, hlap_eq,
    zero_add, zero_add, add_zero] at havg_zero
  exact havg_zero

/-- Non-vacuity witness for `IsDevelopedChannelEnsemble`: a symmetric two-point Bernoulli
perturbation of laminar parabolic Poiseuille flow with unit viscosity and thermal diffusivity,
linear mean temperature, non-zero streamwise Reynolds normal stress, and non-zero streamwise
turbulent heat flux. -/
theorem exists_nontrivial_developedChannelEnsemble :
    ∃ (Ωp : Type) (_ : MeasureSpace Ωp) (μ : Measure Ωp) (_ : IsProbabilityMeasure μ)
      (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ)
      (u1Mean thetaMean : ℝ → ℝ) (pMean : ℝ → ℝ → ℝ)
      (tau : Fin 3 → Fin 3 → ℝ → ℝ) (qTheta : Fin 3 → ℝ → ℝ),
      IsDevelopedChannelEnsemble μ 1 1 univ univ u p theta u1Mean thetaMean pMean tau qTheta ∧
      tau 0 0 0 = 1 ∧ qTheta 0 0 = 1 := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  let ms : MeasureSpace Bool := ⟨μ⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem]
    norm_num [← two_mul, ENNReal.mul_inv_cancel]
  let ε : Bool → ℝ := fun w ↦ if w then 1 else -1
  let u : Bool → Vec3 → ℝ → Vec3 := fun w x _ ↦ (1 - x 1 ^ 2 + ε w) • single 0 (1 : ℝ)
  let p : Bool → Vec3 → ℝ → ℝ := fun _ x _ ↦ -2 * x 0
  let theta : Bool → Vec3 → ℝ → ℝ := fun w x _ ↦ x 1 + ε w
  let u1Mean : ℝ → ℝ := fun y ↦ 1 - y ^ 2
  let thetaMean : ℝ → ℝ := fun y ↦ y
  let pMean : ℝ → ℝ → ℝ := fun x0 _ ↦ -2 * x0
  let tau : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = 0 ∧ j = 0 then 1 else 0
  let qTheta : Fin 3 → ℝ → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  have hint_bool : ∀ (f : Bool → ℝ), Integrable f μ := fun _ ↦ Integrable.of_finite
  have havg_bool : ∀ (f : Bool → ℝ), @ensembleAvg Bool ms μ ℝ _ _ f = (f true + f false) / 2 :=
    fun f ↦ by
      have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
      rw [ensembleAvg_apply]
      dsimp only [μ]
      rw [integral_add_measure (Integrable.of_finite.smul_measure hhalf)
          (Integrable.of_finite.smul_measure hhalf),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num [ENNReal.toReal_div]; ring
  have hmeas_bool : ∀ (f : Bool → ℝ), AEStronglyMeasurable f μ := fun f ↦
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hsys : ∀ w : Bool, IsClassicalChannelSystem 1 1 univ univ (u w) (p w) (theta w) := by
    intro w
    rw [isClassicalChannelSystem_iff, isClassicalNavierStokesOn_iff,
      isClassicalThermalEnergyOn_iff]
    have hu_cd : ∀ t, ContDiff ℝ 2 (fun x : Vec3 ↦ u w x t) := fun _ ↦
      ((contDiff_const.sub ((proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add contDiff_const).smul
        contDiff_const
    have hu_fd : ∀ t x, fderiv ℝ (fun y : Vec3 ↦ u w y t) x =
        ((-2 * x 1) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight (single 0 (1 : ℝ)) := fun _ x ↦ by
      have hp : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2)
          ((2 * x 1) • (proj (𝕜 := ℝ) (1 : Fin 3))) x := by
        simpa [pow_one, mul_comm] using ((proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.pow 2)
      have hd1 : HasFDerivAt (fun y : Vec3 ↦ 1 - y 1 ^ 2 + ε w)
          ((-2 * x 1) • (proj (𝕜 := ℝ) (1 : Fin 3))) x := by
        simpa using ((hasFDerivAt_const (1 : ℝ) x).sub hp).add_const (ε w)
      exact (hd1.smul_const (single 0 (1 : ℝ))).fderiv
    have hth_cd : ∀ t, ContDiff ℝ 2 (fun x : Vec3 ↦ theta w x t) := fun _ ↦
      (proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const
    have hth_fd : ∀ t x, fderiv ℝ (fun y : Vec3 ↦ theta w y t) x =
        (proj (𝕜 := ℝ) (1 : Fin 3)) := fun t x ↦ by
      change fderiv ℝ (fun y : Vec3 ↦ y 1 + ε w) x = _
      simpa using ((proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.add_const (ε w)).fderiv
    refine ⟨fun t _ ↦ ⟨(hu_cd t).contDiffOn,
        isClassicalDivergenceFreeOn_iff.mpr
          ⟨((hu_cd t).differentiable (by norm_num)).differentiableOn, fun x _ ↦ ?_⟩,
        ((differentiable_const (-2 : ℝ)).mul
          (proj (𝕜 := ℝ) (0 : Fin 3)).differentiable).differentiableOn,
        fun x _ ↦ ⟨by dsimp only; exact differentiableAt_const _, ?_⟩⟩, ?_⟩
    · rw [pointwiseDiv_apply, hu_fd t, ContinuousLinearMap.coe_smulRight,
        LinearMap.trace_smulRight]
      simp
    · have hdt : deriv (fun s : ℝ ↦ u w x s) t = 0 := deriv_const _ _
      have hconv : directionalConvection (fun y ↦ u w y t) (fun y ↦ u w y t) x = 0 := by
        rw [directionalConvection_apply, hu_fd t]; simp [u]
      have hlap : Δ (fun y : Vec3 ↦ u w y t) x = (-2 : ℝ) • single (0 : Fin 3) (1 : ℝ) := by
        have hf_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u w y t)) x :=
          ((hu_cd t).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
          hf_diff]
        let e0 : Vec3 := single (0 : Fin 3) 1
        have hfd_fun : ∀ y : Vec3, fderiv ℝ (fun z ↦ u w z t) y =
            ((-2 * y 1) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight e0 := hu_fd t
        simp_rw [hfd_fun, EuclideanSpace.basisFun_apply]
        rw [Fin.sum_univ_three]
        have h02 : ∀ k : Fin 3, k ≠ 1 → fderiv ℝ (fun y : Vec3 ↦
            (((-2 * y 1) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight e0)
              (single k 1)) x (single k 1) = 0 := fun k hk ↦ by
          have hzero : (fun y : Vec3 ↦
              (((-2 * y 1) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight e0)
                (single k 1)) = 0 := by
            ext y m; simp [hk.symm]
          rw [hzero]; simp
        have h1 : fderiv ℝ (fun y : Vec3 ↦
            (((-2 * y 1) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight e0)
              (single (1 : Fin 3) 1)) x (single (1 : Fin 3) 1) = (-2 : ℝ) • e0 := by
          have hfun1 : (fun y : Vec3 ↦
              (((-2 * y 1) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight e0)
                (single (1 : Fin 3) 1)) = fun y : Vec3 ↦ (-2 * y 1) • e0 := by
            ext y m; simp
          have hfd1 : HasFDerivAt (fun y : Vec3 ↦ (-2 * y 1) • e0)
              (((-2 : ℝ) • (proj (𝕜 := ℝ) (1 : Fin 3))).smulRight e0) x :=
            ((proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul (-2 : ℝ)).smul_const e0
          rw [hfun1, hfd1.fderiv]; simp
        rw [h02 0 (by decide), h1, h02 2 (by decide), zero_add, add_zero]
      have hgp : ∇ (fun y : Vec3 ↦ p w y t) x = (-2 : ℝ) • single 0 (1 : ℝ) := by
        have hfdp : fderiv ℝ (fun y : Vec3 ↦ p w y t) x =
            (-2 : ℝ) • (proj (𝕜 := ℝ) (0 : Fin 3)) := by
          change fderiv ℝ (fun y : Vec3 ↦ -2 * y 0) x = _
          simpa using ((proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (-2)).fderiv
        ext m
        have hm : (∇ (fun y : Vec3 ↦ p w y t) x) m =
            ⟪∇ (fun y : Vec3 ↦ p w y t) x, single m 1⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single m]
          · simp
          · intro j _ hjm; simp [hjm]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        rw [hm, inner_gradient_left, hfdp]
        simp only [PiLp.smul_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.single_apply]
        fin_cases m <;> simp
      change deriv (fun s : ℝ ↦ u w x s) t +
          directionalConvection (fun y ↦ u w y t) (fun y ↦ u w y t) x -
          (1 : ℝ) • Δ (fun y ↦ u w y t) x + ∇ (fun y ↦ p w y t) x = 0
      rw [hdt, hconv, hlap, hgp, one_smul]
      ext m; fin_cases m <;> simp
    · intro t _
      refine ⟨(hth_cd t).contDiffOn, fun x _ ↦ ⟨differentiableAt_const _, ?_⟩⟩
      have hdt : timeDeriv (theta w) x t = 0 := by rw [timeDeriv_apply]; exact deriv_const _ _
      have hconv : (∑ k : Fin 3, u w x t k * coordDeriv (fun y ↦ theta w y t) k x) = 0 := by
        simp [coordDeriv_apply, hth_fd, u]
      have hlap : Δ (fun y : Vec3 ↦ theta w y t) x = 0 := by
        have hf1 : fderiv ℝ (fun y : Vec3 ↦ theta w y t) =
            fun _ ↦ (proj (𝕜 := ℝ) (1 : Fin 3)) := funext (hth_fd t)
        rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
      rw [hdt, hconv, hlap, mul_zero, add_zero, sub_zero]
  have hdom_time : ∀ (F : Bool → Vec3 → ℝ → ℝ), (∀ w x s, F w x s = F w x 0) →
      ∀ x ∈ univ, @HasTimeDerivDominated Bool ms μ univ (fun w s ↦ F w x s) := by
    intro F hF x _ t _
    refine ⟨univ, Filter.univ_mem, fun _ ↦ 0, integrable_zero _ _ _,
      fun _ _ ↦ hmeas_bool _, hint_bool _, Filter.Eventually.of_forall fun w _ _ ↦ ?_⟩
    have hconst : (fun s ↦ F w x s) = fun _ ↦ F w x 0 := funext (hF w x)
    dsimp only; rw [hconst]; exact ⟨differentiableAt_const _, by simp⟩
  have hdom_sp1 : ∀ (F : Bool → Vec3 → ℝ), (∀ w, ContDiff ℝ 1 (F w)) →
      @HasSpatialFDerivDominated Bool ms μ univ F := by
    intro F hF x _
    let B : ℝ := ‖fderiv ℝ (F true) x‖ + ‖fderiv ℝ (F false) x‖ + 1
    have hopen : ∀ w : Bool, {y : Vec3 | ‖fderiv ℝ (F w) y‖ < B} ∈ 𝓝 x := fun w ↦ by
      have hcont : Continuous fun y : Vec3 ↦ ‖fderiv ℝ (F w) y‖ :=
        continuous_norm.comp ((hF w).continuous_fderiv one_ne_zero)
      have hx_lt : ‖fderiv ℝ (F w) x‖ < B := by
        cases w <;> dsimp [B] <;> linarith [norm_nonneg (fderiv ℝ (F true) x),
          norm_nonneg (fderiv ℝ (F false) x)]
      exact hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hx_lt)
    refine ⟨{y | ‖fderiv ℝ (F true) y‖ < B} ∩ {y | ‖fderiv ℝ (F false) y‖ < B},
      Filter.inter_mem (hopen true) (hopen false), fun _ ↦ B, integrable_const _,
      fun _ _ ↦ hmeas_bool _, hint_bool _, Filter.Eventually.of_forall fun w y hy ↦ ?_⟩
    refine ⟨(hF w).differentiable one_ne_zero y, ?_⟩
    cases w
    · exact hy.2.le
    · exact hy.1.le
  have hdom_sp2 : ∀ (F : Bool → Vec3 → ℝ), (∀ w, ContDiff ℝ 2 (F w)) →
      @HasSpatialSecondDerivDominated Bool ms μ univ F := by
    intro F hF
    refine ⟨hdom_sp1 F fun w ↦ (hF w).of_le one_le_two, fun x _ ↦ ?_⟩
    let B : ℝ := ‖fderiv ℝ (fderiv ℝ (F true)) x‖ + ‖fderiv ℝ (fderiv ℝ (F false)) x‖ + 1
    have hopen : ∀ w : Bool, {y : Vec3 | ‖fderiv ℝ (fderiv ℝ (F w)) y‖ < B} ∈ 𝓝 x := fun w ↦ by
      have hfd_cd : ContDiff ℝ 1 (fderiv ℝ (F w)) := (hF w).fderiv_right (m := 1) le_rfl
      have hcont : Continuous fun y : Vec3 ↦ ‖fderiv ℝ (fderiv ℝ (F w)) y‖ :=
        continuous_norm.comp (hfd_cd.continuous_fderiv one_ne_zero)
      have hx_lt : ‖fderiv ℝ (fderiv ℝ (F w)) x‖ < B := by
        cases w <;> dsimp [B] <;> linarith [norm_nonneg (fderiv ℝ (fderiv ℝ (F true)) x),
          norm_nonneg (fderiv ℝ (fderiv ℝ (F false)) x)]
      exact hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hx_lt)
    refine ⟨{y | ‖fderiv ℝ (fderiv ℝ (F true)) y‖ < B} ∩
        {y | ‖fderiv ℝ (fderiv ℝ (F false)) y‖ < B},
      Filter.inter_mem (hopen true) (hopen false), fun _ ↦ B, integrable_const _,
      Filter.Eventually.of_forall fun w y hy ↦ ?_⟩
    refine ⟨((hF w).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero y, ?_⟩
    cases w
    · exact hy.2.le
    · exact hy.1.le
  have hu_cd_comp : ∀ (w : Bool) (t : ℝ) (i : Fin 3), ContDiff ℝ 2 (fun y : Vec3 ↦ u w y t i) :=
    fun w _ i ↦ (proj (𝕜 := ℝ) i).contDiff.comp
      (((contDiff_const.sub ((proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        contDiff_const).smul contDiff_const)
  have hth_cd_comp : ∀ (w : Bool) (t : ℝ), ContDiff ℝ 2 (fun y : Vec3 ↦ theta w y t) :=
    fun _ _ ↦ (proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const
  refine ⟨Bool, ms, μ, hprob, u, p, theta, u1Mean, thetaMean, pMean, tau, qTheta, ?_, rfl, rfl⟩
  rw [isDevelopedChannelEnsemble_iff]
  refine ⟨isOpen_univ, isOpen_univ, hsys, fun x _ t _ ↦ ?_,
    fun x hx i ↦ hdom_time (fun w y s ↦ u w y s i) (fun _ _ _ ↦ rfl) x hx,
    hdom_time theta (fun _ _ _ ↦ rfl),
    fun t _ i ↦ hdom_sp2 (fun w y ↦ u w y t i) fun w ↦ hu_cd_comp w t i,
    fun t _ ↦ hdom_sp2 (fun w y ↦ theta w y t) fun w ↦ hth_cd_comp w t,
    fun _ _ ↦ hdom_sp1 (fun w y ↦ p w y 0) fun _ ↦
      contDiff_const.mul (proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
    fun t _ i k ↦ hdom_sp1 (fun w y ↦ u w y t i * u w y t k) fun w ↦
      (hu_cd_comp w t i).of_le one_le_two |>.mul ((hu_cd_comp w t k).of_le one_le_two),
    fun t _ k ↦ hdom_sp1 (fun w y ↦ theta w y t * u w y t k) fun w ↦
      (hth_cd_comp w t).of_le one_le_two |>.mul ((hu_cd_comp w t k).of_le one_le_two)⟩
  have hu0 : @ensembleAvg Bool ms μ ℝ _ _ (fun w ↦ u w x t 0) = u1Mean (x 1) := by
    rw [havg_bool]; simp [u, ε, u1Mean]; ring
  have hu1 : @ensembleAvg Bool ms μ ℝ _ _ (fun w ↦ u w x t 1) = 0 := by
    rw [havg_bool]; simp [u]
  have hu2 : @ensembleAvg Bool ms μ ℝ _ _ (fun w ↦ u w x t 2) = 0 := by
    rw [havg_bool]; simp [u]
  have hp0 : @ensembleAvg Bool ms μ ℝ _ _ (fun w ↦ p w x t) = pMean (x 0) (x 1) := by
    rw [havg_bool]; simp [p, pMean]
  have hth0 : @ensembleAvg Bool ms μ ℝ _ _ (fun w ↦ theta w x t) = thetaMean (x 1) := by
    rw [havg_bool]; simp [theta, ε, thetaMean]; ring
  have hfluct_u : ∀ (i : Fin 3) (w : Bool),
      @fluctuation Bool ms μ ℝ _ _ (fun w' ↦ u w' x t i) w = if i = 0 then ε w else 0 := by
    intro i w
    rw [fluctuation_apply]
    fin_cases i
    · change u w x t 0 - @ensembleAvg Bool ms μ ℝ _ _ (fun w' ↦ u w' x t 0) = _
      rw [hu0]; simp [u, u1Mean]
    · change u w x t 1 - @ensembleAvg Bool ms μ ℝ _ _ (fun w' ↦ u w' x t 1) = _
      rw [hu1]; simp [u]
    · change u w x t 2 - @ensembleAvg Bool ms μ ℝ _ _ (fun w' ↦ u w' x t 2) = _
      rw [hu2]; simp [u]
  have hfluct_th : ∀ w : Bool,
      @fluctuation Bool ms μ ℝ _ _ (fun w' ↦ theta w' x t) w = ε w := fun w ↦ by
    rw [fluctuation_apply, hth0]; simp [theta, thetaMean]
  refine ⟨hu0, hu1, hu2, hp0, hth0, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [reynoldsStress_apply, havg_bool]
    simp only [hfluct_u]
    fin_cases i <;> fin_cases j <;>
      · dsimp only [ε, tau]; simp
  · rw [turbHeatFlux_apply, havg_bool]
    simp only [hfluct_u, hfluct_th]
    fin_cases i <;>
      · dsimp only [ε, qTheta]; simp

end ChannelMeanEquations

end Papers.arxiv_2401_16047

end
