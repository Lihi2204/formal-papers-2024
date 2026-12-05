module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Johnny, Shahrokh Valaee, "Reflection
   Map Construction: Enhancing and Speeding Up Indoor Localization", arXiv:2406.00563 (v1),
   https://arxiv.org/abs/2406.00563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2406_00563.AccuracyBound

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bayesian Posterior, 2D Gaussian Score, AoA Pre-Localization, and Gradient Ascent

This module formalizes Sections V.B–V.D (`main.tex:719-800`) of Johnny and Valaee
(`arXiv:2406.00563v1`):

- **Section V.B — Maximum A Posteriori and Gaussian Likelihood Score** (Eqs. (21)–(28),
  `main.tex:719-765`):
  - `bayesPosteriorDensity`, `bayesPosteriorDensity_le_iff`, and
    `bayesPosteriorDensity_likelihoodIntegral2D_le_iff` (Eqs. (21)–(28)): under uniform prior
    $f_P(\hat{\mathbf{p}}_u) > 0$, fixed marginal $f_{\bar{M}}(\mathcal{M}_e) > 0$, uniform
    reflector density $c_{\mathrm{fs}} > 0$, and $\det(\mathbf{V}_i) > 0$, comparing the MAP
    posterior densities $f_{P \mid \bar{M}}(\hat{\mathbf{p}}_u \mid \mathcal{M}_e)$ reduces to
    comparing the score function $Q(\hat{\mathbf{p}}_u)$.
  - Two-dimensional Gaussian normalization (`integral_exp_neg_half_quadForm_finTwo` and
    `integral_gaussian2D_pdf_eq_one`) via Fubini's theorem, completing the square, and Mathlib's
    1D Gaussian integral `integral_gaussian`, instantiated directly on
    `V = reflectorCovMatrixOf c0 d_ub φ M_meas varM`.
  - Counterexample `printedGaussianPrefactor2D_counterexample` to the printed 1D prefactor
    $\det(\mathbf{V}_i)^{-1/2} / \sqrt{2\pi}$ in Eqs. (26)–(27) (`main.tex:754, 756`), which
    integrates over $\mathbb{R}^2$ to $\sqrt{2\pi} \ne 1$.
  - Reflector residual `reflectorResidual`, score function `localizationScore` (Eq. (28),
    `main.tex:763`) using canonical `dotProduct u.ofLp (V_inv i *ᵥ u.ofLp)`, nonnegativity,
    Bochner integrability on finite-volume sets, and likelihood factorization
    `likelihoodIntegral_eq_prefactor_mul_score`.
- **Section V.C — AoA Sector Pre-Processing and Pre-Localization Region** (Eqs. (29)–(30),
  `main.tex:766-783`):
  - `sectorHalfWidth` ($\delta_i = k \sqrt{\mathrm{var}(\theta_i)}$), `sectorReflectorSet`
    ($\mathcal{M}_s(\theta_i)$) defined via `Real.arctan2` from
    `PaperLib.Geometry.Euclidean.AnnularSector` with exact inner-product characterization
    `mem_sectorReflectorSet_iff_inner_unitDir`, measurability `measurableSet_sectorReflectorSet`,
    and `aoaRayLocus` inclusion `mem_sectorReflectorSet_of_mem_aoaRayLocus`.
  - `localSectorRegion` ($\mathcal{K}(\theta_i)$, Eq. (29)) and `preLocalizationRegion`
    ($\mathcal{K}(\mathcal{M}_e) = \bigcap_{i=1}^n \mathcal{K}(\theta_i)$, Eq. (30)), proving
    $\mathbf{p}_u \in \mathcal{K}(\mathcal{M}_e)$ whenever active first-order reflectors satisfy
    ToA bounds (`mem_preLocalizationRegion_of_active_reflectors` and
    `mem_preLocalizationRegion_of_aoaRay_toaWindow`).
- **Section V.D — Sector-Restricted Score and Gradient Ascent** (Eqs. (31)–(32),
  `main.tex:784-800`):
  - `sectorLocalizationScore` (Eq. (31)), `sectorLocalizationScore_le_localizationScore`
    ($Q_{\mathrm{sec}}(\hat{\mathbf{p}}_u) \le Q(\hat{\mathbf{p}}_u)$), and Fréchet
    differentiability `differentiableAt_sectorLocalizationScore` on the open ToA ball.
  - Fréchet differentiability `differentiableAt_localizationScore` of $Q(\hat{\mathbf{p}}_u)$ via
    dominated differentiation under the integral sign
    (`hasFDerivAt_integral_of_dominated_of_fderiv_le`).
  - `gradientAscentStep` (Eq. (32)), stationary-point characterization, positive directional step
    inner product, local strict ascent `exists_pos_strictAscent_gradientAscentStep`,
    `exists_pos_strictAscent_localizationScore`, and
    `exists_pos_strictAscent_sectorLocalizationScore`, coordinate finite-difference limits
    `tendsto_finiteDiff_x_gradient` and `tendsto_finiteDiff_y_gradient` (`main.tex:800`), and
    joint non-vacuity witness `localizationStrategy_nonvacuous`.

## Main declarations

- `Papers.arxiv_2406_00563.bayesPosteriorDensity`,
  `Papers.arxiv_2406_00563.bayesPosteriorDensity_le_iff`,
  `Papers.arxiv_2406_00563.bayesPosteriorDensity_likelihoodIntegral2D_le_iff`.
- `Papers.arxiv_2406_00563.integral_exp_neg_half_quadForm_finTwo`,
  `Papers.arxiv_2406_00563.integral_gaussian2D_pdf_eq_one`,
  `Papers.arxiv_2406_00563.integral_gaussian2D_reflectorCovMatrixOf_eq_one`,
  `Papers.arxiv_2406_00563.printedGaussianPrefactor2D_counterexample`.
- `Papers.arxiv_2406_00563.reflectorResidual`, `Papers.arxiv_2406_00563.localizationScore`,
  `Papers.arxiv_2406_00563.localizationScore_nonneg`,
  `Papers.arxiv_2406_00563.integrableOn_localizationScore_integrand`,
  `Papers.arxiv_2406_00563.likelihoodIntegral_eq_prefactor_mul_score`,
  `Papers.arxiv_2406_00563.likelihoodIntegral2D_eq_prefactor_mul_score`.
- `Papers.arxiv_2406_00563.sectorHalfWidth`, `Papers.arxiv_2406_00563.sectorReflectorSet`,
  `Papers.arxiv_2406_00563.mem_sectorReflectorSet_iff_inner_unitDir`,
  `Papers.arxiv_2406_00563.measurableSet_sectorReflectorSet`,
  `Papers.arxiv_2406_00563.mem_sectorReflectorSet_of_mem_aoaRayLocus`,
  `Papers.arxiv_2406_00563.localSectorRegion`, `Papers.arxiv_2406_00563.preLocalizationRegion`,
  `Papers.arxiv_2406_00563.mem_preLocalizationRegion_of_active_reflectors`,
  `Papers.arxiv_2406_00563.mem_preLocalizationRegion_of_aoaRay_toaWindow`.
- `Papers.arxiv_2406_00563.sectorLocalizationScore`,
  `Papers.arxiv_2406_00563.sectorLocalizationScore_le_localizationScore`,
  `Papers.arxiv_2406_00563.differentiableAt_localizationScore`,
  `Papers.arxiv_2406_00563.differentiableAt_sectorLocalizationScore`,
  `Papers.arxiv_2406_00563.gradientAscentStep`,
  `Papers.arxiv_2406_00563.exists_pos_strictAscent_gradientAscentStep`,
  `Papers.arxiv_2406_00563.exists_pos_strictAscent_localizationScore`,
  `Papers.arxiv_2406_00563.exists_pos_strictAscent_sectorLocalizationScore`,
  `Papers.arxiv_2406_00563.tendsto_finiteDiff_x_gradient`,
  `Papers.arxiv_2406_00563.tendsto_finiteDiff_y_gradient`,
  `Papers.arxiv_2406_00563.localizationStrategy_nonvacuous`.

## Source correspondence

- `\label{opt}`, Eqs. (21)–(28) (`main.tex:721-764`): `bayesPosteriorDensity`,
  `bayesPosteriorDensity_le_iff`, `bayesPosteriorDensity_likelihoodIntegral2D_le_iff`.
- Eqs. (26)–(27) (`\label{int1}`, `main.tex:750-758`):
  `integral_exp_neg_half_quadForm_finTwo`, `integral_gaussian2D_pdf_eq_one`,
  `integral_gaussian2D_reflectorCovMatrixOf_eq_one`,
  `printedGaussianPrefactor2D_counterexample`, `likelihoodIntegral_eq_prefactor_mul_score`,
  `likelihoodIntegral2D_eq_prefactor_mul_score`.
- `\label{scorefunction}`, Eq. (28) (`main.tex:761-764`): `reflectorResidual`,
  `localizationScore`, `localizationScore_nonneg`, `integrableOn_localizationScore_integrand`.
- Section V.C, Eqs. (29)–(30) (`main.tex:766-783`): `sectorHalfWidth`, `sectorReflectorSet`,
  `mem_sectorReflectorSet_iff_inner_unitDir`, `measurableSet_sectorReflectorSet`,
  `mem_sectorReflectorSet_of_mem_aoaRayLocus`, `localSectorRegion`, `mem_localSectorRegion_iff`,
  `preLocalizationRegion`, `mem_preLocalizationRegion_iff`,
  `mem_preLocalizationRegion_of_active_reflectors`,
  `mem_preLocalizationRegion_of_aoaRay_toaWindow`.
- Section V.D, Eqs. (31)–(32) (`\label{scorefunction2}`, `main.tex:784-800`):
  `sectorLocalizationScore`, `sectorLocalizationScore_le_localizationScore`,
  `differentiableAt_localizationScore`, `differentiableAt_sectorLocalizationScore`,
  `gradientAscentStep`, `gradientAscentStep_eq_self_iff`, `inner_gradientAscentStep_sub_pos`,
  `exists_pos_strictAscent_gradientAscentStep`, `exists_pos_strictAscent_localizationScore`,
  `exists_pos_strictAscent_sectorLocalizationScore`, `tendsto_finiteDiff_x_gradient`,
  `tendsto_finiteDiff_y_gradient`, `localizationStrategy_nonvacuous`.

## Formalization notes

- In Section V.B, Eqs. (26)–(27) (`\label{int1}`, `main.tex:754, 756`), each
  2D Gaussian factor over $\mathbf{s} \in \mathbb{R}^2$ is written with the 1D normalization
  prefactor $\det(\mathbf{V}_i)^{-1/2} / \sqrt{2\pi}$ instead of the 2D normalization
  prefactor $\det(\mathbf{V}_i)^{-1/2} / (2\pi)$. `integral_gaussian2D_pdf_eq_one` proves that
  $\det(\mathbf{V})^{-1/2} / (2\pi)$ normalizes the 2D Gaussian to $1$, whereas
  `printedGaussianPrefactor2D_counterexample` proves that the printed 1D prefactor integrates
  over $\mathbb{R}^2$ to $\sqrt{2\pi} \ne 1$. Because the prefactor is independent of
  $\hat{\mathbf{p}}_u$, maximizing Eq. (28) (`localizationScore`) is unaffected.
-/

public section

open MeasureTheory Filter Topology
open scoped EuclideanGeometry InnerProductSpace Matrix

namespace Papers.arxiv_2406_00563

/-! ### Section V.B: Bayesian posterior, 2D Gaussian normalization, and score function -/

/-- Bayes posterior density $f_{P \mid \bar{M}}(\hat{\mathbf{p}}_u \mid \mathcal{M}_e) =
\frac{f_{\bar{M} \mid P}(\mathcal{M}_e \mid \hat{\mathbf{p}}_u) f_P(\hat{\mathbf{p}}_u)}
{f_{\bar{M}}(\mathcal{M}_e)}$ (Section V.B, Eq. (22), `main.tex:729`). -/
noncomputable def bayesPosteriorDensity (likelihood prior marginal : ℝ) : ℝ :=
  likelihood * prior / marginal

theorem bayesPosteriorDensity_def (likelihood prior marginal : ℝ) :
    bayesPosteriorDensity likelihood prior marginal = likelihood * prior / marginal := by
  unfold bayesPosteriorDensity; rfl

/-- Under uniform prior $f_P(\hat{\mathbf{p}}_u_1) = f_P(\hat{\mathbf{p}}_u_2) > 0$ and fixed
marginal $f_{\bar{M}}(\mathcal{M}_e) > 0$, comparing MAP posterior densities reduces to
comparing likelihoods (Eqs. (21)–(22), `main.tex:724–732`). -/
theorem bayesPosteriorDensity_le_iff {L₁ L₂ prior marginal : ℝ} (hprior : 0 < prior)
    (hmarg : 0 < marginal) :
    bayesPosteriorDensity L₁ prior marginal ≤ bayesPosteriorDensity L₂ prior marginal ↔
      L₁ ≤ L₂ := by
  rw [bayesPosteriorDensity_def, bayesPosteriorDensity_def,
    div_le_div_iff_of_pos_right hmarg, mul_le_mul_iff_left₀ hprior]

private noncomputable def point2DToProd : Point2D ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_point2DToProd :
    MeasurePreserving point2DToProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem point2DToProd_symm_apply (p : ℝ × ℝ) :
    point2DToProd.symm p = point2D p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private theorem dotProduct_mulVec_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    dotProduct (point2D x y).ofLp (M *ᵥ (point2D x y).ofLp) =
      M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, point2D_apply_zero, point2D_apply_one]
  ring

private theorem posDef_finTwo_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (hPos : M.PosDef) :
    0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M.det ∧ M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hSymm 0) 1
  exact ⟨hPos.diag_pos (i := 0), hPos.diag_pos (i := 1), hPos.det_pos, by
    rw [Matrix.det_fin_two, h10]; ring⟩

/-- Exact 2D Gaussian integral for any symmetric positive-definite $2 \times 2$ matrix $M$:
$$\int_{\mathbb{R}^2} \exp\left(-\frac{1}{2} \mathbf{u}^T M \mathbf{u}\right) d\mathbf{u} =
\frac{2\pi}{\sqrt{\det M}}.$$ -/
theorem integral_exp_neg_half_quadForm_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (hPos : M.PosDef) :
    (∫ u : Point2D, Real.exp (-(1 / 2 : ℝ) * dotProduct u.ofLp (M *ᵥ u.ofLp))) =
      2 * Real.pi / Real.sqrt M.det := by
  obtain ⟨hA, _, hdet, hdet_eq⟩ := posDef_finTwo_entries hSymm hPos
  have h10 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hSymm 0) 1
  set A := M 0 0
  set B := M 0 1
  set C := M 1 1
  set a : ℝ := A / 2
  set c : ℝ := M.det / (2 * A)
  have ha_pos : 0 < a := by positivity
  have hc_pos : 0 < c := by positivity
  have hexp_split : ∀ x y : ℝ,
      Real.exp (-(1 / 2 : ℝ) * dotProduct (point2D x y).ofLp (M *ᵥ (point2D x y).ofLp)) =
        Real.exp (-a * (x + B / A * y) ^ 2) * Real.exp (-c * y ^ 2) := fun x y ↦ by
    rw [← Real.exp_add]; congr 1
    rw [dotProduct_mulVec_finTwo, h10]
    have hdet_id : A * C - B ^ 2 = M.det := hdet_eq.symm
    dsimp only [a, c]; field_simp [hA.ne']; rw [← hdet_id]; ring
  let G : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-a * (p.1 + B / A * p.2) ^ 2) * Real.exp (-c * p.2 ^ 2)
  have hrew : (∫ u : Point2D, Real.exp (-(1 / 2 : ℝ) * dotProduct u.ofLp (M *ᵥ u.ofLp))) =
      ∫ p : ℝ × ℝ, G p := by
    rw [← measurePreserving_point2DToProd.symm.integral_comp']
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [G]; rw [point2DToProd_symm_apply, hexp_split p.1 p.2]
  have hG_int_x : ∀ y : ℝ, Integrable (fun x : ℝ ↦ G (x, y)) volume := fun y ↦ by
    have h0 : Integrable
        (fun x : ℝ ↦ Real.exp (-a * (x + B / A * y) ^ 2) * Real.exp (-c * y ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq ha_pos).comp_add_right (B / A * y)).mul_const
        (Real.exp (-c * y ^ 2))
    exact h0
  have hG_x_val : ∀ y : ℝ,
      (∫ x : ℝ, G (x, y)) = Real.sqrt (Real.pi / a) * Real.exp (-c * y ^ 2) := fun y ↦ by
    simp only [G, integral_mul_const]
    rw [integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (B / A * y),
      integral_gaussian a]
  have hG_norm_int : Integrable (fun y : ℝ ↦ ∫ x : ℝ, ‖G (x, y)‖) volume := by
    have h_eq : (fun y : ℝ ↦ ∫ x : ℝ, ‖G (x, y)‖) =
        fun y : ℝ ↦ Real.sqrt (Real.pi / a) * Real.exp (-c * y ^ 2) := by
      ext y
      have h_nonneg : ∀ x : ℝ, ‖G (x, y)‖ = G (x, y) := fun x ↦
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      simp_rw [h_nonneg, hG_x_val y]
    exact h_eq ▸ (integrable_exp_neg_mul_sq hc_pos).const_mul _
  have hG_prod : Integrable G (volume.prod volume) :=
    (integrable_prod_iff' (by fun_prop : Measurable G).aestronglyMeasurable).mpr
      ⟨.of_forall hG_int_x, hG_norm_int⟩
  rw [hrew, Measure.volume_eq_prod, integral_prod_symm G hG_prod]
  simp_rw [hG_x_val]
  rw [integral_const_mul, integral_gaussian c,
    ← Real.sqrt_mul (div_nonneg Real.pi_pos.le ha_pos.le)]
  have h_frac : (Real.pi / a) * (Real.pi / c) = (2 * Real.pi) ^ 2 / M.det := by
    dsimp only [a, c]; field_simp [hA.ne', hdet.ne']
  rw [h_frac, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Normalized 2D Gaussian probability density over `Point2D` integrates to `1` for any
symmetric positive-definite $2 \times 2$ covariance matrix $V$:
$$\int_{\mathbb{R}^2} \frac{\det(V)^{-1/2}}{2\pi}
\exp\left(-\frac{1}{2} \mathbf{u}^T V^{-1} \mathbf{u}\right) d\mathbf{u} = 1.$$ -/
theorem integral_gaussian2D_pdf_eq_one {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : V.IsSymm) (hPos : V.PosDef) :
    (∫ u : Point2D, (V.det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) *
      Real.exp (-(1 / 2 : ℝ) * dotProduct u.ofLp (V⁻¹ *ᵥ u.ofLp))) = 1 := by
  have hV_det_pos : 0 < V.det := hPos.det_pos
  have hV_inv_det : (V⁻¹).det = V.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [integral_const_mul, integral_exp_neg_half_quadForm_finTwo hSymm.inv hPos.inv,
    hV_inv_det, Real.sqrt_inv, div_inv_eq_mul,
    Real.rpow_neg hV_det_pos.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hV_det_pos).ne', (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- Direct instantiation of `integral_gaussian2D_pdf_eq_one` on the Section II / Appendix A
reflector covariance matrix `V = reflectorCovMatrixOf c0 d_ub φ M_meas varM`. -/
theorem integral_gaussian2D_reflectorCovMatrixOf_eq_one {c0 d_ub : ℝ} (hc0 : 0 < c0)
    (hd : 0 ≤ d_ub) (φ : ℝ) {M_meas : PathMeasurement} (hτ : d_ub < c0 * M_meas.toa)
    {varM : MeasurementVariance} (hθ : 0 < varM.varAoa) (hτ_var : 0 < varM.varToa) :
    let V := reflectorCovMatrixOf c0 d_ub φ M_meas varM
    (∫ u : Point2D, (V.det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) *
      Real.exp (-(1 / 2 : ℝ) * dotProduct u.ofLp (V⁻¹ *ᵥ u.ofLp))) = 1 := by
  intro V
  have hSymm : V.IsSymm :=
    (show V = reflectorCovMatrixOf c0 d_ub φ M_meas varM from rfl) ▸
      reflectorCovMatrixOf_def c0 d_ub φ M_meas varM ▸ reflectorCovMatrix_isSymm _ _ _ _ _ _
  have hPos : V.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun u hu ↦ by
    simpa [V, reflectorCovMatrixOf_def] using reflectorCovMatrix_quadForm_pos
      (reflectorRadius_pos hd hτ φ M_meas.aoa).ne'
      (reflectorRadiusDerivTau_pos hc0 hd hτ φ M_meas.aoa).ne' hθ hτ_var hu
  exact integral_gaussian2D_pdf_eq_one hSymm hPos

/-- Counterexample to the printed 1D Gaussian normalization prefactor
$\det(\mathbf{V}_i)^{-1/2} / \sqrt{2\pi}$ in Section V.B, Eqs. (26)–(27)
(`main.tex:754, 756`): over $\mathbf{u} \in \mathbb{R}^2$, the printed integrand integrates
to $\sqrt{2\pi} \ne 1$ (e.g. for $V = 1$, where $\det V = 1$). -/
theorem printedGaussianPrefactor2D_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∫ u : Point2D, (V.det ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) *
      Real.exp (-(1 / 2 : ℝ) * dotProduct u.ofLp (V⁻¹ *ᵥ u.ofLp))) =
      Real.sqrt (2 * Real.pi) ∧
      Real.sqrt (2 * Real.pi) ≠ 1 := by
  intro V
  have hint :
      (∫ u : Point2D, (V.det ^ (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct u.ofLp (V⁻¹ *ᵥ u.ofLp))) =
        Real.sqrt (2 * Real.pi) := by
    have h1Pos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isSymm_one fun u hu ↦ by
        simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
        by_contra hle
        have hle' : u 0 * u 0 + u 1 * u 1 ≤ 0 := not_lt.mp hle
        have hu0 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
        have hu1 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
        apply hu; ext i; fin_cases i <;> simp [hu0, hu1]
    rw [integral_const_mul,
      integral_exp_neg_half_quadForm_finTwo Matrix.isSymm_one.inv h1Pos.inv]
    simp only [V, inv_one, Matrix.det_one, Real.one_rpow, Real.sqrt_one, div_one, one_div]
    have hsne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = Real.sqrt (2 * Real.pi) := inv_mul_cancel_left₀ hsne _
  refine ⟨hint, fun heq ↦ ?_⟩
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 1 ^ 2 := by rw [heq]
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq
  linarith [Real.two_le_pi]

/-- Residual vector $\mathbf{u}_i = \mathcal{J}((\tau_i, \theta_i), \hat{\mathbf{p}}_u) -
\mathbf{s}$ between the mapped reflector point and a reflector map point $\mathbf{s}$
(Section V.B, `main.tex:760`). -/
noncomputable def reflectorResidual (c0 τ θ : ℝ) (p_hat s : Point2D) : Point2D :=
  reflectorMap c0 τ θ p_hat - s

theorem reflectorResidual_def (c0 τ θ : ℝ) (p_hat s : Point2D) :
    reflectorResidual c0 τ θ p_hat s = reflectorMap c0 τ θ p_hat - s := by
  unfold reflectorResidual; rfl

@[simp]
theorem reflectorResidual_self (c0 τ θ : ℝ) (p_hat : Point2D) :
    reflectorResidual c0 τ θ p_hat (reflectorMap c0 τ θ p_hat) = 0 := by
  rw [reflectorResidual_def, sub_self]

/-- Localization score function
$$Q(\hat{\mathbf{p}}_u) = \int_{\mathbf{s} \in \mathcal{M}_s}
\exp\left(-\frac{1}{2}\sum_{i=1}^n \mathbf{u}_i \mathbf{V}_i^{-1} \mathbf{u}_i^T\right)
d\mathbf{s}$$
(Section V.B, Eq. (28), `main.tex:761-764`), using canonical Mathlib
`dotProduct u.ofLp (V_inv i *ᵥ u.ofLp)`. -/
noncomputable def localizationScore (M_s : Set Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (p_hat : Point2D) : ℝ :=
  ∫ s in M_s, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
    dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
      (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))

theorem localizationScore_def (M_s : Set Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (p_hat : Point2D) :
    localizationScore M_s c0 M V_inv p_hat =
      ∫ s in M_s, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
        dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
          (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp)) := by
  unfold localizationScore; rfl

/-- Nonnegativity of `localizationScore` (Eq. (28)). -/
theorem localizationScore_nonneg (M_s : Set Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (p_hat : Point2D) :
    0 ≤ localizationScore M_s c0 M V_inv p_hat := by
  rw [localizationScore_def]
  exact setIntegral_nonneg_of_ae_restrict (.of_forall fun _ ↦ (Real.exp_pos _).le)

private theorem continuous_quadForm_residual (c0 : ℝ) (M_i : PathMeasurement)
    (V_inv_i : Matrix (Fin 2) (Fin 2) ℝ) (p_hat : Point2D) :
    Continuous (fun s : Point2D ↦
      dotProduct (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp
        (V_inv_i *ᵥ (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp)) := by
  have h0 : Continuous fun s : Point2D ↦
      (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp 0 := by
    simp only [reflectorResidual_def]
    exact (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.comp
      (continuous_const.sub continuous_id)
  have h1 : Continuous fun s : Point2D ↦
      (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp 1 := by
    simp only [reflectorResidual_def]
    exact (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.comp
      (continuous_const.sub continuous_id)
  have h_eq :
      (fun s : Point2D ↦
        dotProduct (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp
          (V_inv_i *ᵥ (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp)) =
        fun s : Point2D ↦
          let u0 := (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp 0
          let u1 := (reflectorResidual c0 M_i.toa M_i.aoa p_hat s).ofLp 1
          u0 * (V_inv_i 0 0 * u0 + V_inv_i 0 1 * u1) +
            u1 * (V_inv_i 1 0 * u0 + V_inv_i 1 1 * u1) := by
    ext s; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [h_eq]
  exact (h0.mul ((continuous_const.mul h0).add (continuous_const.mul h1))).add
    (h1.mul ((continuous_const.mul h0).add (continuous_const.mul h1)))

/-- Integrability of the exponential Gaussian score integrand on any finite-volume measurable set
`M_s` when every inverse covariance matrix `V_inv i` is positive semidefinite. -/
theorem integrableOn_localizationScore_integrand {M_s : Set Point2D}
    (_hM_meas : MeasurableSet M_s) (hM_vol : volume M_s < ⊤) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hV : ∀ i : Fin n, (V_inv i).PosSemidef) (p_hat : Point2D) :
    IntegrableOn (fun s : Point2D ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
      dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
        (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) M_s := by
  have hcont : Continuous (fun s : Point2D ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
      dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
        (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_quadForm_residual c0 (M i) (V_inv i) p_hat))
  let _ : IsFiniteMeasure (volume.restrict M_s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hM_vol⟩
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hsum_nn : 0 ≤ ∑ i : Fin n,
      dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
        (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp) :=
    Finset.sum_nonneg fun i _ ↦ by
      simpa using (hV i).dotProduct_mulVec_nonneg
        (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
  linarith

/-- Factorization of the product of independent Gaussian path likelihoods into the prefactor
product times `localizationScore` (Eqs. (26)–(28), `main.tex:752–764`). -/
theorem likelihoodIntegral_eq_prefactor_mul_score (M_s : Set Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (prefactor : Fin n → ℝ) (p_hat : Point2D) :
    (∫ s in M_s, ∏ i : Fin n, prefactor i * Real.exp (-(1 / 2 : ℝ) *
      dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
        (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) =
      (∏ i : Fin n, prefactor i) * localizationScore M_s c0 M V_inv p_hat := by
  have h_pt : ∀ s : Point2D,
      (∏ i : Fin n, prefactor i * Real.exp (-(1 / 2 : ℝ) *
        dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
          (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) =
        (∏ i : Fin n, prefactor i) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
            (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp)) := fun s ↦ by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  simp_rw [h_pt]; rw [integral_const_mul, localizationScore_def]

/-- Exact 2D Gaussian likelihood factorization with the normalized 2D prefactors
$\det(\mathbf{V}_i)^{-1/2} / (2\pi)$ (repaired Eqs. (26)–(28), `main.tex:752–764`). -/
theorem likelihoodIntegral2D_eq_prefactor_mul_score (M_s : Set Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (p_hat : Point2D) :
    (∫ s in M_s, ∏ i : Fin n, ((V i).det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) *
      Real.exp (-(1 / 2 : ℝ) *
        dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
          ((V i)⁻¹ *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) =
      (∏ i : Fin n, (V i).det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) *
        localizationScore M_s c0 M (fun i ↦ (V i)⁻¹) p_hat :=
  likelihoodIntegral_eq_prefactor_mul_score M_s c0 M (fun i ↦ (V i)⁻¹)
    (fun i ↦ (V i).det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) p_hat

/-- Full chain connecting Eqs. (21)–(28) (`main.tex:721–764`): under uniform prior
$f_P(\hat{\mathbf{p}}_u) = \mathrm{prior} > 0$, fixed marginal $f_{\bar{M}}(\mathcal{M}_e) =
\mathrm{marginal} > 0$, uniform reflector density $f_S(\mathbf{s}) = c_{\mathrm{fs}} > 0$,
and strictly positive determinants $\det(\mathbf{V}_i) > 0$, comparing the Bayesian MAP
posterior densities at $\hat{\mathbf{p}}_{u,1}$ and $\hat{\mathbf{p}}_{u,2}$ is equivalent to
comparing `localizationScore` $Q(\hat{\mathbf{p}}_{u,1}) \le Q(\hat{\mathbf{p}}_{u,2})$. -/
theorem bayesPosteriorDensity_likelihoodIntegral2D_le_iff
    (M_s : Set Point2D) (c0 : ℝ) {n : ℕ} (M : Fin n → PathMeasurement)
    (V : Fin n → Matrix (Fin 2) (Fin 2) ℝ) {prior marginal c_fs : ℝ}
    (hprior : 0 < prior) (hmarg : 0 < marginal) (hcfs : 0 < c_fs)
    (hdet : ∀ i : Fin n, 0 < (V i).det) (p_hat₁ p_hat₂ : Point2D) :
    bayesPosteriorDensity
        (c_fs * ∫ s in M_s, ∏ i : Fin n, ((V i).det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) *
          Real.exp (-(1 / 2 : ℝ) *
            dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat₁ s).ofLp
              ((V i)⁻¹ *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat₁ s).ofLp)))
        prior marginal ≤
      bayesPosteriorDensity
        (c_fs * ∫ s in M_s, ∏ i : Fin n, ((V i).det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)) *
          Real.exp (-(1 / 2 : ℝ) *
            dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat₂ s).ofLp
              ((V i)⁻¹ *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat₂ s).ofLp)))
        prior marginal ↔
      localizationScore M_s c0 M (fun i ↦ (V i)⁻¹) p_hat₁ ≤
        localizationScore M_s c0 M (fun i ↦ (V i)⁻¹) p_hat₂ := by
  rw [bayesPosteriorDensity_le_iff hprior hmarg,
    likelihoodIntegral2D_eq_prefactor_mul_score M_s c0 M V p_hat₁,
    likelihoodIntegral2D_eq_prefactor_mul_score M_s c0 M V p_hat₂,
    ← mul_assoc, ← mul_assoc]
  have hpref_pos :
      0 < c_fs * ∏ i : Fin n, (V i).det ^ (-(1 / 2 : ℝ)) / (2 * Real.pi) :=
    mul_pos hcfs (Finset.prod_pos fun i _ ↦
      div_pos (Real.rpow_pos_of_pos (hdet i) _) (by positivity))
  exact mul_le_mul_iff_right₀ hpref_pos

/-! ### Section V.C: AoA sector pre-processing and pre-localization region -/

/-- Sector angular half-width $\delta_i = k \sqrt{\mathrm{var}(\theta_i)}$ with $k > 1$
(Section V.C.1, `main.tex:769`). -/
noncomputable def sectorHalfWidth (k var_θ : ℝ) : ℝ := k * Real.sqrt var_θ

theorem sectorHalfWidth_def (k var_θ : ℝ) :
    sectorHalfWidth k var_θ = k * Real.sqrt var_θ := by unfold sectorHalfWidth; rfl

theorem sectorHalfWidth_gt_sqrt {k var_θ : ℝ} (hk : 1 < k) (hvar : 0 < var_θ) :
    Real.sqrt var_θ < sectorHalfWidth k var_θ := by
  rw [sectorHalfWidth_def]; exact lt_mul_of_one_lt_left (Real.sqrt_pos.mpr hvar) hk

/-- Sector-selected reflector subset $\mathcal{M}_s(\theta_i)$ consisting of points
$\mathbf{p} \in \mathcal{M}_s \setminus \{\mathbf{p}_b\}$ whose polar angle from
$\mathbf{p}_b$, measured via `Real.arctan2` modulo $2\pi$, lies within $\theta_i \pm \delta_i$
(Section V.C.2, `main.tex:771`). -/
def sectorReflectorSet (M_s : Set Point2D) (p_b : Point2D) (θ_i δ_i : ℝ) : Set Point2D :=
  {p ∈ M_s | p ≠ p_b ∧ ∃ k : ℤ,
    |Real.arctan2 (pointY p - pointY p_b) (pointX p - pointX p_b) -
      (θ_i + 2 * Real.pi * (k : ℝ))| ≤ δ_i}

theorem sectorReflectorSet_def (M_s : Set Point2D) (p_b : Point2D) (θ_i δ_i : ℝ) :
    sectorReflectorSet M_s p_b θ_i δ_i =
      {p ∈ M_s | p ≠ p_b ∧ ∃ k : ℤ,
        |Real.arctan2 (pointY p - pointY p_b) (pointX p - pointX p_b) -
          (θ_i + 2 * Real.pi * (k : ℝ))| ≤ δ_i} := by
  unfold sectorReflectorSet; rfl

@[simp]
theorem mem_sectorReflectorSet_iff (M_s : Set Point2D) (p_b : Point2D) (θ_i δ_i : ℝ)
    (p : Point2D) :
    p ∈ sectorReflectorSet M_s p_b θ_i δ_i ↔
      p ∈ M_s ∧ p ≠ p_b ∧ ∃ k : ℤ,
        |Real.arctan2 (pointY p - pointY p_b) (pointX p - pointX p_b) -
          (θ_i + 2 * Real.pi * (k : ℝ))| ≤ δ_i := by
  unfold sectorReflectorSet; rfl

theorem sectorReflectorSet_subset (M_s : Set Point2D) (p_b : Point2D) (θ_i δ_i : ℝ) :
    sectorReflectorSet M_s p_b θ_i δ_i ⊆ M_s :=
  fun _ hp ↦ hp.1

private theorem exists_int_two_pi_sub_mem_Ioc (x : ℝ) :
    ∃ k : ℤ, x - 2 * Real.pi * (k : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set t : ℝ := (x + Real.pi) / (2 * Real.pi)
  refine ⟨⌈t⌉ - 1, ?_, ?_⟩
  · have hlt : (⌈t⌉ : ℝ) < t + 1 := Int.ceil_lt_add_one t
    have hmul : ((⌈t⌉ : ℝ) - 1) * (2 * Real.pi) < x + Real.pi :=
      (lt_div_iff₀ hpi).mp (by linarith)
    push_cast; linarith
  · have hmul : x + Real.pi ≤ (⌈t⌉ : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ hpi).mp (Int.le_ceil t)
    push_cast; linarith

/-- Equivalence between `Real.arctan2` angular sector membership (`sectorReflectorSet`) and the
inner-product cone condition $\lVert \mathbf{p} - \mathbf{p}_b \rVert \cos \delta_i \le
\langle \mathrm{unitDir}(\theta_i), \mathbf{p} - \mathbf{p}_b \rangle$ for
$0 \le \delta_i \le \pi$. -/
theorem mem_sectorReflectorSet_iff_inner_unitDir {M_s : Set Point2D} {p_b p : Point2D}
    {θ_i δ_i : ℝ} (hδ0 : 0 ≤ δ_i) (hδπ : δ_i ≤ Real.pi) :
    p ∈ sectorReflectorSet M_s p_b θ_i δ_i ↔
      p ∈ M_s ∧ p ≠ p_b ∧
        ‖p - p_b‖ * Real.cos δ_i ≤ ⟪EuclideanGeometry.unitDir θ_i, p - p_b⟫_ℝ := by
  rw [mem_sectorReflectorSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hne ↦ ?_
  set φ : ℝ := Real.arctan2 (pointY p - pointY p_b) (pointX p - pointX p_b)
  have hnorm : ‖p - p_b‖ =
      Real.sqrt ((pointX p - pointX p_b) ^ 2 + (pointY p - pointY p_b) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (p - p_b)), norm_sq_eq_pointX_sq_add_pointY_sq,
      pointX_sub, pointY_sub]
  have hp_eq : p - p_b = ‖p - p_b‖ • EuclideanGeometry.unitDir φ := by
    apply point2D_ext
    · rw [pointX_sub, pointX_smul, pointX_def (EuclideanGeometry.unitDir φ),
        EuclideanGeometry.unitDir_apply_zero, hnorm, Real.norm_mul_cos_arctan2]
    · rw [pointY_sub, pointY_smul, pointY_def (EuclideanGeometry.unitDir φ),
        EuclideanGeometry.unitDir_apply_one, hnorm, Real.norm_mul_sin_arctan2]
  have hnorm_pos : 0 < ‖p - p_b‖ := norm_sub_pos_iff.mpr hne
  have hinner :
      ⟪EuclideanGeometry.unitDir θ_i, p - p_b⟫_ℝ = ‖p - p_b‖ * Real.cos (θ_i - φ) := by
    conv_lhs => rw [hp_eq]
    rw [inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir]
  have hδ_mem : δ_i ∈ Set.Icc 0 Real.pi := ⟨hδ0, hδπ⟩
  constructor
  · rintro ⟨k, hk⟩
    have habs : |θ_i + 2 * Real.pi * (k : ℝ) - φ| ≤ δ_i := by
      simpa only [abs_sub_comm] using hk
    have hcos_le : Real.cos δ_i ≤ Real.cos (θ_i - φ) := by
      have hper : Real.cos (θ_i - φ) = Real.cos (θ_i + 2 * Real.pi * (k : ℝ) - φ) := by
        rw [show θ_i + 2 * Real.pi * (k : ℝ) - φ = (θ_i - φ) + (k : ℤ) • (2 * Real.pi) by
          rw [zsmul_eq_mul]; ring, Real.cos_periodic.zsmul k (θ_i - φ)]
      rw [hper, ← Real.cos_abs (θ_i + 2 * Real.pi * (k : ℝ) - φ)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hδπ⟩ hδ_mem habs
    rw [hinner]; exact mul_le_mul_of_nonneg_left hcos_le hnorm_pos.le
  · intro hle
    rw [hinner, mul_le_mul_iff_right₀ hnorm_pos] at hle
    obtain ⟨m, hm_ioc⟩ := exists_int_two_pi_sub_mem_Ioc (φ - θ_i)
    have hcos_eq : Real.cos (θ_i - φ) = Real.cos (φ - θ_i - 2 * Real.pi * (m : ℝ)) := by
      rw [← Real.cos_neg (θ_i - φ), neg_sub,
        show φ - θ_i - 2 * Real.pi * (m : ℝ) = (φ - θ_i) + (-m : ℤ) • (2 * Real.pi) by
          rw [zsmul_eq_mul]; push_cast; ring, Real.cos_periodic.zsmul (-m) (φ - θ_i)]
    have habs_le : |φ - θ_i - 2 * Real.pi * (m : ℝ)| ≤ δ_i := by
      rw [hcos_eq, ← Real.cos_abs (φ - θ_i - 2 * Real.pi * (m : ℝ))] at hle
      exact (Real.strictAntiOn_cos.le_iff_ge hδ_mem
        ⟨abs_nonneg _, abs_le.mpr ⟨hm_ioc.1.le, hm_ioc.2⟩⟩).mp hle
    refine ⟨m, ?_⟩
    simpa only [show φ - (θ_i + 2 * Real.pi * (m : ℝ)) =
      φ - θ_i - 2 * Real.pi * (m : ℝ) by ring] using habs_le

/-- Measurability of `sectorReflectorSet M_s p_b θ_i δ_i` when `M_s` is measurable and
$0 \le \delta_i \le \pi$, proved via the continuous inner-product cone equivalence
`mem_sectorReflectorSet_iff_inner_unitDir`. -/
theorem measurableSet_sectorReflectorSet {M_s : Set Point2D} (hM : MeasurableSet M_s)
    (p_b : Point2D) (θ_i : ℝ) {δ_i : ℝ} (hδ0 : 0 ≤ δ_i) (hδπ : δ_i ≤ Real.pi) :
    MeasurableSet (sectorReflectorSet M_s p_b θ_i δ_i) := by
  have h_eq : sectorReflectorSet M_s p_b θ_i δ_i =
      (M_s ∩ {p_b}ᶜ) ∩
        {p : Point2D | ‖p - p_b‖ * Real.cos δ_i ≤ ⟪EuclideanGeometry.unitDir θ_i, p - p_b⟫_ℝ} := by
    ext p
    rw [mem_sectorReflectorSet_iff_inner_unitDir hδ0 hδπ]
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    tauto
  rw [h_eq]
  have h_diff_cont : Continuous fun p : Point2D ↦ p - p_b := continuous_id.sub continuous_const
  have h_lhs : Continuous fun p : Point2D ↦ ‖p - p_b‖ * Real.cos δ_i :=
    h_diff_cont.norm.mul continuous_const
  have h_rhs : Continuous fun p : Point2D ↦ ⟪EuclideanGeometry.unitDir θ_i, p - p_b⟫_ℝ :=
    continuous_const.inner h_diff_cont
  exact (hM.inter (measurableSet_singleton p_b).compl).inter
    (measurableSet_le h_lhs.measurable h_rhs.measurable)

/-- Any reflector $\mathbf{p} \in \mathcal{M}_s$ lying on the directional AoA ray
`aoaRayLocus p_b θ` with $|\theta - \theta_i| \le \delta_i$ belongs to
`sectorReflectorSet M_s p_b θ_i δ_i`. -/
theorem mem_sectorReflectorSet_of_mem_aoaRayLocus {M_s : Set Point2D} {p_b p : Point2D}
    {θ θ_i δ_i : ℝ} (hp : p ∈ M_s) (hray : p ∈ aoaRayLocus p_b θ) (hδ : |θ - θ_i| ≤ δ_i) :
    p ∈ sectorReflectorSet M_s p_b θ_i δ_i := by
  rw [mem_aoaRayLocus_iff] at hray
  obtain ⟨r, hr, rfl⟩ := hray
  have hδ0 : 0 ≤ δ_i := (abs_nonneg _).trans hδ
  have hne : p_b + point2D (r * Real.cos θ) (r * Real.sin θ) ≠ p_b := by
    intro h
    have hn : ‖point2D (r * Real.cos θ) (r * Real.sin θ)‖ = 0 := by
      rw [show point2D (r * Real.cos θ) (r * Real.sin θ) = 0 from by
        simpa using sub_eq_zero.mpr h, norm_zero]
    rw [norm_point2D_mul_cos_sin hr.le θ] at hn; linarith
  by_cases hδπ : δ_i ≤ Real.pi
  · rw [mem_sectorReflectorSet_iff_inner_unitDir hδ0 hδπ]
    refine ⟨hp, hne, ?_⟩
    have hdiff : p_b + point2D (r * Real.cos θ) (r * Real.sin θ) - p_b =
        r • EuclideanGeometry.unitDir θ := by
      apply point2D_ext
      · simp [pointX_def, EuclideanGeometry.unitDir_apply_zero]
      · simp [pointY_def, EuclideanGeometry.unitDir_apply_one]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le, EuclideanGeometry.norm_unitDir, mul_one,
      inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir,
      ← Real.cos_abs (θ_i - θ), ← Real.cos_abs δ_i]
    have habs_le : |θ_i - θ| ≤ |δ_i| := by rw [abs_sub_comm, abs_of_nonneg hδ0]; exact hδ
    have hcos_le : Real.cos |δ_i| ≤ Real.cos |θ_i - θ| :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs_le.trans ((abs_of_nonneg hδ0).symm ▸ hδπ)⟩
        ⟨abs_nonneg _, (abs_of_nonneg hδ0).symm ▸ hδπ⟩ habs_le
    exact mul_le_mul_of_nonneg_left hcos_le hr.le
  · push Not at hδπ
    rw [mem_sectorReflectorSet_iff]
    refine ⟨hp, hne, ?_⟩
    set φ : ℝ := Real.arctan2
      (pointY (p_b + point2D (r * Real.cos θ) (r * Real.sin θ)) - pointY p_b)
      (pointX (p_b + point2D (r * Real.cos θ) (r * Real.sin θ)) - pointX p_b)
    obtain ⟨m, hm_ioc⟩ := exists_int_two_pi_sub_mem_Ioc (φ - θ_i)
    have habs_pi : |φ - (θ_i + 2 * Real.pi * (m : ℝ))| ≤ Real.pi := by
      rw [show φ - (θ_i + 2 * Real.pi * (m : ℝ)) = φ - θ_i - 2 * Real.pi * (m : ℝ) by ring]
      exact abs_le.mpr ⟨hm_ioc.1.le, hm_ioc.2⟩
    exact ⟨m, habs_pi.trans hδπ.le⟩

/-- Local sector region $\mathcal{K}(\theta_i) = \{\mathbf{s} \mid c_0 \tau_0(\theta_i) <
\lVert \mathbf{s} - \mathbf{p}_{\theta_i} \rVert + \lVert \mathbf{p}_b - \mathbf{p}_{\theta_i}
\rVert < c_0 \tau_1(\theta_i)\}$ associated with a representative reflector
$\mathbf{p}_{\theta_i}$ (Section V.C.3, Eq. (29), `main.tex:776`). -/
def localSectorRegion (c0 τ₀ τ₁ : ℝ) (p_b p_θ : Point2D) : Set Point2D :=
  {s : Point2D | c0 * τ₀ < ‖s - p_θ‖ + ‖p_b - p_θ‖ ∧ ‖s - p_θ‖ + ‖p_b - p_θ‖ < c0 * τ₁}

theorem localSectorRegion_def (c0 τ₀ τ₁ : ℝ) (p_b p_θ : Point2D) :
    localSectorRegion c0 τ₀ τ₁ p_b p_θ =
      {s : Point2D | c0 * τ₀ < ‖s - p_θ‖ + ‖p_b - p_θ‖ ∧ ‖s - p_θ‖ + ‖p_b - p_θ‖ < c0 * τ₁} := by
  unfold localSectorRegion; rfl

@[simp]
theorem mem_localSectorRegion_iff (c0 τ₀ τ₁ : ℝ) (p_b p_θ s : Point2D) :
    s ∈ localSectorRegion c0 τ₀ τ₁ p_b p_θ ↔
      c0 * τ₀ < ‖s - p_θ‖ + ‖p_b - p_θ‖ ∧ ‖s - p_θ‖ + ‖p_b - p_θ‖ < c0 * τ₁ := by
  unfold localSectorRegion; rfl

/-- Pre-localization region $\mathcal{K}(\mathcal{M}_e) = \bigcap_{i=1}^n \mathcal{K}(\theta_i)$
(Section V.C.4, Eq. (30), `main.tex:781`). -/
def preLocalizationRegion (c0 : ℝ) {n : ℕ} (τ₀ τ₁ : Fin n → ℝ) (p_b : Point2D)
    (p_θ : Fin n → Point2D) : Set Point2D :=
  ⋂ i : Fin n, localSectorRegion c0 (τ₀ i) (τ₁ i) p_b (p_θ i)

theorem preLocalizationRegion_def (c0 : ℝ) {n : ℕ} (τ₀ τ₁ : Fin n → ℝ) (p_b : Point2D)
    (p_θ : Fin n → Point2D) :
    preLocalizationRegion c0 τ₀ τ₁ p_b p_θ =
      ⋂ i : Fin n, localSectorRegion c0 (τ₀ i) (τ₁ i) p_b (p_θ i) := by
  unfold preLocalizationRegion; rfl

@[simp]
theorem mem_preLocalizationRegion_iff (c0 : ℝ) {n : ℕ} (τ₀ τ₁ : Fin n → ℝ) (p_b : Point2D)
    (p_θ : Fin n → Point2D) (s : Point2D) :
    s ∈ preLocalizationRegion c0 τ₀ τ₁ p_b p_θ ↔
      ∀ i : Fin n, s ∈ localSectorRegion c0 (τ₀ i) (τ₁ i) p_b (p_θ i) := by
  rw [preLocalizationRegion_def, Set.mem_iInter]

/-- Pre-localization containment theorem (Section V.C): if each sector representative
$\mathbf{p}_{\theta_i} \in \mathcal{M}_s(\theta_i)$ lies on a first-order reflection path from
$\mathbf{p}_u$ to $\mathbf{p}_b$ whose propagation path length lies strictly between
$c_0 \tau_0(\theta_i)$ and $c_0 \tau_1(\theta_i)$, then
$\mathbf{p}_u \in \mathcal{K}(\mathcal{M}_e)$. -/
theorem mem_preLocalizationRegion_of_active_reflectors {M_s O : Set Point2D} {c0 : ℝ}
    (hc0 : 0 < c0) {n : ℕ} {M : Fin n → PathMeasurement} {δ τ₀ τ₁ : Fin n → ℝ}
    {p_b p_u : Point2D} {p_θ : Fin n → Point2D}
    (h_sec : ∀ i : Fin n, p_θ i ∈ sectorReflectorSet M_s p_b (M i).aoa (δ i))
    (h_link : ∀ i : Fin n, IsFirstOrderReflectionLink O p_b p_u (p_θ i))
    (h_toa : ∀ i : Fin n,
      let τ_i := (‖p_u - p_θ i‖ + ‖p_b - p_θ i‖) / c0
      τ₀ i < τ_i ∧ τ_i < τ₁ i) :
    (∀ i : Fin n, p_θ i ∈ M_s ∧ IsFirstOrderReflectionLink O p_b p_u (p_θ i)) ∧
      p_u ∈ preLocalizationRegion c0 τ₀ τ₁ p_b p_θ := by
  refine ⟨fun i ↦ ⟨(h_sec i).1, h_link i⟩,
    (mem_preLocalizationRegion_iff _ _ _ _ _ _).mpr fun i ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h_toa i
  rw [mem_localSectorRegion_iff]
  exact ⟨(mul_lt_mul_of_pos_left hlo hc0).trans_eq (mul_div_cancel₀ _ hc0.ne'),
    (mul_div_cancel₀ _ hc0.ne').symm.trans_lt (mul_lt_mul_of_pos_left hhi hc0)⟩

/-- AoA-ray specialization of pre-localization containment: if each representative
$\mathbf{p}_{\theta_i} \in \mathcal{M}_s$ lies on the AoA ray `aoaRayLocus p_b (θ i)` within
sector tolerance $|\theta_i - (M_i).\mathrm{aoa}| \le \delta_i$ and satisfies the ToA window
$(\tau_0(\theta_i), \tau_1(\theta_i))$, then $\mathbf{p}_{\theta_i} \in \mathcal{M}_s(\theta_i)$
and $\mathbf{p}_u \in \mathcal{K}(\mathcal{M}_e)$. -/
theorem mem_preLocalizationRegion_of_aoaRay_toaWindow {M_s : Set Point2D} {c0 : ℝ}
    (hc0 : 0 < c0) {n : ℕ} {M : Fin n → PathMeasurement} {θ δ τ₀ τ₁ : Fin n → ℝ}
    {p_b p_u : Point2D} {p_θ : Fin n → Point2D}
    (hMs : ∀ i : Fin n, p_θ i ∈ M_s)
    (hray : ∀ i : Fin n, p_θ i ∈ aoaRayLocus p_b (θ i))
    (hδ : ∀ i : Fin n, |θ i - (M i).aoa| ≤ δ i)
    (h_toa : ∀ i : Fin n,
      let τ_i := (‖p_u - p_θ i‖ + ‖p_b - p_θ i‖) / c0
      τ₀ i < τ_i ∧ τ_i < τ₁ i) :
    (∀ i : Fin n, p_θ i ∈ sectorReflectorSet M_s p_b (M i).aoa (δ i)) ∧
      p_u ∈ preLocalizationRegion c0 τ₀ τ₁ p_b p_θ := by
  have hsec : ∀ i : Fin n, p_θ i ∈ sectorReflectorSet M_s p_b (M i).aoa (δ i) :=
    fun i ↦ mem_sectorReflectorSet_of_mem_aoaRayLocus (hMs i) (hray i) (hδ i)
  refine ⟨hsec, (mem_preLocalizationRegion_iff _ _ _ _ _ _).mpr fun i ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h_toa i
  rw [mem_localSectorRegion_iff]
  exact ⟨(mul_lt_mul_of_pos_left hlo hc0).trans_eq (mul_div_cancel₀ _ hc0.ne'),
    (mul_div_cancel₀ _ hc0.ne').symm.trans_lt (mul_lt_mul_of_pos_left hhi hc0)⟩

/-! ### Section V.D: Sector-restricted score, differentiability, and gradient ascent -/

/-- Sector-restricted localization score function
$$Q_{\mathrm{sec}}(\hat{\mathbf{p}}_u) =
\int_{\mathbf{s} \in \bigcup_{j=1}^n \mathcal{M}_s(\theta_j)}
\exp\left(-\frac{1}{2}\sum_{i=1}^n \mathbf{u}_i \mathbf{V}_i^{-1} \mathbf{u}_i^T\right)
d\mathbf{s}$$
(Section V.D, Eq. (31), `main.tex:788-790`). -/
noncomputable def sectorLocalizationScore (M_s : Set Point2D) (p_b : Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (δ : Fin n → ℝ) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (p_hat : Point2D) : ℝ :=
  localizationScore (⋃ j : Fin n, sectorReflectorSet M_s p_b (M j).aoa (δ j)) c0 M V_inv p_hat

theorem sectorLocalizationScore_def (M_s : Set Point2D) (p_b : Point2D) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (δ : Fin n → ℝ) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (p_hat : Point2D) :
    sectorLocalizationScore M_s p_b c0 M δ V_inv p_hat =
      localizationScore (⋃ j : Fin n, sectorReflectorSet M_s p_b (M j).aoa (δ j))
        c0 M V_inv p_hat := by
  unfold sectorLocalizationScore; rfl

/-- Domain monotonicity of the sector-restricted score function (`main.tex:785-790`): for any
bounded measurable reflector set `M_s` and positive semidefinite inverse covariance matrices
`V_inv i`, $Q_{\mathrm{sec}}(\hat{\mathbf{p}}_u) \le Q(\hat{\mathbf{p}}_u)$. -/
theorem sectorLocalizationScore_le_localizationScore {M_s : Set Point2D}
    (hM_bdd : Bornology.IsBounded M_s) (hM_meas : MeasurableSet M_s) (p_b : Point2D) (c0 : ℝ)
    {n : ℕ} (M : Fin n → PathMeasurement) (δ : Fin n → ℝ)
    (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (hV : ∀ i : Fin n, (V_inv i).PosSemidef)
    (p_hat : Point2D) :
    sectorLocalizationScore M_s p_b c0 M δ V_inv p_hat ≤
      localizationScore M_s c0 M V_inv p_hat := by
  rw [sectorLocalizationScore_def, localizationScore_def, localizationScore_def]
  have hsub : (⋃ j : Fin n, sectorReflectorSet M_s p_b (M j).aoa (δ j)) ⊆ M_s :=
    Set.iUnion_subset fun j ↦ sectorReflectorSet_subset M_s p_b (M j).aoa (δ j)
  have hint := integrableOn_localizationScore_integrand hM_meas hM_bdd.measure_lt_top
    c0 M V_inv hV p_hat
  exact setIntegral_mono_set hint (.of_forall fun s ↦ (Real.exp_pos _).le) hsub.eventuallySubset

private noncomputable def quadFormLinear (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Point2D) :
    Point2D →L[ℝ] ℝ :=
  (A 0 0 * u.ofLp 0 + A 1 0 * u.ofLp 1) • (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ) +
    (A 0 1 * u.ofLp 0 + A 1 1 * u.ofLp 1) •
      (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ)

@[simp]
private theorem quadFormLinear_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Point2D) :
    quadFormLinear A u v = dotProduct u.ofLp (A *ᵥ v.ofLp) := by
  simp only [quadFormLinear, add_apply, smul_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private theorem norm_quadFormLinear_le (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Point2D) :
    ‖quadFormLinear A u‖ ≤
      (|A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|) * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [quadFormLinear_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Real.norm_eq_abs]
  have hu0 : |u.ofLp 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
  have hu1 : |u.ofLp 1| ≤ ‖u‖ := PiLp.norm_apply_le u 1
  have hv0 : |v.ofLp 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v.ofLp 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  calc
    |u.ofLp 0 * (A 0 0 * v.ofLp 0 + A 0 1 * v.ofLp 1) +
        u.ofLp 1 * (A 1 0 * v.ofLp 0 + A 1 1 * v.ofLp 1)| ≤
        |u.ofLp 0| * (|A 0 0| * |v.ofLp 0| + |A 0 1| * |v.ofLp 1|) +
          |u.ofLp 1| * (|A 1 0| * |v.ofLp 0| + |A 1 1| * |v.ofLp 1|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (abs_mul _ _).le))
          (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (abs_mul _ _).le))
          (abs_nonneg _)
    _ ≤ ‖u‖ * (|A 0 0| * ‖v‖ + |A 0 1| * ‖v‖) +
          ‖u‖ * (|A 1 0| * ‖v‖ + |A 1 1| * ‖v‖) := by gcongr
    _ = (|A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|) * ‖u‖ * ‖v‖ := by ring

private theorem hasFDerivAt_quadForm_point2D {A : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : A.IsSymm)
    (u₀ : Point2D) :
    HasFDerivAt (fun u : Point2D ↦ dotProduct u.ofLp (A *ᵥ u.ofLp))
      ((2 : ℝ) • quadFormLinear A u₀) u₀ := by
  have h10 : A 1 0 = A 0 1 := by simpa using congr_fun (congr_fun hSymm 0) 1
  let p0 : Point2D →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Point2D →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hd0 : HasFDerivAt p0 p0 u₀ := p0.hasFDerivAt
  have hd1 : HasFDerivAt p1 p1 u₀ := p1.hasFDerivAt
  have hd_raw := (((hd0.mul hd0).const_mul (A 0 0)).add
    ((hd0.mul hd1).const_mul (2 * A 0 1))).add ((hd1.mul hd1).const_mul (A 1 1))
  have h_eq : (fun u : Point2D ↦ dotProduct u.ofLp (A *ᵥ u.ofLp)) =
      (fun u : Point2D ↦ A 0 0 * (p0 u * p0 u)) +
        (fun u : Point2D ↦ 2 * A 0 1 * (p0 u * p1 u)) +
        (fun u : Point2D ↦ A 1 1 * (p1 u * p1 u)) := by
    ext u; simp [p0, p1, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]; ring
  have h_deriv :
      A 0 0 • (p0 u₀ • p0 + p0 u₀ • p0) +
        (2 * A 0 1) • (p0 u₀ • p1 + p1 u₀ • p0) +
        A 1 1 • (p1 u₀ • p1 + p1 u₀ • p1) =
        (2 : ℝ) • quadFormLinear A u₀ := by
    ext v
    change A 0 0 * (u₀.ofLp 0 * v.ofLp 0 + u₀.ofLp 0 * v.ofLp 0) +
        2 * A 0 1 * (u₀.ofLp 0 * v.ofLp 1 + u₀.ofLp 1 * v.ofLp 0) +
        A 1 1 * (u₀.ofLp 1 * v.ofLp 1 + u₀.ofLp 1 * v.ofLp 1) =
      2 * ((A 0 0 * u₀.ofLp 0 + A 1 0 * u₀.ofLp 1) * v.ofLp 0 +
        (A 0 1 * u₀.ofLp 0 + A 1 1 * u₀.ofLp 1) * v.ofLp 1)
    rw [h10]; ring
  rw [h_eq, ← h_deriv]
  exact hd_raw

private theorem continuousOn_fderiv_reflectorMap {c0 τ : ℝ} (θ : ℝ) :
    ContinuousOn (fun p : Point2D ↦ fderiv ℝ (reflectorMap c0 τ θ) p)
      {p : Point2D | ‖p‖ < c0 * τ} := by
  let u : Point2D := point2D (Real.cos θ) (Real.sin θ)
  let p0 : Point2D →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Point2D →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let n_fn : Point2D → ℝ := fun p ↦ c0 ^ 2 * τ ^ 2 - ‖p‖ ^ 2
  let d_fn : Point2D → ℝ := fun p ↦
    2 * (c0 * τ - (pointX p * Real.cos θ + pointY p * Real.sin θ))
  let n' : Point2D → Point2D →L[ℝ] ℝ := fun p ↦ -(2 * p 0) • p0 - (2 * p 1) • p1
  let d' : Point2D → Point2D →L[ℝ] ℝ := fun _ ↦
    (-2 * Real.cos θ) • p0 + (-2 * Real.sin θ) • p1
  let r' : Point2D → Point2D →L[ℝ] ℝ := fun p ↦
    (d_fn p)⁻¹ • (n' p - (n_fn p / d_fn p) • d' p)
  have hn_cont : Continuous n_fn :=
    (show n_fn = fun p : Point2D ↦ c0 ^ 2 * τ ^ 2 - (p 0 ^ 2 + p 1 ^ 2) from funext fun p ↦ by
      simp [n_fn, norm_sq_eq_pointX_sq_add_pointY_sq, pointX_def, pointY_def]) ▸ by fun_prop
  have hd_cont : Continuous d_fn :=
    (show d_fn = fun p : Point2D ↦ 2 * (c0 * τ - (p 0 * Real.cos θ + p 1 * Real.sin θ)) from
      rfl) ▸ by fun_prop
  have hn'_cont : Continuous n' := by fun_prop
  have hd'_cont : Continuous d' := by fun_prop
  have hr'_cont : ContinuousOn r' {p : Point2D | ‖p‖ < c0 * τ} := fun p hp ↦ by
    have hd_ne : d_fn p ≠ 0 := (reflectorMapRadius_denom_pos θ hp).ne'
    exact ((hd_cont.continuousAt.inv₀ hd_ne).smul (hn'_cont.continuousAt.sub
      ((hn_cont.continuousAt.div hd_cont.continuousAt hd_ne).smul
        hd'_cont.continuousAt))).continuousWithinAt
  have hsmul_cont : ContinuousOn (fun p : Point2D ↦ (r' p).smulRight u)
      {p : Point2D | ‖p‖ < c0 * τ} :=
    ContinuousLinearMap.smulRightL ℝ Point2D Point2D |>.continuous₂.comp_continuousOn
      (hr'_cont.prodMk continuousOn_const)
  refine hsmul_cont.congr fun p hp ↦ ?_
  have hd_ne : d_fn p ≠ 0 := (reflectorMapRadius_denom_pos θ hp).ne'
  have hdn : HasFDerivAt n_fn (n' p) p := by
    have h_raw := (hasFDerivAt_const (c0 ^ 2 * τ ^ 2) p).sub
      ((p0.hasFDerivAt.mul p0.hasFDerivAt).add (p1.hasFDerivAt.mul p1.hasFDerivAt))
    have h_eq : n_fn = (fun _ : Point2D ↦ c0 ^ 2 * τ ^ 2) - (⇑p0 * ⇑p0 + ⇑p1 * ⇑p1) := by
      ext q; have hnsq := norm_sq_eq_pointX_sq_add_pointY_sq q
      simp only [n_fn, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, p0, p1,
        EuclideanSpace.proj, PiLp.proj_apply]
      rw [hnsq, pointX_def, pointY_def]; ring
    have h_der : n' p = 0 - (p0 p • p0 + p0 p • p0 + (p1 p • p1 + p1 p • p1)) := by
      ext v; simp only [n', p0, p1, sub_apply, smul_apply, add_apply, zero_apply,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]; ring
    rw [h_eq, h_der]; exact h_raw
  have hdd : HasFDerivAt d_fn (d' p) p := by
    have h_raw := (hasFDerivAt_const (2 * c0 * τ) p).add
      ((p0.hasFDerivAt.const_mul (-2 * Real.cos θ)).add
        (p1.hasFDerivAt.const_mul (-2 * Real.sin θ)))
    have h_eq : d_fn = (fun _ : Point2D ↦ 2 * c0 * τ) +
        ((fun q : Point2D ↦ (-2 * Real.cos θ) * p0 q) +
          (fun q : Point2D ↦ (-2 * Real.sin θ) * p1 q)) := by
      ext q; simp [d_fn, pointX_def, pointY_def, p0, p1]; ring
    have h_der : d' p = 0 + ((-2 * Real.cos θ) • p0 + (-2 * Real.sin θ) • p1) := by
      ext v; simp only [d', p0, p1, add_apply, smul_apply, zero_apply]; ring
    rw [h_eq, h_der]; exact h_raw
  have hdr : HasFDerivAt (reflectorMapRadius c0 τ θ) (r' p) p := by
    have hmul := hdn.fun_mul ((hasDerivAt_inv hd_ne).comp_hasFDerivAt p hdd)
    have h_eq : reflectorMapRadius c0 τ θ = fun q ↦ n_fn q * (d_fn q)⁻¹ := by
      ext q; rw [reflectorMapRadius_def, div_eq_mul_inv]
    have h_der : r' p = n_fn p • ((-(d_fn p ^ 2)⁻¹) • d' p) + (d_fn p)⁻¹ • n' p := by
      ext v; simp only [r', smul_apply, add_apply, sub_apply, smul_eq_mul]
      field_simp [hd_ne]; ring
    rw [h_eq, h_der]; exact hmul
  have hmap : HasFDerivAt (reflectorMap c0 τ θ) ((r' p).smulRight u) p := by
    rw [show reflectorMap c0 τ θ = fun q ↦ reflectorMapRadius c0 τ θ q • u from by
      ext q i; fin_cases i <;> simp [reflectorMap_def, u]]
    exact hdr.smul_const u
  exact hmap.fderiv

private theorem exists_uniform_bound_fin {n : ℕ} {s : Set Point2D} (hs : IsCompact s)
    {β : Type*} [NormedAddCommGroup β] (f : Fin n → Point2D → β)
    (hf : ∀ i : Fin n, ContinuousOn (f i) s) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i : Fin n, ∀ p ∈ s, ‖f i p‖ ≤ R := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
  · let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    choose C hC using fun i ↦ hs.exists_bound_of_continuousOn (hf i)
    exact ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty C), le_max_left _ _, fun i p hp ↦
      (hC i p hp).trans ((Finset.le_sup' C (Finset.mem_univ i)).trans (le_max_right _ _))⟩

private theorem hasFDerivAt_localizationScore {M_s : Set Point2D}
    (hM_bdd : Bornology.IsBounded M_s) (hM_meas : MeasurableSet M_s) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : ∀ i : Fin n, (V_inv i).IsSymm) {p_hat : Point2D}
    (hτ : ∀ i : Fin n, ‖p_hat‖ < c0 * (M i).toa) :
    HasFDerivAt (localizationScore M_s c0 M V_inv)
      (∫ s in M_s,
        (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
            (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) •
          ∑ i : Fin n,
            ((2 : ℝ) • quadFormLinear (V_inv i)
              (reflectorResidual c0 (M i).toa (M i).aoa p_hat s)).comp
              (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p_hat)) p_hat := by
  let U : Set Point2D := ⋂ i : Fin n, {p : Point2D | ‖p‖ < c0 * (M i).toa}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_norm continuous_const
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open p_hat (Set.mem_iInter.mpr hτ)
  let s_ball : Set Point2D := Metric.closedBall p_hat (r / 2)
  have hs_nhds : s_ball ∈ 𝓝 p_hat := Metric.closedBall_mem_nhds p_hat (half_pos hr_pos)
  have hs_sub_U : s_ball ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_ball
  have hs_compact : IsCompact s_ball := isCompact_closedBall p_hat (r / 2)
  have hτ_ball : ∀ p ∈ s_ball, ∀ i : Fin n, ‖p‖ < c0 * (M i).toa :=
    fun p hp i ↦ Set.mem_iInter.mp (hs_sub_U hp) i
  obtain ⟨R_map, hR_map0, hR_map⟩ := exists_uniform_bound_fin hs_compact
    (fun i ↦ reflectorMap c0 (M i).toa (M i).aoa) fun i p hp ↦
      (differentiableAt_reflectorMap (M i).aoa (hτ_ball p hp i)).continuousAt.continuousWithinAt
  obtain ⟨R_der, hR_der0, hR_der⟩ := exists_uniform_bound_fin hs_compact
    (fun i p ↦ fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p) fun i ↦
      (continuousOn_fderiv_reflectorMap (M i).aoa).mono fun p hp ↦ hτ_ball p hp i
  obtain ⟨R_s, hR_s0, hR_s⟩ : ∃ R_s : ℝ, 0 ≤ R_s ∧ ∀ s ∈ M_s, ‖s‖ ≤ R_s := by
    obtain ⟨C, hC⟩ := hM_bdd.subset_closedBall (0 : Point2D)
    have hs_le : ∀ s ∈ M_s, ‖s‖ ≤ C := fun s hs ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC hs
    exact ⟨max 0 C, le_max_left _ _, fun s hs ↦ (hs_le s hs).trans (le_max_right _ _)⟩
  let matNorm : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A ↦
    |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|
  let R_mat : ℝ := ∑ i : Fin n, matNorm (V_inv i)
  let R_neg : ℝ := ∑ i : Fin n, matNorm (V_inv i) * (R_map + R_s) ^ 2
  have hR_neg : 0 ≤ R_neg := Finset.sum_nonneg fun i _ ↦ by positivity
  let bound : Point2D → ℝ := fun _ ↦
    Real.exp ((1 / 2 : ℝ) * R_neg) * ((R_map + R_s) * R_der * R_mat)
  let F : Point2D → Point2D → ℝ := fun p s ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
    dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p s).ofLp
      (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p s).ofLp))
  let F' : Point2D → Point2D → (Point2D →L[ℝ] ℝ) := fun p s ↦
    (-(1 / 2 : ℝ) * F p s) • ∑ i : Fin n,
      ((2 : ℝ) • quadFormLinear (V_inv i) (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp
        (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p)
  have hF_meas_cont : ∀ p ∈ s_ball, Continuous (F p) := fun p _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ
      fun i _ ↦ continuous_quadForm_residual c0 (M i) (V_inv i) p))
  have hF_meas : ∀ᶠ p in 𝓝 p_hat, AEStronglyMeasurable (F p) (volume.restrict M_s) := by
    filter_upwards [hs_nhds] with p hp; exact (hF_meas_cont p hp).aestronglyMeasurable
  let _ : IsFiniteMeasure (volume.restrict M_s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hM_bdd.measure_lt_top⟩
  have hF_le : ∀ p ∈ s_ball, ∀ s ∈ M_s, F p s ≤ Real.exp ((1 / 2 : ℝ) * R_neg) := by
    intro p hp s hs; rw [Real.exp_le_exp]
    have hsum_abs :
        |∑ i : Fin n, dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p s).ofLp
            (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p s).ofLp)| ≤ R_neg := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      set u := reflectorResidual c0 (M i).toa (M i).aoa p s
      have hu_norm : ‖u‖ ≤ R_map + R_s := by
        dsimp only [u]; rw [reflectorResidual_def]
        exact (norm_sub_le _ _).trans (add_le_add (hR_map i p hp) (hR_s s hs))
      rw [← quadFormLinear_apply (V_inv i) u u, ← Real.norm_eq_abs]
      calc ‖quadFormLinear (V_inv i) u u‖ ≤ ‖quadFormLinear (V_inv i) u‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (matNorm (V_inv i) * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (norm_quadFormLinear_le (V_inv i) u) (norm_nonneg u)
        _ = matNorm (V_inv i) * ‖u‖ ^ 2 := by ring
        _ ≤ matNorm (V_inv i) * (R_map + R_s) ^ 2 := by gcongr
    linarith [(abs_le.mp hsum_abs).1]
  have hp0_ball : p_hat ∈ s_ball := Metric.mem_closedBall_self (half_pos hr_pos).le
  have hF_int : Integrable (F p_hat) (volume.restrict M_s) := by
    refine Integrable.of_bound (hF_meas_cont p_hat hp0_ball).aestronglyMeasurable
      (Real.exp ((1 / 2 : ℝ) * R_neg)) ?_
    rw [ae_restrict_iff' hM_meas]
    exact .of_forall fun s hs ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hF_le p_hat hp0_ball s hs
  have hF'_meas : AEStronglyMeasurable (F' p_hat) (volume.restrict M_s) := by
    have h_cont : Continuous (F' p_hat) := by
      have hterm : ∀ i : Fin n, Continuous fun s : Point2D ↦
          ((2 : ℝ) • quadFormLinear (V_inv i)
            (reflectorResidual c0 (M i).toa (M i).aoa p_hat s)).comp
            (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p_hat) := fun i ↦ by
        have hq : Continuous fun s : Point2D ↦
            quadFormLinear (V_inv i) (reflectorResidual c0 (M i).toa (M i).aoa p_hat s) := by
          simp only [quadFormLinear, reflectorResidual_def]
          have hsub : Continuous fun s : Point2D ↦ reflectorMap c0 (M i).toa (M i).aoa p_hat - s :=
            continuous_const.sub continuous_id
          have h0 := (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.comp hsub
          have h1 := (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.comp hsub
          fun_prop
        exact (ContinuousLinearMap.compL ℝ Point2D Point2D ℝ |>.flip
          (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p_hat)).continuous.comp
          ((continuous_const : Continuous fun _ : Point2D ↦ (2 : ℝ)).smul hq)
      exact (continuous_const.mul (hF_meas_cont p_hat hp0_ball)).smul
        (continuous_finsetSum Finset.univ fun i _ ↦ hterm i)
    exact h_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂(volume.restrict M_s), ∀ p ∈ s_ball, ‖F' p s‖ ≤ bound s := by
    rw [ae_restrict_iff' hM_meas]; refine .of_forall fun s hs p hp ↦ ?_; dsimp only [F', bound]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    have hsum_norm :
        ‖∑ i : Fin n,
            ((2 : ℝ) • quadFormLinear (V_inv i)
              (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp
              (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p)‖ ≤
          2 * ((R_map + R_s) * R_der * R_mat) := by
      calc ‖∑ i : Fin n,
              ((2 : ℝ) • quadFormLinear (V_inv i)
                (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp
                (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p)‖ ≤
            ∑ i : Fin n,
              ‖((2 : ℝ) • quadFormLinear (V_inv i)
                (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp
                (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, (2 * (matNorm (V_inv i) * (R_map + R_s))) * R_der := by
          refine Finset.sum_le_sum fun i _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          have hu_norm : ‖reflectorResidual c0 (M i).toa (M i).aoa p s‖ ≤ R_map + R_s := by
            rw [reflectorResidual_def]
            exact (norm_sub_le _ _).trans (add_le_add (hR_map i p hp) (hR_s s hs))
          have hq_norm :
              ‖quadFormLinear (V_inv i) (reflectorResidual c0 (M i).toa (M i).aoa p s)‖ ≤
                matNorm (V_inv i) * (R_map + R_s) :=
            (norm_quadFormLinear_le _ _).trans (mul_le_mul_of_nonneg_left hu_norm (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hq_norm (by norm_num))
            (hR_der i p hp) (norm_nonneg _) (by positivity)
        _ = 2 * ((R_map + R_s) * R_der * R_mat) := by
          have h_eq : ∀ i : Fin n,
              2 * (matNorm (V_inv i) * (R_map + R_s)) * R_der =
                2 * (R_map + R_s) * R_der * matNorm (V_inv i) := fun i ↦ by ring
          simp_rw [h_eq, ← Finset.mul_sum]; dsimp only [R_mat]; ring
    calc 1 / 2 * F p s *
          ‖∑ i : Fin n,
            ((2 : ℝ) • quadFormLinear (V_inv i)
              (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp
              (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p)‖ ≤
          1 / 2 * Real.exp ((1 / 2 : ℝ) * R_neg) * (2 * ((R_map + R_s) * R_der * R_mat)) := by
            gcongr; exact hF_le p hp s hs
      _ = Real.exp ((1 / 2 : ℝ) * R_neg) * ((R_map + R_s) * R_der * R_mat) := by ring
  have h_diff : ∀ᵐ s ∂(volume.restrict M_s), ∀ p ∈ s_ball,
      HasFDerivAt (fun q ↦ F q s) (F' p s) p := by
    refine .of_forall fun s p hp ↦ ?_
    have hres_eq : ∀ i : Fin n,
        (fun q : Point2D ↦ reflectorResidual c0 (M i).toa (M i).aoa q s) =
          fun q : Point2D ↦ reflectorMap c0 (M i).toa (M i).aoa q - s := fun i ↦
      funext fun q ↦ reflectorResidual_def c0 (M i).toa (M i).aoa q s
    have hterm : ∀ i : Fin n,
        HasFDerivAt
          (fun q : Point2D ↦
            dotProduct (reflectorResidual c0 (M i).toa (M i).aoa q s).ofLp
              (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa q s).ofLp))
          (((2 : ℝ) • quadFormLinear (V_inv i)
            (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp
            (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p)) p := fun i ↦ by
      have hsub : HasFDerivAt (fun q : Point2D ↦ reflectorResidual c0 (M i).toa (M i).aoa q s)
          (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p) p := by
        rw [hres_eq i]
        exact (differentiableAt_reflectorMap (M i).aoa (hτ_ball p hp i)).hasFDerivAt.sub_const s
      exact (hasFDerivAt_quadForm_point2D (hSymm i)
        (reflectorResidual c0 (M i).toa (M i).aoa p s)).comp p hsub
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    dsimp only [F, F']
    convert (hsum.const_mul (-(1 / 2 : ℝ))).exp using 1
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hF_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound (integrable_const _) h_diff
  rw [show localizationScore M_s c0 M V_inv = fun p ↦ ∫ s in M_s, F p s from
    funext (localizationScore_def M_s c0 M V_inv)]
  exact hF_deriv

/-- Fréchet differentiability of the localization score function $Q(\hat{\mathbf{p}}_u)$
(Eq. (28), `main.tex:763`) on the open domain $\{\hat{\mathbf{p}}_u \mid \forall i,\,
\lVert \hat{\mathbf{p}}_u \rVert < c_0 \tau_i\}$ when $\mathcal{M}_s$ is bounded and measurable
and every inverse covariance matrix $\mathbf{V}_i^{-1}$ is symmetric. -/
theorem differentiableAt_localizationScore {M_s : Set Point2D}
    (hM_bdd : Bornology.IsBounded M_s) (hM_meas : MeasurableSet M_s) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : ∀ i : Fin n, (V_inv i).IsSymm) {p_hat : Point2D}
    (hτ : ∀ i : Fin n, ‖p_hat‖ < c0 * (M i).toa) :
    DifferentiableAt ℝ (localizationScore M_s c0 M V_inv) p_hat :=
  (hasFDerivAt_localizationScore hM_bdd hM_meas c0 M V_inv hSymm hτ).differentiableAt

/-- Fréchet differentiability of the sector-restricted localization score function
$Q_{\mathrm{sec}}(\hat{\mathbf{p}}_u)$ (Section V.D, Eq. (31), `main.tex:788–790`) on the open
domain $\{\hat{\mathbf{p}}_u \mid \forall i,\, \lVert \hat{\mathbf{p}}_u \rVert < c_0 \tau_i\}$
when $\mathcal{M}_s$ is bounded and measurable, $0 \le \delta_j \le \pi$, and every inverse
covariance matrix $\mathbf{V}_i^{-1}$ is symmetric. -/
theorem differentiableAt_sectorLocalizationScore {M_s : Set Point2D}
    (hM_bdd : Bornology.IsBounded M_s) (hM_meas : MeasurableSet M_s) (p_b : Point2D) (c0 : ℝ)
    {n : ℕ} (M : Fin n → PathMeasurement) (δ : Fin n → ℝ)
    (hδ : ∀ j : Fin n, 0 ≤ δ j ∧ δ j ≤ Real.pi)
    (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (hSymm : ∀ i : Fin n, (V_inv i).IsSymm)
    {p_hat : Point2D} (hτ : ∀ i : Fin n, ‖p_hat‖ < c0 * (M i).toa) :
    DifferentiableAt ℝ (sectorLocalizationScore M_s p_b c0 M δ V_inv) p_hat := by
  let S : Set Point2D := ⋃ j : Fin n, sectorReflectorSet M_s p_b (M j).aoa (δ j)
  have hS_bdd : Bornology.IsBounded S :=
    Bornology.isBounded_iUnion.mpr fun j ↦
      hM_bdd.subset (sectorReflectorSet_subset M_s p_b (M j).aoa (δ j))
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun j ↦
      measurableSet_sectorReflectorSet hM_meas p_b (M j).aoa (hδ j).1 (hδ j).2
  have h_eq : sectorLocalizationScore M_s p_b c0 M δ V_inv = localizationScore S c0 M V_inv :=
    funext (sectorLocalizationScore_def M_s p_b c0 M δ V_inv)
  rw [h_eq]
  exact differentiableAt_localizationScore hS_bdd hS_meas c0 M V_inv hSymm hτ

/-- Gradient ascent step $\hat{\mathbf{p}}_u^{(t+1)} = \hat{\mathbf{p}}_u^{(t)} +
\gamma \nabla Q(\hat{\mathbf{p}}_u^{(t)})$ using Mathlib's `gradient`
(Section V.D, Eq. (32), `main.tex:795-798`). -/
noncomputable def gradientAscentStep (Q : Point2D → ℝ) (γ : ℝ) (p_t : Point2D) : Point2D :=
  p_t + γ • gradient Q p_t

theorem gradientAscentStep_def (Q : Point2D → ℝ) (γ : ℝ) (p_t : Point2D) :
    gradientAscentStep Q γ p_t = p_t + γ • gradient Q p_t := by
  unfold gradientAscentStep; rfl

@[simp]
theorem gradientAscentStep_zero (Q : Point2D → ℝ) (p_t : Point2D) :
    gradientAscentStep Q 0 p_t = p_t := by
  rw [gradientAscentStep_def, zero_smul, add_zero]

/-- For nonzero step size $\gamma \ne 0$, a gradient ascent step leaves $\hat{\mathbf{p}}_u^{(t)}$
unchanged if and only if $\nabla Q(\hat{\mathbf{p}}_u^{(t)}) = 0$. -/
theorem gradientAscentStep_eq_self_iff (Q : Point2D → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (p_t : Point2D) :
    gradientAscentStep Q γ p_t = p_t ↔ gradient Q p_t = 0 := by
  rw [gradientAscentStep_def, add_eq_left, smul_eq_zero, or_iff_right hγ]

/-- For $\gamma > 0$ and $\nabla Q(\hat{\mathbf{p}}_u^{(t)}) \ne 0$, the gradient ascent
displacement $\hat{\mathbf{p}}_u^{(t+1)} - \hat{\mathbf{p}}_u^{(t)}$ has strictly positive inner
product with $\nabla Q(\hat{\mathbf{p}}_u^{(t)})$ (Eq. (32)). -/
theorem inner_gradientAscentStep_sub_pos (Q : Point2D → ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p_t : Point2D} (hgrad : gradient Q p_t ≠ 0) :
    0 < ⟪gradient Q p_t, gradientAscentStep Q γ p_t - p_t⟫_ℝ := by
  rw [gradientAscentStep_def, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hgrad))

private theorem hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point2D → E} {p_t g : Point2D} (hf : DifferentiableAt ℝ f p_t) :
    HasDerivAt (fun γ : ℝ ↦ f (p_t + γ • g)) (fderiv ℝ f p_t g) 0 := by
  have hfd : HasFDerivAt f (fderiv ℝ f p_t) (p_t + (0 : ℝ) • g) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  have hline : HasFDerivAt (fun γ : ℝ ↦ p_t + γ • g)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight g) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.smul_const g).const_add p_t
  simpa [Function.comp_def] using (hfd.comp 0 hline).hasDerivAt

/-- Local strict ascent of gradient ascent (Eq. (32), `main.tex:794-798`): if $Q$ is Fréchet
differentiable at $\hat{\mathbf{p}}_u^{(t)}$ with $\nabla Q(\hat{\mathbf{p}}_u^{(t)}) \ne 0$, then
there exists $\gamma_0 > 0$ such that $Q(\hat{\mathbf{p}}_u^{(t)}) <
Q(\hat{\mathbf{p}}_u^{(t)} + \gamma \nabla Q(\hat{\mathbf{p}}_u^{(t)}))$ for all
$\gamma \in (0, \gamma_0)$. -/
theorem exists_pos_strictAscent_gradientAscentStep {Q : Point2D → ℝ} {p_t : Point2D}
    (hdiff : DifferentiableAt ℝ Q p_t) (hgrad : gradient Q p_t ≠ 0) :
    ∃ γ₀ > 0, ∀ γ ∈ Set.Ioo 0 γ₀, Q p_t < Q (gradientAscentStep Q γ p_t) := by
  set g : Point2D := gradient Q p_t
  have hderiv : HasDerivAt (fun γ : ℝ ↦ Q (p_t + γ • g)) (‖g‖ ^ 2) 0 := by
    have hval : (fderiv ℝ Q p_t) g = ‖g‖ ^ 2 := by
      rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
    simpa [hval] using hasDerivAt_comp_line (g := g) hdiff
  have hpos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hev : ∀ᶠ γ in 𝓝[≠] (0 : ℝ), 0 < γ⁻¹ * (Q (p_t + γ • g) - Q p_t) := by
    filter_upwards [hderiv.tendsto_slope_zero.eventually (lt_mem_nhds hpos)] with γ hγ
    simpa [smul_eq_mul] using hγ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := hev
  refine ⟨γ₀, hγ₀_pos, fun γ hγ ↦ ?_⟩
  have hinv_pos : 0 < γ⁻¹ * (Q (p_t + γ • g) - Q p_t) :=
    hγ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hγ.1]; exact hγ.2) hγ.1.ne'
  have hdiff_pos : 0 < Q (p_t + γ • g) - Q p_t :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hγ.1)).mp hinv_pos
  rw [gradientAscentStep_def]; linarith

/-- Local strict ascent of gradient ascent applied directly to the localization score function
$Q(\hat{\mathbf{p}}_u)$ (Section V.D, Eqs. (28) and (32)). -/
theorem exists_pos_strictAscent_localizationScore {M_s : Set Point2D}
    (hM_bdd : Bornology.IsBounded M_s) (hM_meas : MeasurableSet M_s) (c0 : ℝ) {n : ℕ}
    (M : Fin n → PathMeasurement) (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : ∀ i : Fin n, (V_inv i).IsSymm) {p_t : Point2D}
    (hτ : ∀ i : Fin n, ‖p_t‖ < c0 * (M i).toa)
    (hgrad : gradient (localizationScore M_s c0 M V_inv) p_t ≠ 0) :
    ∃ γ₀ > 0, ∀ γ ∈ Set.Ioo 0 γ₀,
      localizationScore M_s c0 M V_inv p_t <
        localizationScore M_s c0 M V_inv
          (gradientAscentStep (localizationScore M_s c0 M V_inv) γ p_t) :=
  exists_pos_strictAscent_gradientAscentStep
    (differentiableAt_localizationScore hM_bdd hM_meas c0 M V_inv hSymm hτ) hgrad

/-- Local strict ascent of gradient ascent applied directly to the sector-restricted localization
score function $Q_{\mathrm{sec}}(\hat{\mathbf{p}}_u)$ (Section V.D, Eqs. (31)–(32)). -/
theorem exists_pos_strictAscent_sectorLocalizationScore {M_s : Set Point2D}
    (hM_bdd : Bornology.IsBounded M_s) (hM_meas : MeasurableSet M_s) (p_b : Point2D) (c0 : ℝ)
    {n : ℕ} (M : Fin n → PathMeasurement) (δ : Fin n → ℝ)
    (hδ : ∀ j : Fin n, 0 ≤ δ j ∧ δ j ≤ Real.pi)
    (V_inv : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (hSymm : ∀ i : Fin n, (V_inv i).IsSymm)
    {p_t : Point2D} (hτ : ∀ i : Fin n, ‖p_t‖ < c0 * (M i).toa)
    (hgrad : gradient (sectorLocalizationScore M_s p_b c0 M δ V_inv) p_t ≠ 0) :
    ∃ γ₀ > 0, ∀ γ ∈ Set.Ioo 0 γ₀,
      sectorLocalizationScore M_s p_b c0 M δ V_inv p_t <
        sectorLocalizationScore M_s p_b c0 M δ V_inv
          (gradientAscentStep (sectorLocalizationScore M_s p_b c0 M δ V_inv) γ p_t) :=
  exists_pos_strictAscent_gradientAscentStep
    (differentiableAt_sectorLocalizationScore hM_bdd hM_meas p_b c0 M δ hδ V_inv hSymm hτ) hgrad

private theorem gradient_pointX_eq_fderiv_basis0 {Q : Point2D → ℝ} (p : Point2D) :
    pointX (gradient Q p) = fderiv ℝ Q p (point2D 1 0) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [pointX_def, point2D_apply_zero, point2D_apply_one]

private theorem gradient_pointY_eq_fderiv_basis1 {Q : Point2D → ℝ} (p : Point2D) :
    pointY (gradient Q p) = fderiv ℝ Q p (point2D 0 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [pointY_def, point2D_apply_zero, point2D_apply_one]

/-- Numerical finite-difference approximation of the $x$-component of $\nabla Q(\hat{\mathbf{p}}_u)$
as $\Delta x \to 0$ (Section V.D, `main.tex:800`):
$$\lim_{\Delta x \to 0,\, \Delta x \ne 0}
\frac{Q(\hat{\mathbf{p}}_u + (\Delta x, 0)) - Q(\hat{\mathbf{p}}_u)}{\Delta x} =
\bigl(\nabla Q(\hat{\mathbf{p}}_u)\bigr)_x.$$ -/
theorem tendsto_finiteDiff_x_gradient {Q : Point2D → ℝ} {p_t : Point2D}
    (hdiff : DifferentiableAt ℝ Q p_t) :
    Filter.Tendsto (fun Δx : ℝ ↦ (Q (p_t + point2D Δx 0) - Q p_t) / Δx)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (pointX (gradient Q p_t))) := by
  have hslope := (hasDerivAt_comp_line (g := point2D 1 0) hdiff).tendsto_slope_zero
  rw [← gradient_pointX_eq_fderiv_basis0 p_t] at hslope
  refine hslope.congr fun Δx ↦ ?_
  have hpt : (0 + Δx) • point2D 1 0 = point2D Δx 0 := by ext i; fin_cases i <;> simp
  simp only [zero_smul, add_zero, hpt, smul_eq_mul, inv_mul_eq_div]

/-- Numerical finite-difference approximation of the $y$-component of $\nabla Q(\hat{\mathbf{p}}_u)$
as $\Delta y \to 0$ (Section V.D, `main.tex:800`):
$$\lim_{\Delta y \to 0,\, \Delta y \ne 0}
\frac{Q(\hat{\mathbf{p}}_u + (0, \Delta y)) - Q(\hat{\mathbf{p}}_u)}{\Delta y} =
\bigl(\nabla Q(\hat{\mathbf{p}}_u)\bigr)_y.$$ -/
theorem tendsto_finiteDiff_y_gradient {Q : Point2D → ℝ} {p_t : Point2D}
    (hdiff : DifferentiableAt ℝ Q p_t) :
    Filter.Tendsto (fun Δy : ℝ ↦ (Q (p_t + point2D 0 Δy) - Q p_t) / Δy)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (pointY (gradient Q p_t))) := by
  have hslope := (hasDerivAt_comp_line (g := point2D 0 1) hdiff).tendsto_slope_zero
  rw [← gradient_pointY_eq_fderiv_basis1 p_t] at hslope
  refine hslope.congr fun Δy ↦ ?_
  have hpt : (0 + Δy) • point2D 0 1 = point2D 0 Δy := by ext i; fin_cases i <;> simp
  simp only [zero_smul, add_zero, hpt, smul_eq_mul, inv_mul_eq_div]

/-- Joint non-vacuity witness for Sections V.B–V.D (`localizationScore`,
`sectorReflectorSet`, `preLocalizationRegion`, `differentiableAt_localizationScore`,
`differentiableAt_sectorLocalizationScore`, `exists_pos_strictAscent_localizationScore`, and
`exists_pos_strictAscent_sectorLocalizationScore`) on $n = 1$, $c_0 = 1$,
$\mathcal{M}_s = [2, 3] \times [1, 2]$, $M_0 = (0, 3)$, $V_0^{-1} = I_2$,
$\hat{\mathbf{p}}_u^{(0)} = 0$. -/
theorem localizationStrategy_nonvacuous :
    let c0 : ℝ := 1
    let M_s : Set Point2D := {p : Point2D | pointX p ∈ Set.Icc 2 3 ∧ pointY p ∈ Set.Icc 1 2}
    let M : Fin 1 → PathMeasurement := fun _ ↦ ⟨0, 3⟩
    let V_inv : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let δ : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
    let τ₀ : Fin 1 → ℝ := fun _ ↦ 2
    let τ₁ : Fin 1 → ℝ := fun _ ↦ 5
    let p_θ : Fin 1 → Point2D := fun _ ↦ point2D 2 0
    let p_u : Point2D := point2D 1 0
    let p_hat : Point2D := 0
    let Q := localizationScore M_s c0 M V_inv
    DifferentiableAt ℝ Q p_hat ∧
      gradient Q p_hat ≠ 0 ∧
      (∃ γ₀ > 0, ∀ γ ∈ Set.Ioo 0 γ₀, Q p_hat < Q (gradientAscentStep Q γ p_hat)) ∧
      point2D 2 2 ∈ sectorReflectorSet M_s 0 (M 0).aoa (δ 0) ∧
      p_u ∈ preLocalizationRegion c0 τ₀ τ₁ 0 p_θ := by
  intro c0 M_s M V_inv δ τ₀ τ₁ p_θ p_u p_hat Q
  have hM_bdd : Bornology.IsBounded M_s :=
    (Metric.isBounded_closedBall (x := (0 : Point2D)) (r := 5)).subset fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ 5 ^ 2 := by
        rw [norm_sq_eq_pointX_sq_add_pointY_sq]; nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      nlinarith [norm_nonneg p]
  have hM_closed : IsClosed M_s :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ).continuous)
  have hM_meas : MeasurableSet M_s := hM_closed.measurableSet
  have hSymm : ∀ i : Fin 1, (V_inv i).IsSymm := fun _ ↦ Matrix.isSymm_one
  have hτ : ∀ i : Fin 1, ‖p_hat‖ < c0 * (M i).toa := fun i ↦ by
    fin_cases i; simp [p_hat, c0, M]
  have hfd_Q := hasFDerivAt_localizationScore hM_bdd hM_meas c0 M V_inv hSymm hτ
  have hdiff : DifferentiableAt ℝ Q p_hat := hfd_Q.differentiableAt
  have hgrad_ne : gradient Q p_hat ≠ 0 := by
    intro hgrad0
    have hfd_apply : fderiv ℝ Q p_hat (point2D 1 0) = 0 := by
      rw [← toDual_gradient, hgrad0, map_zero]; rfl
    rw [hfd_Q.fderiv] at hfd_apply
    let G : Point2D → Point2D →L[ℝ] ℝ := fun s ↦
      (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 1,
        dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
          (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) •
        ∑ i : Fin 1,
          ((2 : ℝ) • quadFormLinear (V_inv i)
            (reflectorResidual c0 (M i).toa (M i).aoa p_hat s)).comp
            (fderiv ℝ (reflectorMap c0 (M i).toa (M i).aoa) p_hat)
    have hG_int : IntegrableOn G M_s := by
      have hF0 : Continuous fun s : Point2D ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 1,
          dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
            (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ
          fun i _ ↦ continuous_quadForm_residual c0 (M i) (V_inv i) p_hat))
      have hq : Continuous fun s : Point2D ↦
          quadFormLinear (V_inv 0) (reflectorResidual c0 (M 0).toa (M 0).aoa p_hat s) := by
        simp only [quadFormLinear, reflectorResidual_def]
        have hsub : Continuous fun s : Point2D ↦ reflectorMap c0 (M 0).toa (M 0).aoa p_hat - s :=
          continuous_const.sub continuous_id
        have h0 := (EuclideanSpace.proj (0 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.comp hsub
        have h1 := (EuclideanSpace.proj (1 : Fin 2) : Point2D →L[ℝ] ℝ).continuous.comp hsub
        fun_prop
      have hcomp := (ContinuousLinearMap.compL ℝ Point2D Point2D ℝ |>.flip
        (fderiv ℝ (reflectorMap c0 (M 0).toa (M 0).aoa) p_hat)).continuous.comp
        ((continuous_const : Continuous fun _ : Point2D ↦ (2 : ℝ)).smul hq)
      have hG_eq : G = fun s ↦ (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 1,
          dotProduct (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp
            (V_inv i *ᵥ (reflectorResidual c0 (M i).toa (M i).aoa p_hat s).ofLp))) •
          (((2 : ℝ) • quadFormLinear (V_inv 0)
            (reflectorResidual c0 (M 0).toa (M 0).aoa p_hat s)).comp
            (fderiv ℝ (reflectorMap c0 (M 0).toa (M 0).aoa) p_hat)) := funext fun s ↦ by
        ext v; simp [G]
      have hG_cont : Continuous G := by
        rw [hG_eq]; exact (continuous_const.mul hF0).smul hcomp
      exact hG_cont.continuousOn.integrableOn_compact
        (hM_bdd.isCompact_closure.of_isClosed_subset hM_closed subset_closure)
    have hfd_map0 : fderiv ℝ (reflectorMap c0 3 0) 0 (point2D 1 0) = point2D (1 / 2) 0 := by
      have hcomp := hasDerivAt_comp_line (g := point2D 1 0)
        (differentiableAt_reflectorMap (c0 := c0) (τ := 3) (p_u := (0 : Point2D)) 0
          (by simp [c0]))
      have hfun : (fun t : ℝ ↦ reflectorMap c0 3 0 ((0 : Point2D) + t • point2D 1 0)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ ↦ point2D ((3 + t) / 2) 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
        have hnorm_t : ‖t • point2D 1 0‖ = |t| := by
          rw [norm_smul, Real.norm_eq_abs, norm_point2D]; norm_num
        apply point2D_ext
        · rw [zero_add, reflectorMap_x]
          simp only [pointX_smul, pointX_point2D, mul_one, pointY_smul, pointY_point2D,
            mul_zero, add_zero, Real.cos_zero, Real.sin_zero, hnorm_t, sq_abs]
          have hne : (3 : ℝ) - t ≠ 0 := by
            linarith [(abs_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using ht)).2]
          field_simp [c0, hne]; ring
        · rw [zero_add, reflectorMap_y]; simp
      have hderiv_at :
          HasDerivAt (fun t : ℝ ↦ point2D ((3 + t) / 2) 0) (point2D (1 / 2) 0) 0 := by
        have hx : HasDerivAt (fun t : ℝ ↦ (3 + t) / 2) (1 / 2) 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).add (hasDerivAt_id 0)).div_const 2
        rw [show (fun t : ℝ ↦ point2D ((3 + t) / 2) 0) =
            fun t : ℝ ↦ ((3 + t) / 2) • point2D 1 0 from by ext t i; fin_cases i <;> simp]
        convert hx.smul_const (point2D 1 0) using 1
        ext i; fin_cases i <;> simp
      exact (hcomp.congr_of_eventuallyEq hfun.symm).unique hderiv_at
    have hG_pos_pt : ∀ s ∈ M_s, 0 < G s (point2D 1 0) := by
      intro s hs
      dsimp only [G]
      simp only [Fin.sum_univ_one, c0, M, V_inv, p_hat, smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, quadFormLinear_apply, hfd_map0]
      have hmap0 : reflectorMap 1 3 0 0 = point2D (3 / 2) 0 := by
        apply point2D_ext
        · rw [reflectorMap_x, pointX_zero, pointY_zero, Real.cos_zero, Real.sin_zero, norm_zero,
            pointX_point2D]
          norm_num
        · rw [reflectorMap_y, pointX_zero, pointY_zero, Real.cos_zero, Real.sin_zero, norm_zero,
            pointY_point2D]
          norm_num
      have hdot :
          dotProduct (reflectorResidual 1 3 0 0 s).ofLp
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (point2D (1 / 2) 0).ofLp) =
            (3 / 2 - pointX s) * (1 / 2) := by
        rw [reflectorResidual_def, hmap0]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pointX_def]
      rw [hdot]
      have hx2 : 2 ≤ pointX s := hs.1.1
      have hexp : 0 < Real.exp (-(1 / 2 : ℝ) * dotProduct (reflectorResidual 1 3 0 0 s).ofLp
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (reflectorResidual 1 3 0 0 s).ofLp)) :=
        Real.exp_pos _
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hvol_pos : 0 < volume M_s := by
      have hpre : point2DToProd.symm ⁻¹' M_s = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (1 : ℝ) 2 := by
        ext ⟨x, y⟩
        simp only [M_s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_prod,
          point2DToProd_symm_apply, pointX_point2D, pointY_point2D]
      rw [← measurePreserving_point2DToProd.symm.measure_preimage hM_meas.nullMeasurableSet,
        hpre, Measure.volume_eq_prod, Measure.prod_prod]
      simp only [Real.volume_Icc]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have h_int_pos : 0 < ∫ s in M_s, G s (point2D 1 0) := by
      let φ : Point2D → ℝ := fun s ↦ G s (point2D 1 0)
      change 0 < ∫ s in M_s, φ s
      have hφ_int : IntegrableOn φ M_s :=
        (ContinuousLinearMap.apply ℝ ℝ (point2D 1 0)).integrable_comp hG_int
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (by rw [Pi.zero_def, EventuallyLE, ae_restrict_iff' hM_meas]
            exact .of_forall fun s hs ↦ (hG_pos_pt s hs).le) hφ_int]
      exact lt_of_lt_of_le hvol_pos (measure_mono fun s hs ↦ ⟨(hG_pos_pt s hs).ne', hs⟩)
    change (∫ s in M_s, G s) (point2D 1 0) = 0 at hfd_apply
    rw [ContinuousLinearMap.integral_apply hG_int (point2D 1 0)] at hfd_apply
    linarith
  have hasc := exists_pos_strictAscent_localizationScore hM_bdd hM_meas c0 M V_inv hSymm hτ hgrad_ne
  have hsec : point2D 2 2 ∈ sectorReflectorSet M_s 0 (M 0).aoa (δ 0) := by
    have hray : point2D 2 2 ∈ aoaRayLocus 0 (Real.pi / 4) := by
      rw [mem_aoaRayLocus_iff]; refine ⟨2 * Real.sqrt 2, by positivity, ?_⟩
      apply point2D_ext
      · simp only [zero_add, pointX_point2D, Real.cos_pi_div_four]; ring_nf; norm_num
      · simp only [zero_add, pointY_point2D, Real.sin_pi_div_four]; ring_nf; norm_num
    refine mem_sectorReflectorSet_of_mem_aoaRayLocus (by simp [M_s]; norm_num) hray ?_
    simp only [M, δ, sub_zero, abs_of_pos (by positivity : 0 < Real.pi / 4)]
    linarith [Real.pi_pos]
  have hpre : p_u ∈ preLocalizationRegion c0 τ₀ τ₁ 0 p_θ := by
    rw [mem_preLocalizationRegion_iff]; intro i; fin_cases i; rw [mem_localSectorRegion_iff]
    have h1 : ‖p_u - p_θ 0‖ = 1 := by
      rw [show p_u - p_θ 0 = point2D (-1) 0 from by
        apply point2D_ext
        · simp [p_u, p_θ]; norm_num
        · simp [p_u, p_θ], norm_point2D]
      norm_num
    have h2 : ‖(0 : Point2D) - p_θ 0‖ = 2 := by
      rw [show (0 : Point2D) - p_θ 0 = point2D (-2) 0 from by
        apply point2D_ext
        · change (0 : Point2D).ofLp 0 - (p_θ 0).ofLp 0 = -2; simp [p_θ]
        · change (0 : Point2D).ofLp 1 - (p_θ 0).ofLp 1 = 0; simp [p_θ], norm_point2D]
      rw [show ((-2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h1, h2]; norm_num [c0, τ₀, τ₁]
  exact ⟨hdiff, hgrad_ne, hasc, hsec, hpre⟩
end Papers.arxiv_2406_00563
