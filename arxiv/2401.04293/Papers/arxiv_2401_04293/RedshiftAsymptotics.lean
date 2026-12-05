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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Small-Redshift Denominator Asymptotics and Curvature Memory Limit

Formalizes the small-redshift logarithmic denominator asymptotics and the Lorentzian
Bertrand–Puiseux curvature memory limit (`Eq. 4`) from Section 4 of Carfora
and Familiari (`arXiv:2401.04293v1`), together with the area-excess reformulation (`Eq. 3`), the
decelerating Hubble distance–redshift relation, and the algebraic separation into matter-contrast
and dark-energy contributions (`Eqs. 6–7`).

## Main declarations

* `Papers.arxiv_2401_04293.redshiftLogDenominator`: the small-redshift denominator
  `(1 + ẑ)² ln²(1 + (1 + q₀) ẑ)`.
* `Papers.arxiv_2401_04293.redshiftLogDenominator_pos`: strict positivity of
  `redshiftLogDenominator q₀ z_hat` for `0 < 1 + q₀` and `0 < z_hat`.
* `Papers.arxiv_2401_04293.tendsto_log_one_add_mul_div`,
  `Papers.arxiv_2401_04293.tendsto_redshiftLogDenominator_div_sq`,
  `Papers.arxiv_2401_04293.tendsto_scaled_inv_redshiftLogDenominator`: punctured-neighborhood
  Taylor limits as `ẑ → 0` showing `(1 + ẑ)² ln²(1 + (1 + q₀) ẑ) ~ (1 + q₀)² ẑ²`.
* `Papers.arxiv_2401_04293.curvatureMemoryQuotient`: the adimensional curvature memory quotient
  `24 (1 + q₀)² (δ^{(2)} + 2 δ^{(1)}) / ((1 + ẑ)² ln²(1 + (1 + q₀) ẑ))`.
* `Papers.arxiv_2401_04293.tendsto_curvatureMemoryQuotient`: the small-redshift curvature
  memory limit (`Eq. 4`), converging to `(R̂(p) - R(p)) / (12 H₀²)` where
  `R(p)` and `R̂(p)` are the spacetime scalar curvatures of the physical metric `g` and reference
  FLRW metric `ĝ` at the observation point `p`.
* `Papers.arxiv_2401_04293.tendsto_curvatureMemoryQuotient_of_areaExpansion`: derivation of the
  same curvature memory limit from the celestial sphere area excess `Eq. 3`, the geodesic-ball
  Lorentzian Bertrand–Puiseux expansion, and the Hubble distance–redshift relation `r(ẑ)/ẑ → 1/H₀`.
* `Papers.arxiv_2401_04293.deceleratingHubbleRadius`,
  `Papers.arxiv_2401_04293.tendsto_deceleratingHubbleRadius_div`: small-redshift asymptotic
  behavior `r(ẑ)/ẑ → 1/H₀` for the decelerating Hubble law `r(ẑ) = ẑ / (H₀ (1 + (1 + q₀) ẑ))`.

## Source correspondence

* `Carfora_Familiari_Dark.tex`: Section 4 (`Eq. 3`, `Eq. 4` /
  `\label{limitMem}`, `Eqs. 6–7` / `\label{mattertermsCorr}` and `\label{OmegatermsCorr}`,
  lines 201–248).

## Formalization Notes

* None in Section 4 (`Eqs. 3–7`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04293

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

section RedshiftDenominator

/-- The **small-redshift logarithmic denominator** `(1 + ẑ)² ln²(1 + (1 + q₀) ẑ)` appearing in
the curvature memory limit (`Eq. 4`) and its density-contrast / dark-energy
decomposition (`Eqs. 6–7`) for deceleration parameter `q₀` and FLRW redshift `ẑ`. -/
@[expose]
def redshiftLogDenominator (q₀ z_hat : ℝ) : ℝ :=
  (1 + z_hat) ^ 2 * (Real.log (1 + (1 + q₀) * z_hat)) ^ 2

theorem redshiftLogDenominator_def (q₀ z_hat : ℝ) :
    redshiftLogDenominator q₀ z_hat = (1 + z_hat) ^ 2 * (Real.log (1 + (1 + q₀) * z_hat)) ^ 2 :=
  rfl

/-- The small-redshift logarithmic denominator is always non-negative. -/
theorem redshiftLogDenominator_nonneg (q₀ z_hat : ℝ) : 0 ≤ redshiftLogDenominator q₀ z_hat := by
  rw [redshiftLogDenominator_def]
  positivity

/-- At zero redshift `ẑ = 0`, the logarithmic denominator vanishes. -/
@[simp]
theorem redshiftLogDenominator_zero (q₀ : ℝ) : redshiftLogDenominator q₀ 0 = 0 := by
  simp [redshiftLogDenominator_def]

/-- When `1 + q₀ > 0` (in particular for the cosmological value `q₀ ≈ -0.55`) and `ẑ > 0`, the
small-redshift logarithmic denominator is strictly positive. -/
theorem redshiftLogDenominator_pos {q₀ z_hat : ℝ} (hq : 0 < 1 + q₀) (hz : 0 < z_hat) :
    0 < redshiftLogDenominator q₀ z_hat := by
  rw [redshiftLogDenominator_def]
  have h1 : 0 < 1 + z_hat := by linarith
  have harg : 1 < 1 + (1 + q₀) * z_hat := by
    have hmul : 0 < (1 + q₀) * z_hat := mul_pos hq hz
    linarith
  have hlog : 0 < Real.log (1 + (1 + q₀) * z_hat) := Real.log_pos harg
  positivity

end RedshiftDenominator

section SmallRedshiftLimits

/-- **First-order logarithmic Taylor limit**: for any `c : ℝ`, `ln(1 + c z) / z → c` as `z → 0`
in the punctured neighborhood `𝓝[≠] 0`. -/
theorem tendsto_log_one_add_mul_div (c : ℝ) :
    Filter.Tendsto (fun z : ℝ ↦ Real.log (1 + c * z) / z) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 + c * z) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 + c * z)) c 0 := by
    have hcomp := (Real.hasDerivAt_log (x := 1 + c * 0) (by norm_num)).comp (0 : ℝ) hlin
    simpa [Function.comp_def] using hcomp
  simpa [div_eq_inv_mul] using hlog.tendsto_slope_zero

/-- **Second-order squared logarithmic Taylor limit**: for any `c : ℝ`, `ln²(1 + c z) / z² → c²`
as `z → 0` in the punctured neighborhood `𝓝[≠] 0`. -/
theorem tendsto_log_one_add_mul_div_sq (c : ℝ) :
    Filter.Tendsto (fun z : ℝ ↦ (Real.log (1 + c * z)) ^ 2 / z ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (c ^ 2)) := by
  have hsq : (fun z : ℝ ↦ (Real.log (1 + c * z)) ^ 2 / z ^ 2) =
      fun z : ℝ ↦ (Real.log (1 + c * z) / z) ^ 2 := by
    ext z
    rw [div_pow]
  rw [hsq]
  exact (tendsto_log_one_add_mul_div c).pow 2

/-- **Small-redshift asymptotic rate of `redshiftLogDenominator`**: for any `q₀ : ℝ`,
`redshiftLogDenominator q₀ z / z² → (1 + q₀)²` as `z → 0` in `𝓝[≠] 0`. -/
theorem tendsto_redshiftLogDenominator_div_sq (q₀ : ℝ) :
    Filter.Tendsto (fun z : ℝ ↦ redshiftLogDenominator q₀ z / z ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 + q₀) ^ 2)) := by
  have hfactor : (fun z : ℝ ↦ redshiftLogDenominator q₀ z / z ^ 2) =
      fun z : ℝ ↦ (1 + z) ^ 2 * ((Real.log (1 + (1 + q₀) * z)) ^ 2 / z ^ 2) := by
    ext z
    rw [redshiftLogDenominator_def, mul_div_assoc]
  rw [hfactor]
  have h1 : Filter.Tendsto (fun z : ℝ ↦ (1 + z) ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hcont : Continuous (fun z : ℝ ↦ (1 + z) ^ 2) :=
      (continuous_const.add continuous_id).pow 2
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using h1.mul (tendsto_log_one_add_mul_div_sq (1 + q₀))

/-- **Normalized reciprocal denominator limit**: for `1 + q₀ ≠ 0`,
`(1 + q₀)² z² / redshiftLogDenominator q₀ z → 1` as `z → 0` in `𝓝[≠] 0`. -/
theorem tendsto_scaled_inv_redshiftLogDenominator {q₀ : ℝ} (hq : 1 + q₀ ≠ 0) :
    Filter.Tendsto (fun z : ℝ ↦ (1 + q₀) ^ 2 * z ^ 2 / redshiftLogDenominator q₀ z)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hq2 : (1 + q₀) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hinv := ((tendsto_redshiftLogDenominator_div_sq q₀).inv₀ hq2).const_mul ((1 + q₀) ^ 2)
  have hrew : (fun z : ℝ ↦ (1 + q₀) ^ 2 * (redshiftLogDenominator q₀ z / z ^ 2)⁻¹) =
      fun z : ℝ ↦ (1 + q₀) ^ 2 * z ^ 2 / redshiftLogDenominator q₀ z := by
    ext z
    rw [inv_div, mul_div_assoc']
  rw [hrew, mul_inv_cancel₀ hq2] at hinv
  exact hinv

end SmallRedshiftLimits

section CurvatureMemoryQuotient

/-- The **curvature memory quotient**
`24 (1 + q₀)² (δ^{(2)} + 2 δ^{(1)}) / ((1 + ẑ)² ln²(1 + (1 + q₀) ẑ))`
appearing on the left-hand side of the small-redshift curvature memory limit
(`Eq. 4`). -/
@[expose]
def curvatureMemoryQuotient (q₀ z_hat delta1 delta2 : ℝ) : ℝ :=
  24 * (1 + q₀) ^ 2 * (delta2 + 2 * delta1) / redshiftLogDenominator q₀ z_hat

theorem curvatureMemoryQuotient_def (q₀ z_hat delta1 delta2 : ℝ) :
    curvatureMemoryQuotient q₀ z_hat delta1 delta2 =
      24 * (1 + q₀) ^ 2 * (delta2 + 2 * delta1) / redshiftLogDenominator q₀ z_hat :=
  rfl

/-- Factorization of `curvatureMemoryQuotient` into the normalized denominator ratio
`(1 + q₀)² z² / denom` and the quadratic fluctuation combination `(δ^{(2)} + 2 δ^{(1)}) / z²`
for `z ≠ 0`. -/
theorem curvatureMemoryQuotient_eq_mul_div_sq (q₀ : ℝ) {z : ℝ} (hz : z ≠ 0)
    (delta1 delta2 : ℝ) :
    curvatureMemoryQuotient q₀ z delta1 delta2 =
      24 * ((1 + q₀) ^ 2 * z ^ 2 / redshiftLogDenominator q₀ z) *
        ((delta2 + 2 * delta1) / z ^ 2) := by
  rw [curvatureMemoryQuotient_def]
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp [hz2]

/-- Rewriting `curvatureMemoryQuotient` in terms of the celestial sphere area excess
`A(ℂ𝕊_z) - A(ℂ𝕊̂_{ẑ})` using `Eq. 3` (`δ^{(2)} + 2 δ^{(1)} = (A_phys - A_flrw) / (4π D̂²)`). -/
theorem curvatureMemoryQuotient_eq_of_area_excess {q₀ z_hat delta1 delta2 A_phys A_flrw D_hat : ℝ}
    (h_eq3 : delta2 + 2 * delta1 = (A_phys - A_flrw) / (4 * Real.pi * D_hat ^ 2)) :
    curvatureMemoryQuotient q₀ z_hat delta1 delta2 =
      24 * (1 + q₀) ^ 2 * ((A_phys - A_flrw) / (4 * Real.pi * D_hat ^ 2)) /
        redshiftLogDenominator q₀ z_hat := by
  rw [curvatureMemoryQuotient_def, h_eq3]

/-- Algebraic decomposition of `curvatureMemoryQuotient` into the quadratic variance-like term
(entering `Eq. 7`) and the linear sky-averaged area-distance
fluctuation term (entering `Eq. 6`). -/
theorem curvatureMemoryQuotient_eq_add (q₀ z_hat delta1 delta2 : ℝ) :
    curvatureMemoryQuotient q₀ z_hat delta1 delta2 =
      24 * (1 + q₀) ^ 2 * delta2 / redshiftLogDenominator q₀ z_hat +
        48 * (1 + q₀) ^ 2 * delta1 / redshiftLogDenominator q₀ z_hat := by
  rw [curvatureMemoryQuotient_def]
  ring

end CurvatureMemoryQuotient

section HubbleRelation

/-- The **standard linear Hubble radius** `r(ẑ) = ẑ / H₀` (`Section 4`, line 224). -/
@[expose]
def standardHubbleRadius (H₀ z_hat : ℝ) : ℝ :=
  z_hat / H₀

theorem standardHubbleRadius_def (H₀ z_hat : ℝ) :
    standardHubbleRadius H₀ z_hat = z_hat / H₀ :=
  rfl

/-- The **decelerating Hubble distance–redshift radius**
`r(ẑ) = ẑ / (H₀ (1 + (1 + q₀) ẑ))` corresponding to the low-redshift effective Hubble parameter
`H₀ (1 + (1 + q₀) ẑ)` (`Section 4`, line 224). -/
@[expose]
def deceleratingHubbleRadius (H₀ q₀ z_hat : ℝ) : ℝ :=
  z_hat / (H₀ * (1 + (1 + q₀) * z_hat))

theorem deceleratingHubbleRadius_def (H₀ q₀ z_hat : ℝ) :
    deceleratingHubbleRadius H₀ q₀ z_hat = z_hat / (H₀ * (1 + (1 + q₀) * z_hat)) :=
  rfl

/-- At the de Sitter deceleration parameter `q₀ = -1`, `deceleratingHubbleRadius` reduces to
`standardHubbleRadius`. -/
@[simp]
theorem deceleratingHubbleRadius_neg_one (H₀ z_hat : ℝ) :
    deceleratingHubbleRadius H₀ (-1) z_hat = standardHubbleRadius H₀ z_hat := by
  simp [deceleratingHubbleRadius_def, standardHubbleRadius_def]

/-- For `H₀ ≠ 0`, the standard Hubble radius satisfies `r(ẑ) / ẑ → 1 / H₀` as `ẑ → 0` in
`𝓝[≠] 0`. -/
theorem tendsto_standardHubbleRadius_div {H₀ : ℝ} (hH₀ : H₀ ≠ 0) :
    Filter.Tendsto (fun z : ℝ ↦ standardHubbleRadius H₀ z / z)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / H₀)) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [standardHubbleRadius_def]
  field_simp [hz, hH₀]

/-- For `H₀ ≠ 0` and any deceleration parameter `q₀`, the decelerating Hubble radius
`r(ẑ) = ẑ / (H₀ (1 + (1 + q₀) ẑ))` satisfies `r(ẑ) / ẑ → 1 / H₀` as `ẑ → 0` in `𝓝[≠] 0`. -/
theorem tendsto_deceleratingHubbleRadius_div {H₀ : ℝ} (hH₀ : H₀ ≠ 0) (q₀ : ℝ) :
    Filter.Tendsto (fun z : ℝ ↦ deceleratingHubbleRadius H₀ q₀ z / z)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / H₀)) := by
  have hcont : Continuous (fun z : ℝ ↦ H₀ * (1 + (1 + q₀) * z)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))
  have hval : H₀ * (1 + (1 + q₀) * (0 : ℝ)) ≠ 0 := by
    simpa using hH₀
  have hlim : Filter.Tendsto (fun z : ℝ ↦ (H₀ * (1 + (1 + q₀) * z))⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / H₀)) := by
    have h0 : (H₀ * (1 + (1 + q₀) * (0 : ℝ)))⁻¹ = 1 / H₀ := by simp [one_div]
    exact h0 ▸ ((hcont.continuousAt.inv₀ hval).tendsto.mono_left nhdsWithin_le_nhds)
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [deceleratingHubbleRadius_def]
  field_simp [hz, hH₀]

end HubbleRelation

section CurvatureMemoryLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

/-- **Eq. (4) — Lorentzian Bertrand–Puiseux curvature memory limit**:
given `1 + q₀ ≠ 0`, `H₀ ≠ 0`, Lorentzian metrics `g` and `g_hat` with Levi-Civita connections
`cov` and `cov_hat` on a smooth spacetime `X`, and an observation point `p : X` with spacetime
scalar curvatures `R_phys := g.scalarCurvature cov p` and
`R_flrw := g_hat.scalarCurvature cov_hat p`, if the sky-averaged area-distance relative
fluctuations satisfy the small-redshift Lorentzian Bertrand–Puiseux expansion
`(δ^{(2)}(ẑ) + 2 δ^{(1)}(ẑ)) / ẑ² → (R_flrw - R_phys) / (288 H₀²)` as `ẑ → 0`, then
`curvatureMemoryQuotient q₀ ẑ (δ^{(1)}(ẑ)) (δ^{(2)}(ẑ)) → (R_flrw - R_phys) / (12 H₀²)`. -/
theorem tendsto_curvatureMemoryQuotient
    {q₀ H₀ : ℝ} (hq : 1 + q₀ ≠ 0) (hH₀ : H₀ ≠ 0)
    (g g_hat : ContMDiffNondegenerateMetric (I := I) (M := X))
    (cov cov_hat : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov_hat ∞]
    (p : X) (delta1 delta2 : ℝ → ℝ)
    (hexp : Filter.Tendsto (fun z : ℝ ↦ (delta2 z + 2 * delta1 z) / z ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((g_hat.scalarCurvature cov_hat p - g.scalarCurvature cov p) / (288 * H₀ ^ 2)))) :
    Filter.Tendsto (fun z : ℝ ↦ curvatureMemoryQuotient q₀ z (delta1 z) (delta2 z))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((g_hat.scalarCurvature cov_hat p - g.scalarCurvature cov p) / (12 * H₀ ^ 2))) := by
  let R_phys := g.scalarCurvature cov p
  let R_flrw := g_hat.scalarCurvature cov_hat p
  have hH₀2 : H₀ ^ 2 ≠ 0 := pow_ne_zero 2 hH₀
  have hden := (tendsto_scaled_inv_redshiftLogDenominator hq).const_mul 24
  have hprod := hden.mul hexp
  have hlim : 24 * 1 * ((R_flrw - R_phys) / (288 * H₀ ^ 2)) =
      (R_flrw - R_phys) / (12 * H₀ ^ 2) := by
    field_simp [hH₀2]
    ring
  rw [hlim] at hprod
  refine Filter.Tendsto.congr' ?_ hprod
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  exact (curvatureMemoryQuotient_eq_mul_div_sq q₀ hz (delta1 z) (delta2 z)).symm

/-- **Derivation of Eq. (4) from the geodesic-ball area expansion and
Hubble distance–redshift relation**: combining `Eq. 3`
(`δ^{(2)}(ẑ) + 2 δ^{(1)}(ẑ) = (A_phys(ẑ) - A_flrw(ẑ)) / (4π D̂(ẑ)²)`), the Lorentzian
Bertrand–Puiseux small-ball area expansion
`(A_phys(ẑ) - A_flrw(ẑ)) / (4π D̂(ẑ)² r(ẑ)²) → (R_flrw - R_phys) / 288`, and the Hubble
distance–redshift relation `r(ẑ) / ẑ → 1 / H₀` yields the curvature memory limit
`curvatureMemoryQuotient q₀ ẑ (δ^{(1)}(ẑ)) (δ^{(2)}(ẑ)) → (R_flrw - R_phys) / (12 H₀²)`. -/
theorem tendsto_curvatureMemoryQuotient_of_areaExpansion
    {q₀ H₀ : ℝ} (hq : 1 + q₀ ≠ 0) (hH₀ : H₀ ≠ 0)
    (g g_hat : ContMDiffNondegenerateMetric (I := I) (M := X))
    (cov cov_hat : CovariantDerivative I E (fun x : X ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov_hat ∞]
    (p : X) (delta1 delta2 A_phys A_flrw D_hat r : ℝ → ℝ)
    (h_eq3 : ∀ z : ℝ, delta2 z + 2 * delta1 z = (A_phys z - A_flrw z) / (4 * Real.pi * D_hat z ^ 2))
    (h_bp : Filter.Tendsto
      (fun z : ℝ ↦ (A_phys z - A_flrw z) / (4 * Real.pi * D_hat z ^ 2 * r z ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((g_hat.scalarCurvature cov_hat p - g.scalarCurvature cov p) / 288)))
    (h_hubble : Filter.Tendsto (fun z : ℝ ↦ r z / z) (nhdsWithin 0 {0}ᶜ) (nhds (1 / H₀))) :
    Filter.Tendsto (fun z : ℝ ↦ curvatureMemoryQuotient q₀ z (delta1 z) (delta2 z))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((g_hat.scalarCurvature cov_hat p - g.scalarCurvature cov p) / (12 * H₀ ^ 2))) := by
  let R_phys := g.scalarCurvature cov p
  let R_flrw := g_hat.scalarCurvature cov_hat p
  have hH₀2 : H₀ ^ 2 ≠ 0 := pow_ne_zero 2 hH₀
  have hprod := h_bp.mul (h_hubble.pow 2)
  have hlim : ((R_flrw - R_phys) / 288) * (1 / H₀) ^ 2 =
      (R_flrw - R_phys) / (288 * H₀ ^ 2) := by
    field_simp [hH₀2]
  rw [hlim] at hprod
  have hr_ne : ∀ᶠ z in nhdsWithin (0 : ℝ) {0}ᶜ, r z ≠ 0 := by
    filter_upwards [h_hubble.eventually_ne (one_div_ne_zero hH₀)] with z hz_div hr0
    simp [hr0] at hz_div
  have hexp : Filter.Tendsto (fun z : ℝ ↦ (delta2 z + 2 * delta1 z) / z ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((R_flrw - R_phys) / (288 * H₀ ^ 2))) := by
    refine Filter.Tendsto.congr' ?_ hprod
    filter_upwards [hr_ne] with z (hrz : r z ≠ 0)
    rw [h_eq3 z]
    field_simp [hrz]
  exact tendsto_curvatureMemoryQuotient hq hH₀ g g_hat cov cov_hat p delta1 delta2 hexp

end CurvatureMemoryLimit

end Papers.arxiv_2401_04293
