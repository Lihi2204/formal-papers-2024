module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v1), https://arxiv.org/abs/2411.19740v1, DOI:
   https://doi.org/10.1007/s10714-025-03364-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Kerr Spacetime in Boyer–Lindquist Coordinates, Dimensionless Spin, and Kinnersley Tetrad

This module formalizes Section 3.1 of Minucci and Panosso Macedo (2024, `arXiv:2411.19740v1`),
bridging the paper's horizon-scale (`r_h`, `κ = a / r_h`) parameterization to the canonical
upstream Kerr geometry carriers in `PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation`.

## Main declarations

* `Papers.arxiv_2411_19740.kerrSpinRatio`, `Papers.arxiv_2411_19740.innerAngularVelocity`,
  `Papers.arxiv_2411_19740.innerSurfaceGravity`, `Papers.arxiv_2411_19740.kerrPaperTortoise`,
  `Papers.arxiv_2411_19740.kerrAngularPhase`, `Papers.arxiv_2411_19740.kerrRadialSigma`,
  `Papers.arxiv_2411_19740.kerrSigmaZero`, `Papers.arxiv_2411_19740.kerrLapse`.
* `Papers.arxiv_2411_19740.outerHorizonRadius_eq_mass_div`,
  `Papers.arxiv_2411_19740.innerHorizonRadius_eq_mass_div`,
  `Papers.arxiv_2411_19740.innerHorizonRadius_eq_kappa_sq`,
  `Papers.arxiv_2411_19740.two_mul_mass_eq`,
  `Papers.arxiv_2411_19740.horizonAngularVelocity_eq_kappa`,
  `Papers.arxiv_2411_19740.innerAngularVelocity_eq_kappa`,
  `Papers.arxiv_2411_19740.outerSurfaceGravity_eq_kappa`,
  `Papers.arxiv_2411_19740.innerSurfaceGravity_eq_kappa`,
  `Papers.arxiv_2411_19740.kerrTortoiseCoord_partial_fraction`,
  `Papers.arxiv_2411_19740.kerrPaperTortoise_eq_kerrTortoiseCoord_sub`,
  `Papers.arxiv_2411_19740.hasDerivAt_kerrPaperTortoise`,
  `Papers.arxiv_2411_19740.kerrAngularPhase_partial_fraction`,
  `Papers.arxiv_2411_19740.hasDerivAt_kerrAngularPhase`.
* `Papers.arxiv_2411_19740.kerrBLMetric`, `Papers.arxiv_2411_19740.kerrBLInvMetric`,
  `Papers.arxiv_2411_19740.kinnersleyLPlus`, `Papers.arxiv_2411_19740.kinnersleyLMinus`,
  `Papers.arxiv_2411_19740.kinnersleyM`, `Papers.arxiv_2411_19740.isSymm_kerrBLMetric`,
  `Papers.arxiv_2411_19740.det_kerrBLMetric`, `Papers.arxiv_2411_19740.kerrBLMetric_mul_inv`,
  `Papers.arxiv_2411_19740.kinnersleyTetrad_orthonormal`,
  `Papers.arxiv_2411_19740.kerrBLInvMetric_eq_tetrad`,
  `Papers.arxiv_2411_19740.kerrGeometry_nonvacuity_witness`.

## Source correspondence

* `HypHeunC.tex` Section 3.1 (`L473–L515`), plus Kinnersley null tetrad (`L536–L539`):
  - `eq:Kerr_BL`–`eq:f` (`L477–L485`): `kerrBLMetric`, `kerrHorizonPoly`,
    `kerrRadialSigma`, `kerrSigmaZero`, `kerrLapse`.
  - `L489–L504`: `kerrSpinRatio`, `innerAngularVelocity`, `innerSurfaceGravity`, and `κ`-identities.
  - `eq:tort_r`–`eq:tort_chi` (`L509–L514`): `kerrTortoiseCoord`, `kerrPaperTortoise`,
    `kerrTortoiseCoord_partial_fraction`, `kerrPaperTortoise_eq_kerrTortoiseCoord_sub`,
    `kerrAngularPhase`, `hasDerivAt_kerrAngularPhase`.
  - `eq:Kin_null_tetrad_lk`–`eq:Kin_null_tetrad_m` (`L537–L539`): `kinnersleyLPlus`,
    `kinnersleyLMinus`, `kinnersleyM`, `kinnersleyTetrad_orthonormal`,
    `kerrBLInvMetric_eq_tetrad`.

## Formalization Notes

None in Section 3.1 (the differential identity `eq:tort_r` at `L509` has a minor typographical
superscript `a^a` for `a^2`, while the mathematical formula is `r^2 + a^2`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

/-! ### Horizon Radii, Dimensionless Spin `κ`, Angular Velocities, and Surface Gravities -/

/-- Dimensionless Kerr spin parameter `κ = a / r_h`, where `r_h = outerHorizonRadius M a`
(`L494`). -/
noncomputable def kerrSpinRatio (M a : ℝ) : ℝ := a / outerHorizonRadius M a

theorem kerrSpinRatio_def (M : ℝ) :
    kerrSpinRatio M = fun a ↦ a / outerHorizonRadius M a := rfl

@[simp, grind =]
theorem kerrSpinRatio_apply (M a : ℝ) :
    kerrSpinRatio M a = a / outerHorizonRadius M a := rfl

/-- Cauchy horizon angular velocity `Ω_c = a / (2 M r_c)` (`L500`). -/
noncomputable def innerAngularVelocity (M a : ℝ) : ℝ :=
  a / (2 * M * innerHorizonRadius M a)

theorem innerAngularVelocity_def (M : ℝ) :
    innerAngularVelocity M = fun a ↦ a / (2 * M * innerHorizonRadius M a) := rfl

@[simp, grind =]
theorem innerAngularVelocity_apply (M a : ℝ) :
    innerAngularVelocity M a = a / (2 * M * innerHorizonRadius M a) := rfl

/-- Cauchy horizon surface gravity `κ_c = (r_c - r_h) / (2 (r_c^2 + a^2))` (`= 1/(4M) - M Ω_c^2`,
`L504`). -/
noncomputable def innerSurfaceGravity (M a : ℝ) : ℝ :=
  (innerHorizonRadius M a - outerHorizonRadius M a) /
    (2 * (innerHorizonRadius M a ^ 2 + a ^ 2))

theorem innerSurfaceGravity_def (M : ℝ) :
    innerSurfaceGravity M = fun a ↦
      (innerHorizonRadius M a - outerHorizonRadius M a) /
        (2 * (innerHorizonRadius M a ^ 2 + a ^ 2)) := rfl

@[simp, grind =]
theorem innerSurfaceGravity_apply (M a : ℝ) :
    innerSurfaceGravity M a = (innerHorizonRadius M a - outerHorizonRadius M a) /
      (2 * (innerHorizonRadius M a ^ 2 + a ^ 2)) := rfl

/-- Kerr radial metric function `Σ(r, θ) = r^2 + a^2 cos^2 θ` (`eq:Sigmas`, `L484`). -/
noncomputable def kerrRadialSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * Real.cos θ ^ 2

theorem kerrRadialSigma_def (a r : ℝ) :
    kerrRadialSigma a r = fun θ ↦ r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := rfl

@[simp, grind =]
theorem kerrRadialSigma_apply (a r θ : ℝ) :
    kerrRadialSigma a r θ = r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := rfl

/-- Axis limit `Σ₀(r) = Σ(r, 0) = r^2 + a^2` (`eq:Sigmas`, `L484`). -/
def kerrSigmaZero (a r : ℝ) : ℝ := r ^ 2 + a ^ 2

theorem kerrSigmaZero_def (a : ℝ) :
    kerrSigmaZero a = fun r ↦ r ^ 2 + a ^ 2 := rfl

@[simp, grind =]
theorem kerrSigmaZero_apply (a r : ℝ) : kerrSigmaZero a r = r ^ 2 + a ^ 2 := rfl

theorem kerrRadialSigma_zero (a r : ℝ) : kerrRadialSigma a r 0 = kerrSigmaZero a r := by
  simp [kerrRadialSigma_apply, kerrSigmaZero_apply]

/-- Kerr lapse function `f(r, θ) = 1 - 2 M r / Σ(r, θ)` (`eq:f`, `L485`). -/
noncomputable def kerrLapse (M a r θ : ℝ) : ℝ := 1 - 2 * M * r / kerrRadialSigma a r θ

theorem kerrLapse_def (M a r : ℝ) :
    kerrLapse M a r = fun θ ↦ 1 - 2 * M * r / kerrRadialSigma a r θ := rfl

@[simp, grind =]
theorem kerrLapse_apply (M a r θ : ℝ) :
    kerrLapse M a r θ = 1 - 2 * M * r / kerrRadialSigma a r θ := rfl

/-- Normalized outer horizon radius `r_h / M = 1 + sqrt(1 - (a/M)^2)` for `M > 0` (`L489`). -/
theorem outerHorizonRadius_eq_mass_div {M a : ℝ} (hM : 0 < M) :
    outerHorizonRadius M a / M = 1 + Real.sqrt (1 - (a / M) ^ 2) := by
  rw [outerHorizonRadius_apply]
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM.ne'
  have h1 : M ^ 2 - a ^ 2 = M ^ 2 * (1 - (a / M) ^ 2) := by field_simp [hM.ne']
  rw [h1, Real.sqrt_mul hM2.le, Real.sqrt_sq hM.le]
  field_simp [hM.ne']

/-- Normalized inner horizon radius `r_c / M = 1 - sqrt(1 - (a/M)^2)` for `M > 0` (`L489`). -/
theorem innerHorizonRadius_eq_mass_div {M a : ℝ} (hM : 0 < M) :
    innerHorizonRadius M a / M = 1 - Real.sqrt (1 - (a / M) ^ 2) := by
  rw [innerHorizonRadius_apply]
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM.ne'
  have h1 : M ^ 2 - a ^ 2 = M ^ 2 * (1 - (a / M) ^ 2) := by field_simp [hM.ne']
  rw [h1, Real.sqrt_mul hM2.le, Real.sqrt_sq hM.le]
  field_simp [hM.ne']

/-- Sub-extremal horizon ratio `r_c = r_h κ^2` (`L494`). -/
theorem innerHorizonRadius_eq_kappa_sq {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    innerHorizonRadius M a =
      outerHorizonRadius M a * kerrSpinRatio M a ^ 2 := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hrh : outerHorizonRadius M a ≠ 0 := (outerHorizonRadius_pos hM a).ne'
  rw [kerrSpinRatio_apply]
  have hmul := outerHorizonRadius_mul_innerHorizonRadius ha2
  field_simp [hrh]
  linarith [hmul]

/-- Sub-extremal mass-horizon relation `2 M = r_h (1 + κ^2)` (`L496`). -/
theorem two_mul_mass_eq {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    2 * M = outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2) := by
  have hrc := innerHorizonRadius_eq_kappa_sq hM ha
  have hsum := outerHorizonRadius_add_innerHorizonRadius M a
  linarith

/-- Event horizon angular velocity `Ω_h = κ / (r_h (1 + κ^2))` (`L500`). -/
theorem horizonAngularVelocity_eq_kappa {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    horizonAngularVelocity M a =
      kerrSpinRatio M a / (outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2)) := by
  have hrh : outerHorizonRadius M a ≠ 0 := (outerHorizonRadius_pos hM a).ne'
  have h2M := two_mul_mass_eq hM ha
  rw [horizonAngularVelocity_apply]
  rw [kerrSpinRatio_apply] at h2M ⊢
  rw [h2M]
  field_simp [hrh]

/-- Cauchy horizon angular velocity `Ω_c = 1 / (r_h κ (1 + κ^2))` when `a ≠ 0` (`L500`). -/
theorem innerAngularVelocity_eq_kappa {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    innerAngularVelocity M a =
      1 / (outerHorizonRadius M a * kerrSpinRatio M a * (1 + kerrSpinRatio M a ^ 2)) := by
  have hrh : outerHorizonRadius M a ≠ 0 := (outerHorizonRadius_pos hM a).ne'
  have hrc := innerHorizonRadius_eq_kappa_sq hM ha
  have h2M := two_mul_mass_eq hM ha
  have hκ : kerrSpinRatio M a ≠ 0 := div_ne_zero ha0 hrh
  rw [innerAngularVelocity_apply, hrc, h2M]
  rw [kerrSpinRatio_apply] at hκ ⊢
  field_simp [hrh, ha0, hκ]

private lemma kerr_subextremal_setup {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    a ^ 2 ≤ M ^ 2 ∧
      0 < outerHorizonRadius M a ∧
      innerHorizonRadius M a = outerHorizonRadius M a * kerrSpinRatio M a ^ 2 ∧
      2 * M = outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2) :=
  ⟨(sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le,
    outerHorizonRadius_pos hM a,
    innerHorizonRadius_eq_kappa_sq hM ha,
    two_mul_mass_eq hM ha⟩

private lemma outerSurfaceGravity_alg {M a rh rc κ Ωh κh : ℝ}
    (hrh : rh ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hκ_eq : a = κ * rh) (hrc_eq : rc = rh * κ ^ 2) (h2M : 2 * M = rh * (1 + κ ^ 2))
    (hsq_h : rh ^ 2 + a ^ 2 = 2 * M * rh)
    (hoh : Ωh = a / (2 * M * rh)) (hkh : κh = (rh - rc) / (2 * (rh ^ 2 + a ^ 2))) :
    κh = 1 / (4 * M) - M * Ωh ^ 2 ∧ κh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)) := by
  have hM_eq : M = rh * (1 + κ ^ 2) / 2 := by linarith [h2M]
  rw [hkh, hoh, hsq_h, hrc_eq, hκ_eq, hM_eq]
  refine ⟨?_, ?_⟩
  · field_simp [hrh, hκ2]; ring
  · field_simp [hrh, hκ2]

/-- Outer surface gravity identities `κ_h = 1/(4M) - M Ω_h^2 = (1 - κ^2)/(2 r_h (1 + κ^2))`
(`L504`). -/
theorem outerSurfaceGravity_eq_kappa {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    outerSurfaceGravity M a =
        1 / (4 * M) - M * horizonAngularVelocity M a ^ 2 ∧
      outerSurfaceGravity M a =
        (1 - kerrSpinRatio M a ^ 2) /
          (2 * outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2)) := by
  obtain ⟨ha2, hrh_pos, hrc_eq, h2M⟩ := kerr_subextremal_setup hM ha
  have hrh : outerHorizonRadius M a ≠ 0 := hrh_pos.ne'
  have hκ_eq : a = kerrSpinRatio M a * outerHorizonRadius M a := by
    rw [kerrSpinRatio_apply]; field_simp [hrh]
  exact outerSurfaceGravity_alg hrh (by positivity) hκ_eq hrc_eq h2M
    (outerHorizonRadius_sq_add_sq ha2) (horizonAngularVelocity_apply M a)
    (outerSurfaceGravity_apply M a)

private lemma innerSurfaceGravity_alg {M a rh rc κ Ωc κc : ℝ}
    (hrh : rh ≠ 0) (hκ_ne : κ ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hκ_eq : a = κ * rh) (hrc_eq : rc = rh * κ ^ 2) (h2M : 2 * M = rh * (1 + κ ^ 2))
    (hsq_c : rc ^ 2 + a ^ 2 = 2 * M * rc)
    (hoc : Ωc = a / (2 * M * rc)) (hkc : κc = (rc - rh) / (2 * (rc ^ 2 + a ^ 2))) :
    κc = 1 / (4 * M) - M * Ωc ^ 2 ∧
      κc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)) := by
  have hM_eq : M = rh * (1 + κ ^ 2) / 2 := by linarith [h2M]
  rw [hkc, hoc, hsq_c, hrc_eq, hκ_eq, hM_eq]
  refine ⟨?_, ?_⟩
  · field_simp [hrh, hκ_ne, hκ2]; ring
  · field_simp [hrh, hκ_ne, hκ2]; ring

/-- Cauchy horizon surface gravity identities
`κ_c = 1/(4M) - M Ω_c^2 = -(1 - κ^2)/(2 r_h κ^2 (1 + κ^2))` for `a ≠ 0` (`L504`). -/
theorem innerSurfaceGravity_eq_kappa {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    innerSurfaceGravity M a = 1 / (4 * M) - M * innerAngularVelocity M a ^ 2 ∧
      innerSurfaceGravity M a =
        -(1 - kerrSpinRatio M a ^ 2) /
          (2 * outerHorizonRadius M a * kerrSpinRatio M a ^ 2 *
            (1 + kerrSpinRatio M a ^ 2)) := by
  obtain ⟨ha2, hrh_pos, hrc_eq, h2M⟩ := kerr_subextremal_setup hM ha
  have hrh : outerHorizonRadius M a ≠ 0 := hrh_pos.ne'
  have hκ_ne : kerrSpinRatio M a ≠ 0 := div_ne_zero ha0 hrh
  have hκ_eq : a = kerrSpinRatio M a * outerHorizonRadius M a := by
    rw [kerrSpinRatio_apply]; field_simp [hrh]
  exact innerSurfaceGravity_alg hrh hκ_ne (by positivity) hκ_eq hrc_eq h2M
    (innerHorizonRadius_sq_add_sq ha2) (innerAngularVelocity_apply M a)
    (innerSurfaceGravity_apply M a)

/-! ### Tortoise Coordinate `r*` and Azimuthal Phase `χ` -/

private lemma one_sub_spinRatio_sq_ne_zero {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    1 - kerrSpinRatio M a ^ 2 ≠ 0 := by
  have hrh : 0 < outerHorizonRadius M a := outerHorizonRadius_pos hM a
  have hM_lt := mass_lt_outerHorizonRadius hM ha
  have hab : |a| < outerHorizonRadius M a := ha.trans hM_lt
  rw [← abs_of_pos hrh] at hab
  have ha_lt : a ^ 2 < outerHorizonRadius M a ^ 2 := sq_lt_sq.mpr hab
  rw [kerrSpinRatio_apply, div_pow]
  have hlt : a ^ 2 / outerHorizonRadius M a ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_ne_zero hrh.ne')).mpr ha_lt
  linarith

private lemma kerr_subextremal_partial_fraction_setup {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) :
    outerHorizonRadius M a ≠ 0 ∧
      kerrSpinRatio M a ≠ 0 ∧
      1 - kerrSpinRatio M a ^ 2 ≠ 0 ∧
      1 + kerrSpinRatio M a ^ 2 ≠ 0 ∧
      a = kerrSpinRatio M a * outerHorizonRadius M a ∧
      innerHorizonRadius M a =
        outerHorizonRadius M a * kerrSpinRatio M a ^ 2 ∧
      kerrHorizonPoly M a r =
        (r - outerHorizonRadius M a) *
          (r - outerHorizonRadius M a * kerrSpinRatio M a ^ 2) := by
  obtain ⟨ha2, hrh_pos, hrc_eq, _⟩ := kerr_subextremal_setup hM ha
  have hrh : outerHorizonRadius M a ≠ 0 := hrh_pos.ne'
  have hκ_ne : kerrSpinRatio M a ≠ 0 := div_ne_zero ha0 hrh
  refine ⟨hrh, hκ_ne, one_sub_spinRatio_sq_ne_zero hM ha, by positivity, ?_, hrc_eq, ?_⟩
  · rw [kerrSpinRatio_apply]; field_simp [hrh]
  · rw [kerrHorizonPoly_eq_mul_roots ha2 r, hrc_eq]

private lemma tortoise_pf_alg {M a r rh κ Δ κh κc : ℝ}
    (hrh : rh ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hrh_ne : r - rh ≠ 0) (hrc_ne' : r - rh * κ ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (ha_eq : a = κ * rh) (h2M : 2 * M = rh * (1 + κ ^ 2))
    (hΔ : Δ = (r - rh) * (r - rh * κ ^ 2))
    (hkh : κh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)))
    (hkc : κc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2))) :
    1 / (2 * κh) + 1 / (2 * κc) = 2 * M ∧
      1 + 2 * M / r + 1 / (2 * κh) * (1 / (r - rh) - 1 / r) +
        1 / (2 * κc) * (1 / (r - rh * κ ^ 2) - 1 / r) = (r ^ 2 + a ^ 2) / Δ := by
  rw [hkh, hkc, hΔ, ha_eq, h2M]
  refine ⟨?_, ?_⟩
  · field_simp [hrh, h1κ, hκ2]; ring
  · field_simp [hrh, h1κ, hκ2, hrh_ne, hrc_ne', hr0]; ring

/-- Partial-fraction equivalence for `(r^2 + a^2) / Δ(r)` matching `eq:tort_r` (`L509`):
`1 + 2 M / r + 1 / (2 κ_h (r - r_h)) + 1 / (2 κ_c (r - r_c)) - (1/(2 κ_h) + 1/(2 κ_c))/r =
(r^2 + a^2)/Δ(r)`, and coefficient identity `1/(2 κ_h) + 1/(2 κ_c) = 2 M` (`L509`, `L1318`). -/
theorem kerrTortoiseCoord_partial_fraction {M a r : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hrh_ne : r - outerHorizonRadius M a ≠ 0)
    (hrc_ne : r - innerHorizonRadius M a ≠ 0) (hr0 : r ≠ 0) :
    1 / (2 * outerSurfaceGravity M a) + 1 / (2 * innerSurfaceGravity M a) = 2 * M ∧
      1 + 2 * M / r + 1 / (2 * outerSurfaceGravity M a) *
            (1 / (r - outerHorizonRadius M a) - 1 / r) +
          1 / (2 * innerSurfaceGravity M a) *
            (1 / (r - innerHorizonRadius M a) - 1 / r) =
        (r ^ 2 + a ^ 2) / kerrHorizonPoly M a r := by
  obtain ⟨hrh, _, h1κ, hκ2, ha_eq, hrc_eq, hΔ⟩ :=
    kerr_subextremal_partial_fraction_setup (r := r) hM ha ha0
  have hrc_ne' : r - outerHorizonRadius M a * kerrSpinRatio M a ^ 2 ≠ 0 := by
    rwa [← hrc_eq]
  simpa only [← hrc_eq] using tortoise_pf_alg hrh h1κ hκ2 hrh_ne hrc_ne' hr0 ha_eq
    (two_mul_mass_eq hM ha) hΔ (outerSurfaceGravity_eq_kappa hM ha).2
    (innerSurfaceGravity_eq_kappa hM ha ha0).2

/-- Paper's shifted tortoise coordinate `r*_{paper}(r)` (`eq:tort_r`, `L509`), differing from
`kerrTortoiseCoord M a r` solely by an additive constant on `r > r_h`. -/
noncomputable def kerrPaperTortoise (M a r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r / outerHorizonRadius M a) +
    1 / (2 * outerSurfaceGravity M a) *
      Real.log (1 - outerHorizonRadius M a / r) +
    1 / (2 * innerSurfaceGravity M a) *
      Real.log (1 - innerHorizonRadius M a / r)

theorem kerrPaperTortoise_def (M a : ℝ) :
    kerrPaperTortoise M a = fun r ↦
      r + 2 * M * Real.log (r / outerHorizonRadius M a) +
        1 / (2 * outerSurfaceGravity M a) *
          Real.log (1 - outerHorizonRadius M a / r) +
        1 / (2 * innerSurfaceGravity M a) *
          Real.log (1 - innerHorizonRadius M a / r) := rfl

@[simp, grind =]
theorem kerrPaperTortoise_apply (M a r : ℝ) :
    kerrPaperTortoise M a r =
      r + 2 * M * Real.log (r / outerHorizonRadius M a) +
        1 / (2 * outerSurfaceGravity M a) *
          Real.log (1 - outerHorizonRadius M a / r) +
        1 / (2 * innerSurfaceGravity M a) *
          Real.log (1 - innerHorizonRadius M a / r) := rfl

/-- On the exterior `r > r_h`, `kerrPaperTortoise M a r` equals `kerrTortoiseCoord M a r`
plus the `r`-independent constant `-2 * M * log r_h`. -/
theorem kerrPaperTortoise_eq_kerrTortoiseCoord_sub {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) :
    kerrPaperTortoise M a r =
      kerrTortoiseCoord M a r - 2 * M * Real.log (outerHorizonRadius M a) := by
  obtain ⟨ha2, hrh_pos, _, _⟩ := kerr_subextremal_setup hM ha
  have hlt : innerHorizonRadius M a < outerHorizonRadius M a :=
    innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hr_pos : 0 < r := hrh_pos.trans hr
  have hrh_sub_pos : 0 < r - outerHorizonRadius M a := sub_pos.mpr hr
  have hrc_sub_pos : 0 < r - innerHorizonRadius M a := sub_pos.mpr (hlt.trans hr)
  have h1h : 1 - outerHorizonRadius M a / r = (r - outerHorizonRadius M a) / r := by
    field_simp [hr_pos.ne']
  have h1c : 1 - innerHorizonRadius M a / r = (r - innerHorizonRadius M a) / r := by
    field_simp [hr_pos.ne']
  have hdiff : outerHorizonRadius M a - innerHorizonRadius M a ≠ 0 :=
    (sub_pos.mpr hlt).ne'
  have hdiff' : innerHorizonRadius M a - outerHorizonRadius M a ≠ 0 :=
    fun h ↦ hdiff (by linarith)
  have hkh_eq : 1 / (2 * outerSurfaceGravity M a) =
      2 * M * outerHorizonRadius M a /
        (outerHorizonRadius M a - innerHorizonRadius M a) := by
    rw [outerSurfaceGravity_apply, outerHorizonRadius_sq_add_sq ha2]
    field_simp [hM.ne', hrh_pos.ne', hdiff]
  have hkc_eq : 1 / (2 * innerSurfaceGravity M a) =
      -(2 * M * innerHorizonRadius M a /
        (outerHorizonRadius M a - innerHorizonRadius M a)) := by
    rw [innerSurfaceGravity_apply, innerHorizonRadius_sq_add_sq ha2]
    have hrc_pos : 0 < innerHorizonRadius M a := by
      rw [innerHorizonRadius_eq_kappa_sq hM ha]
      exact mul_pos hrh_pos (sq_pos_of_ne_zero (div_ne_zero ha0 hrh_pos.ne'))
    field_simp [hM.ne', hrc_pos.ne', hdiff, hdiff']
    ring
  have hsum :
      1 / (2 * outerSurfaceGravity M a) + 1 / (2 * innerSurfaceGravity M a) = 2 * M :=
    (kerrTortoiseCoord_partial_fraction hM ha ha0 hrh_sub_pos.ne' hrc_sub_pos.ne' hr_pos.ne').1
  rw [kerrPaperTortoise_apply, kerrTortoiseCoord_apply, h1h, h1c]
  rw [Real.log_div hr_pos.ne' hrh_pos.ne', Real.log_div hrh_sub_pos.ne' hr_pos.ne',
    Real.log_div hrc_sub_pos.ne' hr_pos.ne']
  have hsub_sum :
      1 / (2 * outerSurfaceGravity M a) *
          (Real.log (r - outerHorizonRadius M a) - Real.log r) +
        1 / (2 * innerSurfaceGravity M a) *
          (Real.log (r - innerHorizonRadius M a) - Real.log r) =
      1 / (2 * outerSurfaceGravity M a) * Real.log (r - outerHorizonRadius M a) +
        1 / (2 * innerSurfaceGravity M a) * Real.log (r - innerHorizonRadius M a) -
        2 * M * Real.log r := by
    linear_combination -Real.log r * hsum
  rw [add_assoc _ (1 / (2 * outerSurfaceGravity M a) * _), hsub_sum, hkh_eq, hkc_eq]
  ring

/-- Derivative `d(kerrPaperTortoise)/dr = (r^2 + a^2) / Δ(r)` on `r > r_h` (`eq:tort_r`, `L509`). -/
theorem hasDerivAt_kerrPaperTortoise {M a r : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hr : outerHorizonRadius M a < r) :
    HasDerivAt (kerrPaperTortoise M a) ((r ^ 2 + a ^ 2) / kerrHorizonPoly M a r) r := by
  have hev : kerrPaperTortoise M a =ᶠ[𝓝 r] fun t ↦
      kerrTortoiseCoord M a t - 2 * M * Real.log (outerHorizonRadius M a) := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact kerrPaperTortoise_eq_kerrTortoiseCoord_sub hM ha ha0 ht
  exact ((hasDerivAt_kerrTortoiseCoord hM ha hr).sub_const _).congr_of_eventuallyEq hev

/-- Tortoise azimuthal angular phase `χ(r)` (`eq:tort_chi`, `L514`). -/
noncomputable def kerrAngularPhase (M a r : ℝ) : ℝ :=
  horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) *
      Real.log (1 - outerHorizonRadius M a / r) +
    innerAngularVelocity M a / (2 * innerSurfaceGravity M a) *
      Real.log (1 - innerHorizonRadius M a / r)

theorem kerrAngularPhase_def (M a : ℝ) :
    kerrAngularPhase M a = fun r ↦
      horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) *
          Real.log (1 - outerHorizonRadius M a / r) +
        innerAngularVelocity M a / (2 * innerSurfaceGravity M a) *
          Real.log (1 - innerHorizonRadius M a / r) := rfl

@[simp, grind =]
theorem kerrAngularPhase_apply (M a r : ℝ) :
    kerrAngularPhase M a r =
      horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) *
          Real.log (1 - outerHorizonRadius M a / r) +
        innerAngularVelocity M a / (2 * innerSurfaceGravity M a) *
          Real.log (1 - innerHorizonRadius M a / r) := rfl

private lemma angular_pf_alg {rh r κ a Δ Ωh Ωc κh κc : ℝ}
    (hrh : rh ≠ 0) (hκ_ne : κ ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hrh_ne : r - rh ≠ 0) (hrc_ne' : r - rh * κ ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (ha_eq : a = κ * rh) (hΔ : Δ = (r - rh) * (r - rh * κ ^ 2))
    (hoh : Ωh = κ / (rh * (1 + κ ^ 2))) (hoc : Ωc = 1 / (rh * κ * (1 + κ ^ 2)))
    (hkh : κh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)))
    (hkc : κc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2))) :
    Ωh / (2 * κh) + Ωc / (2 * κc) = 0 ∧
      Ωh / (2 * κh) * (1 / (r - rh) - 1 / r) +
        Ωc / (2 * κc) * (1 / (r - rh * κ ^ 2) - 1 / r) = a / Δ := by
  rw [hoh, hoc, hkh, hkc, hΔ, ha_eq]
  refine ⟨?_, ?_⟩
  · field_simp [hrh, hκ_ne, h1κ, hκ2]; ring
  · field_simp [hrh, hκ_ne, h1κ, hκ2, hrh_ne, hrc_ne', hr0]
    field_simp [hrc_ne']
    ring

/-- Partial-fraction identity for `dχ/dr = a / Δ(r)` (`eq:tort_chi`, `L514`):
`(Ω_h / (2 κ_h)) / (r - r_h) + (Ω_c / (2 κ_c)) / (r - r_c) - (Ω_h/(2κ_h) + Ω_c/(2κ_c))/r = a / Δ`,
together with `Ω_h / (2 κ_h) + Ω_c / (2 κ_c) = 0`. -/
theorem kerrAngularPhase_partial_fraction {M a r : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hrh_ne : r - outerHorizonRadius M a ≠ 0)
    (hrc_ne : r - innerHorizonRadius M a ≠ 0) (hr0 : r ≠ 0) :
    horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) +
        innerAngularVelocity M a / (2 * innerSurfaceGravity M a) = 0 ∧
      horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) *
          (1 / (r - outerHorizonRadius M a) - 1 / r) +
        innerAngularVelocity M a / (2 * innerSurfaceGravity M a) *
          (1 / (r - innerHorizonRadius M a) - 1 / r) =
        a / kerrHorizonPoly M a r := by
  obtain ⟨hrh, hκ_ne, h1κ, hκ2, ha_eq, hrc_eq, hΔ⟩ :=
    kerr_subextremal_partial_fraction_setup (r := r) hM ha ha0
  have hrc_ne' : r - outerHorizonRadius M a * kerrSpinRatio M a ^ 2 ≠ 0 := by
    rwa [← hrc_eq]
  simpa only [← hrc_eq] using angular_pf_alg hrh hκ_ne h1κ hκ2 hrh_ne hrc_ne' hr0 ha_eq hΔ
    (horizonAngularVelocity_eq_kappa hM ha) (innerAngularVelocity_eq_kappa hM ha ha0)
    (outerSurfaceGravity_eq_kappa hM ha).2 (innerSurfaceGravity_eq_kappa hM ha ha0).2

/-- Derivative identity `dχ/dr = a / Δ(r)` on `r > r_h` (`eq:tort_chi`, `L514`). -/
theorem hasDerivAt_kerrAngularPhase {M a r : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hr : outerHorizonRadius M a < r) :
    HasDerivAt (kerrAngularPhase M a) (a / kerrHorizonPoly M a r) r := by
  have hrh_pos : 0 < outerHorizonRadius M a := outerHorizonRadius_pos hM a
  have hlt : innerHorizonRadius M a < outerHorizonRadius M a :=
    innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hr_pos : 0 < r := hrh_pos.trans hr
  have hrh_sub_ne : r - outerHorizonRadius M a ≠ 0 := (sub_pos.mpr hr).ne'
  have hrc_sub_ne : r - innerHorizonRadius M a ≠ 0 := (sub_pos.mpr (hlt.trans hr)).ne'
  have harg1 : 1 - outerHorizonRadius M a / r ≠ 0 := by
    rw [show 1 - outerHorizonRadius M a / r = (r - outerHorizonRadius M a) / r by
      field_simp [hr_pos.ne']]
    exact div_ne_zero hrh_sub_ne hr_pos.ne'
  have harg2 : 1 - innerHorizonRadius M a / r ≠ 0 := by
    rw [show 1 - innerHorizonRadius M a / r = (r - innerHorizonRadius M a) / r by
      field_simp [hr_pos.ne']]
    exact div_ne_zero hrc_sub_ne hr_pos.ne'
  have hd_arg : ∀ c : ℝ,
      HasDerivAt (fun t : ℝ ↦ 1 - c / t) (c / r ^ 2) r := fun c ↦ by
    have hi : HasDerivAt (fun t : ℝ ↦ c / t) (-c / r ^ 2) r := by
      have hd := (hasDerivAt_const r c).div (hasDerivAt_id r) hr_pos.ne'
      refine hd.congr_deriv ?_
      dsimp only [id]
      field_simp [hr_pos.ne']
      ring
    exact ((hasDerivAt_const r (1 : ℝ)).sub hi).congr_deriv (by ring)
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - outerHorizonRadius M a / t))
      (1 / (r - outerHorizonRadius M a) - 1 / r) r := by
    have hlog := (hd_arg (outerHorizonRadius M a)).log harg1
    refine hlog.congr_deriv ?_
    field_simp [hr_pos.ne', hrh_sub_ne]
    ring
  have hd_log2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - innerHorizonRadius M a / t))
      (1 / (r - innerHorizonRadius M a) - 1 / r) r := by
    have hlog := (hd_arg (innerHorizonRadius M a)).log harg2
    refine hlog.congr_deriv ?_
    field_simp [hr_pos.ne', hrc_sub_ne]
    ring
  have hpf := (kerrAngularPhase_partial_fraction hM ha ha0 hrh_sub_ne hrc_sub_ne hr_pos.ne').2
  have hd_sum := (hd_log1.const_mul
      (horizonAngularVelocity M a / (2 * outerSurfaceGravity M a))).fun_add
    (hd_log2.const_mul (innerAngularVelocity M a / (2 * innerSurfaceGravity M a)))
  rw [kerrAngularPhase_def]
  exact hd_sum.congr_deriv hpf

/-! ### Kerr Boyer–Lindquist Metric, Inverse Metric, and Kinnersley Null Tetrad -/

/-- Kerr metric tensor `g_{μν}` in Boyer–Lindquist coordinates `(t, r, θ, φ)` (`eq:Kerr_BL`,
`L477–L478`). -/
noncomputable def kerrBLMetric (M a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Δ := kerrHorizonPoly M a r
  let sig := kerrRadialSigma a r θ
  let sig0 := kerrSigmaZero a r
  let s2 := Real.sin θ ^ 2
  Matrix.of ![
    ![-(1 - 2 * M * r / sig), 0, 0, -(2 * M * a * r * s2 / sig)],
    ![0, sig / Δ, 0, 0],
    ![0, 0, sig, 0],
    ![-(2 * M * a * r * s2 / sig), 0, 0, s2 * (sig0 + 2 * M * a ^ 2 * r * s2 / sig)]
  ]

theorem kerrBLMetric_def (M a r θ : ℝ) :
    kerrBLMetric M a r θ =
      Matrix.of ![
        ![-(1 - 2 * M * r / kerrRadialSigma a r θ), 0, 0,
          -(2 * M * a * r * Real.sin θ ^ 2 / kerrRadialSigma a r θ)],
        ![0, kerrRadialSigma a r θ / kerrHorizonPoly M a r, 0, 0],
        ![0, 0, kerrRadialSigma a r θ, 0],
        ![-(2 * M * a * r * Real.sin θ ^ 2 / kerrRadialSigma a r θ), 0, 0,
          Real.sin θ ^ 2 * (kerrSigmaZero a r +
            2 * M * a ^ 2 * r * Real.sin θ ^ 2 / kerrRadialSigma a r θ)]
      ] := rfl

@[simp, grind =] theorem kerrBLMetric_00 (M a r θ : ℝ) :
    kerrBLMetric M a r θ 0 0 = -(1 - 2 * M * r / kerrRadialSigma a r θ) := rfl
@[simp, grind =] theorem kerrBLMetric_03 (M a r θ : ℝ) :
    kerrBLMetric M a r θ 0 3 = -(2 * M * a * r * Real.sin θ ^ 2 / kerrRadialSigma a r θ) := rfl
@[simp, grind =] theorem kerrBLMetric_11 (M a r θ : ℝ) :
    kerrBLMetric M a r θ 1 1 = kerrRadialSigma a r θ / kerrHorizonPoly M a r := rfl
@[simp, grind =] theorem kerrBLMetric_22 (M a r θ : ℝ) :
    kerrBLMetric M a r θ 2 2 = kerrRadialSigma a r θ := rfl
@[simp, grind =] theorem kerrBLMetric_30 (M a r θ : ℝ) :
    kerrBLMetric M a r θ 3 0 = -(2 * M * a * r * Real.sin θ ^ 2 / kerrRadialSigma a r θ) := rfl
@[simp, grind =] theorem kerrBLMetric_33 (M a r θ : ℝ) :
    kerrBLMetric M a r θ 3 3 = Real.sin θ ^ 2 * (kerrSigmaZero a r +
      2 * M * a ^ 2 * r * Real.sin θ ^ 2 / kerrRadialSigma a r θ) := rfl

theorem isSymm_kerrBLMetric (M a r θ : ℝ) : (kerrBLMetric M a r θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Kerr inverse metric tensor `g^{μν}` in Boyer–Lindquist coordinates `(t, r, θ, φ)`. -/
noncomputable def kerrBLInvMetric (M a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Δ := kerrHorizonPoly M a r
  let sig := kerrRadialSigma a r θ
  let sig0 := kerrSigmaZero a r
  let s2 := Real.sin θ ^ 2
  Matrix.of ![
    ![-((sig0 ^ 2 / Δ - a ^ 2 * s2) / sig), 0, 0, -(2 * M * a * r / (sig * Δ))],
    ![0, Δ / sig, 0, 0],
    ![0, 0, 1 / sig, 0],
    ![-(2 * M * a * r / (sig * Δ)), 0, 0, (1 / s2 - a ^ 2 / Δ) / sig]
  ]

theorem kerrBLInvMetric_def (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ =
      Matrix.of ![
        ![-((kerrSigmaZero a r ^ 2 / kerrHorizonPoly M a r - a ^ 2 * Real.sin θ ^ 2) /
            kerrRadialSigma a r θ), 0, 0,
          -(2 * M * a * r / (kerrRadialSigma a r θ * kerrHorizonPoly M a r))],
        ![0, kerrHorizonPoly M a r / kerrRadialSigma a r θ, 0, 0],
        ![0, 0, 1 / kerrRadialSigma a r θ, 0],
        ![-(2 * M * a * r / (kerrRadialSigma a r θ * kerrHorizonPoly M a r)), 0, 0,
          (1 / Real.sin θ ^ 2 - a ^ 2 / kerrHorizonPoly M a r) / kerrRadialSigma a r θ]
      ] := rfl

@[simp, grind =] theorem kerrBLInvMetric_00 (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ 0 0 =
      -((kerrSigmaZero a r ^ 2 / kerrHorizonPoly M a r - a ^ 2 * Real.sin θ ^ 2) /
        kerrRadialSigma a r θ) := rfl
@[simp, grind =] theorem kerrBLInvMetric_03 (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ 0 3 =
      -(2 * M * a * r / (kerrRadialSigma a r θ * kerrHorizonPoly M a r)) := rfl
@[simp, grind =] theorem kerrBLInvMetric_11 (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ 1 1 =
      kerrHorizonPoly M a r / kerrRadialSigma a r θ := rfl
@[simp, grind =] theorem kerrBLInvMetric_22 (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ 2 2 = 1 / kerrRadialSigma a r θ := rfl
@[simp, grind =] theorem kerrBLInvMetric_30 (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ 3 0 =
      -(2 * M * a * r / (kerrRadialSigma a r θ * kerrHorizonPoly M a r)) := rfl
@[simp, grind =] theorem kerrBLInvMetric_33 (M a r θ : ℝ) :
    kerrBLInvMetric M a r θ 3 3 =
      (1 / Real.sin θ ^ 2 - a ^ 2 / kerrHorizonPoly M a r) / kerrRadialSigma a r θ := rfl

private lemma kerr_det_alg (M a r θ : ℝ) :
    (kerrRadialSigma a r θ - 2 * M * r) *
        (kerrSigmaZero a r * kerrRadialSigma a r θ + 2 * M * a ^ 2 * r * Real.sin θ ^ 2) +
      (2 * M * a * r * Real.sin θ) ^ 2 =
      kerrRadialSigma a r θ ^ 2 * kerrHorizonPoly M a r := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq θ
  rw [kerrRadialSigma_apply, kerrSigmaZero_apply, kerrHorizonPoly_apply, hcos]
  ring

private lemma det_kerrBLMetric_alg {M a r del sig sig0 c s : ℝ}
    (hΔ : del ≠ 0) (hSig : sig ≠ 0)
    (hΔ_eq : del = r ^ 2 - 2 * M * r + a ^ 2) (hSig_eq : sig = r ^ 2 + a ^ 2 * c ^ 2)
    (hSig0_eq : sig0 = r ^ 2 + a ^ 2) (hcs : c ^ 2 + s ^ 2 = 1) :
    (Matrix.of ![
        ![-(1 - 2 * M * r / sig), 0, 0, -(2 * M * a * r * s ^ 2 / sig)],
        ![0, sig / del, 0, 0],
        ![0, 0, sig, 0],
        ![-(2 * M * a * r * s ^ 2 / sig), 0, 0,
          s ^ 2 * (sig0 + 2 * M * a ^ 2 * r * s ^ 2 / sig)]]).det =
      -(sig ^ 2 * s ^ 2) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, Matrix.of_apply, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp [hΔ, hSig]
  rw [hΔ_eq, hSig_eq, hSig0_eq, hc2]
  ring

/-- Determinant of the Boyer–Lindquist Kerr metric: `det(g) = -Σ^2 sin^2 θ`. -/
theorem det_kerrBLMetric {M a r θ : ℝ} (hΔ : kerrHorizonPoly M a r ≠ 0)
    (hSig : kerrRadialSigma a r θ ≠ 0) :
    (kerrBLMetric M a r θ).det = -(kerrRadialSigma a r θ ^ 2 * Real.sin θ ^ 2) :=
  det_kerrBLMetric_alg hΔ hSig (kerrHorizonPoly_apply M a r)
    (kerrRadialSigma_apply a r θ) (kerrSigmaZero_apply a r) (Real.cos_sq_add_sin_sq θ)

private lemma kerrBLMetric_mul_inv_alg {M a r del sig sig0 c s : ℝ}
    (hΔ : del ≠ 0) (hSig : sig ≠ 0) (hs : s ≠ 0)
    (hΔ_eq : del = r ^ 2 - 2 * M * r + a ^ 2) (hSig_eq : sig = r ^ 2 + a ^ 2 * c ^ 2)
    (hSig0_eq : sig0 = r ^ 2 + a ^ 2) (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.of ![
        ![-(1 - 2 * M * r / sig), 0, 0, -(2 * M * a * r * s ^ 2 / sig)],
        ![0, sig / del, 0, 0],
        ![0, 0, sig, 0],
        ![-(2 * M * a * r * s ^ 2 / sig), 0, 0,
          s ^ 2 * (sig0 + 2 * M * a ^ 2 * r * s ^ 2 / sig)]] *
      Matrix.of ![
        ![-((sig0 ^ 2 / del - a ^ 2 * s ^ 2) / sig), 0, 0, -(2 * M * a * r / (sig * del))],
        ![0, del / sig, 0, 0],
        ![0, 0, 1 / sig, 0],
        ![-(2 * M * a * r / (sig * del)), 0, 0, (1 / s ^ 2 - a ^ 2 / del) / sig]] = 1 := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  · field_simp [hΔ, hSig]; rw [hSig_eq, hSig0_eq, hΔ_eq, hc2]; ring
  · field_simp [hΔ, hSig, hs]; rw [hSig_eq, hΔ_eq, hc2]; ring
  · field_simp [hΔ, hSig]
  · field_simp [hSig]
  · field_simp [hΔ, hSig, hs]; rw [hSig_eq, hSig0_eq, hΔ_eq, hc2]; ring
  · field_simp [hΔ, hSig, hs]; rw [hSig_eq, hSig0_eq, hΔ_eq, hc2]; ring

/-- Exact inverse identity `kerrBLMetric * kerrBLInvMetric = 1` wherever
`Δ ≠ 0, Σ ≠ 0, sin θ ≠ 0`. -/
theorem kerrBLMetric_mul_inv {M a r θ : ℝ} (hΔ : kerrHorizonPoly M a r ≠ 0)
    (hSig : kerrRadialSigma a r θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    kerrBLMetric M a r θ * kerrBLInvMetric M a r θ = 1 :=
  kerrBLMetric_mul_inv_alg hΔ hSig hs (kerrHorizonPoly_apply M a r)
    (kerrRadialSigma_apply a r θ) (kerrSigmaZero_apply a r) (Real.cos_sq_add_sin_sq θ)

/-- Outgoing Kinnersley null vector `ℓ_+^μ` in Boyer–Lindquist coordinates (`eq:Kin_null_tetrad_lk`,
`L537`). -/
noncomputable def kinnersleyLPlus (M a r : ℝ) : Fin 4 → ℝ :=
  ![(r ^ 2 + a ^ 2) / kerrHorizonPoly M a r, 1, 0, a / kerrHorizonPoly M a r]

theorem kinnersleyLPlus_def (M a r : ℝ) :
    kinnersleyLPlus M a r =
      ![(r ^ 2 + a ^ 2) / kerrHorizonPoly M a r, 1, 0, a / kerrHorizonPoly M a r] :=
  rfl

@[simp, grind =] theorem kinnersleyLPlus_0 (M a r : ℝ) :
    kinnersleyLPlus M a r 0 = (r ^ 2 + a ^ 2) / kerrHorizonPoly M a r := rfl
@[simp, grind =] theorem kinnersleyLPlus_1 (M a r : ℝ) : kinnersleyLPlus M a r 1 = 1 := rfl
@[simp, grind =] theorem kinnersleyLPlus_2 (M a r : ℝ) : kinnersleyLPlus M a r 2 = 0 := rfl
@[simp, grind =] theorem kinnersleyLPlus_3 (M a r : ℝ) :
    kinnersleyLPlus M a r 3 = a / kerrHorizonPoly M a r := rfl

/-- Ingoing Kinnersley null vector `ℓ_-^μ` in Boyer–Lindquist coordinates (`eq:Kin_null_tetrad_lk`,
`L537`). -/
noncomputable def kinnersleyLMinus (M a r θ : ℝ) : Fin 4 → ℝ :=
  ![(r ^ 2 + a ^ 2) / (2 * kerrRadialSigma a r θ),
    -kerrHorizonPoly M a r / (2 * kerrRadialSigma a r θ), 0,
    a / (2 * kerrRadialSigma a r θ)]

theorem kinnersleyLMinus_def (M a r θ : ℝ) :
    kinnersleyLMinus M a r θ =
      ![(r ^ 2 + a ^ 2) / (2 * kerrRadialSigma a r θ),
        -kerrHorizonPoly M a r / (2 * kerrRadialSigma a r θ), 0,
        a / (2 * kerrRadialSigma a r θ)] := rfl

@[simp, grind =] theorem kinnersleyLMinus_0 (M a r θ : ℝ) :
    kinnersleyLMinus M a r θ 0 = (r ^ 2 + a ^ 2) / (2 * kerrRadialSigma a r θ) := rfl
@[simp, grind =] theorem kinnersleyLMinus_1 (M a r θ : ℝ) :
    kinnersleyLMinus M a r θ 1 = -kerrHorizonPoly M a r / (2 * kerrRadialSigma a r θ) := rfl
@[simp, grind =] theorem kinnersleyLMinus_2 (M a r θ : ℝ) :
    kinnersleyLMinus M a r θ 2 = 0 := rfl
@[simp, grind =] theorem kinnersleyLMinus_3 (M a r θ : ℝ) :
    kinnersleyLMinus M a r θ 3 = a / (2 * kerrRadialSigma a r θ) := rfl

/-- Complex Kinnersley angular null vector `m^μ` in Boyer–Lindquist coordinates
(`eq:Kin_null_tetrad_m`, `L539`). -/
noncomputable def kinnersleyM (a r θ : ℝ) : Fin 4 → ℂ :=
  let denom : ℂ := Real.sqrt 2 * (r + Complex.I * a * Real.cos θ)
  ![Complex.I * a * Real.sin θ / denom, 0, 1 / denom, Complex.I / (Real.sin θ * denom)]

theorem kinnersleyM_def (a r θ : ℝ) :
    kinnersleyM a r θ =
      ![Complex.I * a * Real.sin θ / (Real.sqrt 2 * (r + Complex.I * a * Real.cos θ)),
        0,
        1 / (Real.sqrt 2 * (r + Complex.I * a * Real.cos θ)),
        Complex.I / (Real.sin θ * (Real.sqrt 2 * (r + Complex.I * a * Real.cos θ)))] := rfl

@[simp, grind =] theorem kinnersleyM_0 (a r θ : ℝ) :
    kinnersleyM a r θ 0 =
      Complex.I * a * Real.sin θ / (Real.sqrt 2 * (r + Complex.I * a * Real.cos θ)) := rfl
@[simp, grind =] theorem kinnersleyM_1 (a r θ : ℝ) : kinnersleyM a r θ 1 = 0 := rfl
@[simp, grind =] theorem kinnersleyM_2 (a r θ : ℝ) :
    kinnersleyM a r θ 2 = 1 / (Real.sqrt 2 * (r + Complex.I * a * Real.cos θ)) := rfl
@[simp, grind =] theorem kinnersleyM_3 (a r θ : ℝ) :
    kinnersleyM a r θ 3 =
      Complex.I / (Real.sin θ * (Real.sqrt 2 * (r + Complex.I * a * Real.cos θ))) := rfl

/-- Complexified Kerr bilinear pairing `g(u, v) = ∑_{μ,ν} g_{μν} u^μ v^ν`. -/
private noncomputable def kerrComplexBilin (M a r θ : ℝ) (u v : Fin 4 → ℂ) : ℂ :=
  u ⬝ᵥ ((kerrBLMetric M a r θ).map Complex.ofRealHom *ᵥ v)

/-- Real Kerr bilinear pairing `g(u, v) = u ⬝ᵥ (kerrBLMetric M a r θ *ᵥ v)`. -/
private noncomputable def kerrRealBilin (M a r θ : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  u ⬝ᵥ (kerrBLMetric M a r θ *ᵥ v)

private lemma kinnersley_complex_setup {M a r θ : ℝ} (hΔ : kerrHorizonPoly M a r ≠ 0)
    (hSig : kerrRadialSigma a r θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    ((r : ℂ) + Complex.I * a * Real.cos θ ≠ 0) ∧
      ((r : ℂ) - Complex.I * a * Real.cos θ ≠ 0) ∧
      (Real.sqrt 2 : ℂ) ≠ 0 ∧
      (kerrHorizonPoly M a r : ℂ) ≠ 0 ∧
      (kerrRadialSigma a r θ : ℂ) ≠ 0 ∧
      (Real.sin θ : ℂ) ≠ 0 ∧
      (Real.sqrt 2 : ℂ) ^ 2 = 2 ∧
      Complex.I ^ 2 = -1 ∧
      (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 ∧
      (kerrRadialSigma a r θ : ℂ) = r ^ 2 + a ^ 2 * (Real.cos θ : ℂ) ^ 2 ∧
      (kerrSigmaZero a r : ℂ) = r ^ 2 + a ^ 2 ∧
      (kerrHorizonPoly M a r : ℂ) = r ^ 2 - 2 * M * r + a ^ 2 := by
  have hSig_prod : (r + Complex.I * a * Real.cos θ) * (r - Complex.I * a * Real.cos θ) =
      (kerrRadialSigma a r θ : ℂ) := by
    rw [kerrRadialSigma_apply]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination -(a * Real.cos θ) ^ 2 * Complex.I_sq
  have hdenom_ne : (r : ℂ) + Complex.I * a * Real.cos θ ≠ 0 := by
    intro h
    have hz : (kerrRadialSigma a r θ : ℂ) = 0 := by rw [← hSig_prod, h, zero_mul]
    exact hSig (Complex.ofReal_eq_zero.mp hz)
  have hdenom_conj_ne : (r : ℂ) - Complex.I * a * Real.cos θ ≠ 0 := by
    intro h
    have hz : (kerrRadialSigma a r θ : ℂ) = 0 := by rw [← hSig_prod, h, mul_zero]
    exact hSig (Complex.ofReal_eq_zero.mp hz)
  refine ⟨hdenom_ne, hdenom_conj_ne,
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos),
    Complex.ofReal_ne_zero.mpr hΔ,
    Complex.ofReal_ne_zero.mpr hSig,
    Complex.ofReal_ne_zero.mpr hs,
    by norm_cast; exact Real.sq_sqrt two_pos.le,
    Complex.I_sq,
    by norm_cast; linear_combination Real.sin_sq_add_cos_sq θ,
    by rw [kerrRadialSigma_apply]; simp [-Complex.ofReal_cos],
    by rw [kerrSigmaZero_apply]; simp,
    by rw [kerrHorizonPoly_apply]; simp⟩

private lemma kinnersleyM_conj_eq (a r θ : ℝ) (i : Fin 4) :
    starRingEnd ℂ (kinnersleyM a r θ i) =
      (![-(Complex.I * a * Real.sin θ / (Real.sqrt 2 * (r - Complex.I * a * Real.cos θ))),
        0, 1 / (Real.sqrt 2 * (r - Complex.I * a * Real.cos θ)),
        -(Complex.I / (Real.sin θ * (Real.sqrt 2 * (r - Complex.I * a * Real.cos θ))))] i) := by
  fin_cases i
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp
  · simp [-Complex.ofReal_cos]; ring
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-- Kinnersley null tetrad orthogonality and normalization relations:
`g(ℓ_+, ℓ_+) = 0`, `g(ℓ_-, ℓ_-) = 0`, `g(ℓ_+, ℓ_-) = -1`,
`g(m, m) = 0`, `g(m, m*) = 1`, and `g(ℓ_±, m) = 0`. -/
theorem kinnersleyTetrad_orthonormal {M a r θ : ℝ} (hΔ : kerrHorizonPoly M a r ≠ 0)
    (hSig : kerrRadialSigma a r θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    let g := fun u v ↦ u ⬝ᵥ (kerrBLMetric M a r θ *ᵥ v)
    let gC := fun u v : Fin 4 → ℂ ↦ u ⬝ᵥ ((kerrBLMetric M a r θ).map Complex.ofRealHom *ᵥ v)
    let lp := kinnersleyLPlus M a r
    let lm := kinnersleyLMinus M a r θ
    let m := kinnersleyM a r θ
    let mBar := fun i ↦ starRingEnd ℂ (m i)
    g lp lp = 0 ∧ g lm lm = 0 ∧ g lp lm = -1 ∧
      gC m m = 0 ∧ gC m mBar = 1 ∧
      gC (fun i ↦ (lp i : ℂ)) m = 0 ∧ gC (fun i ↦ (lm i : ℂ)) m = 0 := by
  intro g gC lp lm m mBar
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq θ
  obtain ⟨hdenom_ne, hdenom_conj_ne, hs2, hΔC, hSigC, hsC, hsq2, hI2, hcosC,
    hk_SigC, hk_Sig0C, _⟩ := kinnersley_complex_setup hΔ hSig hs
  have hm_conj : ∀ i : Fin 4, mBar i =
      (![-(Complex.I * a * Real.sin θ / (Real.sqrt 2 * (r - Complex.I * a * Real.cos θ))),
        0, 1 / (Real.sqrt 2 * (r - Complex.I * a * Real.cos θ)),
        -(Complex.I / (Real.sin θ * (Real.sqrt 2 * (r - Complex.I * a * Real.cos θ))))] i) :=
    kinnersleyM_conj_eq a r θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [g, lp]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrBLMetric_def, Matrix.of_apply,
      kinnersleyLPlus_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hΔ, hSig]
    rw [kerrRadialSigma_apply, kerrSigmaZero_apply, kerrHorizonPoly_apply, hcos]
    ring
  · dsimp only [g, lm]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrBLMetric_def, Matrix.of_apply,
      kinnersleyLMinus_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hΔ, hSig]
    rw [kerrRadialSigma_apply, kerrSigmaZero_apply, kerrHorizonPoly_apply, hcos]
    ring
  · dsimp only [g, lp, lm]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrBLMetric_def, Matrix.of_apply,
      kinnersleyLPlus_def, kinnersleyLMinus_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hΔ, hSig]
    rw [kerrRadialSigma_apply, kerrSigmaZero_apply, kerrHorizonPoly_apply, hcos]
    ring
  · dsimp only [gC, m]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.map_apply,
      kerrBLMetric_def, Matrix.of_apply, kinnersleyM_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Complex.ofRealHom_eq_coe, Complex.ofReal_zero, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hΔC, hSigC, hsC, hs2, hdenom_ne]
    rw [hk_SigC, hk_Sig0C, hcosC]
    ring_nf
    rw [hI2]
    ring
  · dsimp only [gC, m]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.map_apply,
      kerrBLMetric_def, Matrix.of_apply, kinnersleyM_def, hm_conj, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Complex.ofRealHom_eq_coe, Complex.ofReal_zero, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hΔC, hSigC, hsC, hs2, hdenom_ne, hdenom_conj_ne]
    rw [hk_SigC, hk_Sig0C]
    ring_nf
    have hcos4 : (Real.cos θ : ℂ) ^ 4 = (1 - (Real.sin θ : ℂ) ^ 2) ^ 2 := by
      rw [show (Real.cos θ : ℂ) ^ 4 = ((Real.cos θ : ℂ) ^ 2) ^ 2 by ring, hcosC]
    rw [hsq2, hI2]
    repeat rw [hcos4]
    repeat rw [hcosC]
    ring
  · dsimp only [gC, lp, m]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.map_apply,
      kerrBLMetric_def, Matrix.of_apply, kinnersleyLPlus_def, kinnersleyM_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Complex.ofRealHom_eq_coe, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hΔC, hSigC, hsC, hs2, hdenom_ne]
    rw [hk_SigC, hk_Sig0C]
    ring
  · dsimp only [gC, lm, m]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.map_apply,
      kerrBLMetric_def, Matrix.of_apply, kinnersleyLMinus_def, kinnersleyM_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Complex.ofRealHom_eq_coe, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hΔC, hSigC, hsC, hs2, hdenom_ne]
    rw [hk_SigC, hk_Sig0C]
    ring

private lemma kinnersleyM_outer_add {a r θ : ℝ} (hSig : kerrRadialSigma a r θ ≠ 0)
    (hs : Real.sin θ ≠ 0) (μ ν : Fin 4) :
    kinnersleyM a r θ μ * starRingEnd ℂ (kinnersleyM a r θ ν) +
        starRingEnd ℂ (kinnersleyM a r θ μ) * kinnersleyM a r θ ν =
      ((let sig : ℝ := kerrRadialSigma a r θ
        let s : ℝ := Real.sin θ
        (![![a ^ 2 * s ^ 2 / sig, 0, 0, a / sig],
          ![0, 0, 0, 0],
          ![0, 0, 1 / sig, 0],
          ![a / sig, 0, 0, 1 / (s ^ 2 * sig)]] μ ν) : ℝ) : ℂ) := by
  have hSig_prod : ((r : ℂ) + Complex.I * a * Real.cos θ) *
      ((r : ℂ) - Complex.I * a * Real.cos θ) = (kerrRadialSigma a r θ : ℂ) := by
    rw [kerrRadialSigma_apply]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination -(a * (Real.cos θ : ℂ)) ^ 2 * Complex.I_sq
  have hdenom_ne : (r : ℂ) + Complex.I * a * Real.cos θ ≠ 0 := fun h ↦
    hSig (Complex.ofReal_eq_zero.mp (by rw [← hSig_prod, h, zero_mul]))
  have hdenom_conj_ne : (r : ℂ) - Complex.I * a * Real.cos θ ≠ 0 := fun h ↦
    hSig (Complex.ofReal_eq_zero.mp (by rw [← hSig_prod, h, mul_zero]))
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hSigC : (kerrRadialSigma a r θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSig
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt two_pos.le
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [kinnersleyM_conj_eq a r θ μ, kinnersleyM_conj_eq a r θ ν]
  fin_cases μ <;> fin_cases ν <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -kerrRadialSigma_apply,
      kinnersleyM_0, kinnersleyM_1, kinnersleyM_2, kinnersleyM_3]
  · field_simp [hSigC, hdenom_ne, hdenom_conj_ne, hs2]
    rw [← hSig_prod]; ring_nf; rw [hsq2, hI4, Complex.I_sq]; ring
  · field_simp [hdenom_ne, hdenom_conj_ne, hs2]; ring
  · field_simp [hSigC, hsC, hdenom_ne, hdenom_conj_ne, hs2]
    rw [← hSig_prod]; ring_nf; rw [hsq2, hI4, Complex.I_sq]; ring
  · field_simp [hdenom_ne, hdenom_conj_ne, hs2]; ring
  · field_simp [hSigC, hdenom_ne, hdenom_conj_ne, hs2]
    rw [← hSig_prod, hsq2]; ring
  · field_simp [hsC, hdenom_ne, hdenom_conj_ne, hs2]; ring
  · field_simp [hSigC, hsC, hdenom_ne, hdenom_conj_ne, hs2]
    rw [← hSig_prod]; ring_nf; rw [hsq2, hI4, Complex.I_sq]; ring
  · field_simp [hsC, hdenom_ne, hdenom_conj_ne, hs2]; ring
  · field_simp [hSigC, hsC, hdenom_ne, hdenom_conj_ne, hs2]
    rw [← hSig_prod]; ring_nf; rw [hsq2, hI4, Complex.I_sq]; ring

private lemma kerrBLInvMetric_tetrad_alg {M a r del sig sig0 c s : ℝ}
    (hΔ : del ≠ 0) (hSig : sig ≠ 0) (hs : s ≠ 0)
    (hΔ_eq : del = r ^ 2 - 2 * M * r + a ^ 2) (_hSig_eq : sig = r ^ 2 + a ^ 2 * c ^ 2)
    (hSig0_eq : sig0 = r ^ 2 + a ^ 2) (_hcs : c ^ 2 + s ^ 2 = 1) (μ ν : Fin 4) :
    (Matrix.of ![
        ![-((sig0 ^ 2 / del - a ^ 2 * s ^ 2) / sig), 0, 0, -(2 * M * a * r / (sig * del))],
        ![0, del / sig, 0, 0],
        ![0, 0, 1 / sig, 0],
        ![-(2 * M * a * r / (sig * del)), 0, 0, (1 / s ^ 2 - a ^ 2 / del) / sig]] μ ν) =
      -((![(r ^ 2 + a ^ 2) / del, 1, 0, a / del] μ) *
          (![(r ^ 2 + a ^ 2) / (2 * sig), -del / (2 * sig), 0, a / (2 * sig)] ν) +
        (![(r ^ 2 + a ^ 2) / (2 * sig), -del / (2 * sig), 0, a / (2 * sig)] μ) *
          (![(r ^ 2 + a ^ 2) / del, 1, 0, a / del] ν)) +
        (![![a ^ 2 * s ^ 2 / sig, 0, 0, a / sig],
          ![0, 0, 0, 0],
          ![0, 0, 1 / sig, 0],
          ![a / sig, 0, 0, 1 / (s ^ 2 * sig)]] μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp
  · field_simp [hΔ, hSig]; rw [hSig0_eq]; ring
  · field_simp [hΔ, hSig]; ring
  · field_simp [hΔ, hSig]; rw [hΔ_eq]; ring
  · field_simp [hΔ, hSig]; ring
  · field_simp [hΔ, hSig]; ring
  · field_simp [hΔ, hSig]; ring
  · field_simp [hΔ, hSig]; rw [hΔ_eq]; ring
  · field_simp [hΔ, hSig]; ring
  · field_simp [hΔ, hSig, hs]; ring

/-- Tetrad completeness identity reconstructing `g^{μν}` from the Kinnersley null tetrad:
`g^{μν} = - (ℓ_+^μ ℓ_-^ν + ℓ_-^μ ℓ_+^ν) + (m^μ m*^ν + m*^μ m^ν)` (`L1254`). -/
theorem kerrBLInvMetric_eq_tetrad {M a r θ : ℝ} (hΔ : kerrHorizonPoly M a r ≠ 0)
    (hSig : kerrRadialSigma a r θ ≠ 0) (hs : Real.sin θ ≠ 0) (μ ν : Fin 4) :
    (kerrBLInvMetric M a r θ μ ν : ℂ) =
      -(kinnersleyLPlus M a r μ * kinnersleyLMinus M a r θ ν +
          kinnersleyLMinus M a r θ μ * kinnersleyLPlus M a r ν) +
        (kinnersleyM a r θ μ * starRingEnd ℂ (kinnersleyM a r θ ν) +
          starRingEnd ℂ (kinnersleyM a r θ μ) * kinnersleyM a r θ ν) := by
  rw [kinnersleyM_outer_add hSig hs μ ν]
  norm_cast
  exact kerrBLInvMetric_tetrad_alg hΔ hSig hs (kerrHorizonPoly_apply M a r)
    (kerrRadialSigma_apply a r θ) (kerrSigmaZero_apply a r) (Real.cos_sq_add_sin_sq θ) μ ν

/-- Intended-domain non-vacuity witness on a genuinely rotating sub-extremal Kerr black hole
`M = 5, a = 3` (`r_h = 9, r_c = 1, κ = 1/3`) at exterior point `r = 10, θ = π/4`. -/
theorem kerrGeometry_nonvacuity_witness :
    let M : ℝ := 5
    let a : ℝ := 3
    let r : ℝ := 10
    let θ : ℝ := Real.pi / 4
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧
      outerHorizonRadius M a = 9 ∧
      innerHorizonRadius M a = 1 ∧
      kerrSpinRatio M a = 1 / 3 ∧
      horizonAngularVelocity M a = 1 / 30 ∧
      innerAngularVelocity M a = 3 / 10 ∧
      outerSurfaceGravity M a = 2 / 45 ∧
      innerSurfaceGravity M a = -2 / 5 ∧
      outerHorizonRadius M a < r ∧
      kerrBLMetric M a r θ * kerrBLInvMetric M a r θ = 1 := by
  intro M a r θ
  have hsq : Real.sqrt (5 ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrh : outerHorizonRadius M a = 9 := by
    rw [outerHorizonRadius_apply]; dsimp only [M, a]; rw [hsq]; norm_num
  have hrc : innerHorizonRadius M a = 1 := by
    rw [innerHorizonRadius_apply]; dsimp only [M, a]; rw [hsq]; norm_num
  have hκ : kerrSpinRatio M a = 1 / 3 := by
    rw [kerrSpinRatio_apply, hrh]; dsimp only [a]; norm_num
  have hoh : horizonAngularVelocity M a = 1 / 30 := by
    rw [horizonAngularVelocity_apply, hrh]; dsimp only [M, a]; norm_num
  have hoc : innerAngularVelocity M a = 3 / 10 := by
    rw [innerAngularVelocity_apply, hrc]; dsimp only [M, a]; norm_num
  have hkh : outerSurfaceGravity M a = 2 / 45 := by
    rw [outerSurfaceGravity_apply, hrh, hrc]; dsimp only [a]; norm_num
  have hkc : innerSurfaceGravity M a = -2 / 5 := by
    rw [innerSurfaceGravity_apply, hrc, hrh]; dsimp only [a]; norm_num
  have hΔ : kerrHorizonPoly M a r ≠ 0 := by
    rw [kerrHorizonPoly_apply]; dsimp only [M, a, r]; norm_num
  have hSig : kerrRadialSigma a r θ ≠ 0 := by
    rw [kerrRadialSigma_apply]; dsimp only [a, r, θ]; positivity
  have hs : Real.sin θ ≠ 0 := by
    dsimp only [θ]; rw [Real.sin_pi_div_four]; positivity
  refine ⟨by norm_num, by norm_num, by norm_num, hrh, hrc, hκ, hoh, hoc, hkh, hkc,
    by rw [hrh]; dsimp only [r]; norm_num, kerrBLMetric_mul_inv hΔ hSig hs⟩

end Papers.arxiv_2411_19740
