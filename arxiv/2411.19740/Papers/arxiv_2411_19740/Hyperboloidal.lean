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
public import Papers.arxiv_2411_19740.ConfluentHeun
public import Papers.arxiv_2411_19740.KerrGeometry
public import Papers.arxiv_2411_19740.KerrTeukolsky
public import Papers.arxiv_2411_19740.TeukolskyTables
public import Papers.arxiv_2411_19740.HeunSlices

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Hyperboloidal Minimal Gauge and Complex Möbius Radial ODE Bridge

Formalization of Section 5.1 (`HypHeunC.tex` `L1233–L1341`) of Minucci and Panosso Macedo
(2024, `arXiv:2411.19740v1`):
- Minimal-gauge coordinate compactification `ρ(σ) = ρ₀ + ρ₁ σ`, `r(σ) = λ ρ(σ)/σ`,
  conformal factor `Ω`, tetrad boost `ζ`, tortoise and azimuthal log cancellations (`L1300–L1329`),
  and height function `H(σ)`.
- General complex Möbius ODE equivalence `mobius_log_ode_equiv`, real/complex Teukolsky bridge
  `real_to_complex_radial_zero`, and holomorphic power-product factor derivative
  `hasDerivAt_power_prod_factor`.
- See `RadialFixing.lean` (Sec. 5.1.1) and `CauchyFixing.lean` (Sec. 5.1.2 & Sec. 5.2).

## Formalization Notes
* `eq:TeukFunc_BL_HypRadial` (`L1269`) combined with `L1276` gives `Ω⁻¹ Δ^s e^{-iω H + imχ̄}`,
  disagreeing with `eq:HyperRadialtransf` (`L1281–L1282`) `Z̄ = Ω Δ^{-s} e^{-iωλ H + imχ̄}`:
  disproved by `l1269_l1282_inverse_normalization_counterexample`.
-/

public section
open Filter Set Matrix
open scoped Topology
namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma fin4_ext {f g : Fin 4 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by ext i; fin_cases i <;> assumption

private lemma kerr_real_rates {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    0 < rh ∧ κ ≠ 0 ∧ 0 < 1 - κ ^ 2 ∧ 0 < 1 + κ ^ 2 ∧ a = κ * rh ∧ 2 * M = rh * (1 + κ ^ 2) ∧
      innerHorizonRadius M a = rh * κ ^ 2 ∧
      innerAngularVelocity M a = 1 / (rh * κ * (1 + κ ^ 2)) ∧
      horizonAngularVelocity M a = κ / (rh * (1 + κ ^ 2)) ∧
      innerSurfaceGravity M a = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)) ∧
      outerSurfaceGravity M a = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)) := by
  intro rh κ; have hrh := outerHorizonRadius_pos hM a
  have hlt := ha.trans (mass_lt_outerHorizonRadius hM ha); rw [← abs_of_pos hrh] at hlt
  have hκ2 : κ ^ 2 < 1 := by
    rw [show κ = a / rh from rfl, div_pow]
    exact (div_lt_one (sq_pos_of_ne_zero hrh.ne')).mpr (sq_lt_sq.mpr hlt)
  exact ⟨hrh, div_ne_zero ha0 hrh.ne', sub_pos.mpr hκ2, by positivity,
    by rw [show κ = a / rh from rfl, div_mul_cancel₀ _ hrh.ne'], two_mul_mass_eq hM ha,
    innerHorizonRadius_eq_kappa_sq hM ha, innerAngularVelocity_eq_kappa hM ha ha0,
    horizonAngularVelocity_eq_kappa hM ha, (innerSurfaceGravity_eq_kappa hM ha ha0).2,
    (outerSurfaceGravity_eq_kappa hM ha).2⟩

private lemma kerr_sum_rates {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    (1 / (2 * outerSurfaceGravity M a) + 1 / (2 * innerSurfaceGravity M a) = 2 * M) ∧
      (horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) +
        innerAngularVelocity M a / (2 * innerSurfaceGravity M a) = 0) := by
  obtain ⟨hrh, hκ, h1κ, hκ2, _, h2M, _, hoc, hoh, hkc, hkh⟩ := kerr_real_rates hM ha ha0
  exact ⟨by rw [h2M, hkh, hkc]; field_simp [hrh.ne', hκ, h1κ.ne', hκ2.ne']; ring,
    by rw [hoh, hoc, hkh, hkc]; field_simp [hrh.ne', hκ, h1κ.ne', hκ2.ne']; ring⟩

private lemma kerr_sum_rates_complex {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    (1 / (2 * (outerSurfaceGravity M a : ℂ)) +
      1 / (2 * (innerSurfaceGravity M a : ℂ)) = 2 * M) ∧
    ((horizonAngularVelocity M a : ℂ) / (2 * outerSurfaceGravity M a) +
      (innerAngularVelocity M a : ℂ) / (2 * innerSurfaceGravity M a) = 0) := by
  obtain ⟨h1, h2⟩ := kerr_sum_rates hM ha ha0
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma cpow_cexp_log {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    (x : ℂ) ^ μ = Complex.exp (μ * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

private lemma kerrRadialSigma_pos_of_nz {a r θ : ℝ} (hr : r ≠ 0) : 0 < kerrRadialSigma a r θ := by
  rw [kerrRadialSigma_apply]; positivity

private lemma witness_hyp_setup :
    0 < (5 : ℝ) ∧ |(3 : ℝ)| < 5 ∧ (3 : ℝ) ≠ 0 ∧ outerHorizonRadius 5 3 = 9 ∧
      innerHorizonRadius 5 3 = 1 ∧ kerrSpinRatio 5 3 = 1 / 3 ∧
      horizonAngularVelocity 5 3 = 1 / 30 ∧ innerAngularVelocity 5 3 = 3 / 10 ∧
      outerSurfaceGravity 5 3 = 2 / 45 ∧ innerSurfaceGravity 5 3 = -2 / 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩ := kerrGeometry_nonvacuity_witness
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ### 1. Minimal Gauge Coordinate Transformation, Tortoise/Phase Cancellation, and Errata -/

/-- Minimal-gauge constant radial parameter `ρ₀ = r_h / λ - ρ₁` (`eq:rho`, `L1290`). -/
noncomputable def hypRhoZero (ρ₁ M a lam : ℝ) : ℝ := outerHorizonRadius M a / lam - ρ₁
/-- Minimal-gauge radial profile `ρ(σ) = ρ₀ + ρ₁ σ` (`eq:rho`, `L1290`). -/
noncomputable def hypRho (ρ₁ M a lam σ : ℝ) : ℝ := hypRhoZero ρ₁ M a lam + ρ₁ * σ
/-- Hyperboloidal compactified radius `r(σ) = λ ρ(σ) / σ` (`eq:Coords_Hyp`, `L1239`). -/
noncomputable def hypR (ρ₁ M a lam σ : ℝ) : ℝ := lam * hypRho ρ₁ M a lam σ / σ
/-- Inverse radial coordinate `σ(r) = (r_h - λ ρ₁) / (r - λ ρ₁)` for `ρ₀ ≠ 0`. -/
noncomputable def hypSigmaOfR (ρ₁ M a lam r : ℝ) : ℝ :=
  (outerHorizonRadius M a - lam * ρ₁) / (r - lam * ρ₁)
/-- Cauchy horizon coordinate `σ_c = (1 - λ ρ₁ / r_h) / (κ^2 - λ ρ₁ / r_h)` (`L1294`). -/
noncomputable def hypSigmaC (ρ₁ M a lam : ℝ) : ℝ :=
  (1 - lam * ρ₁ / outerHorizonRadius M a) /
    (kerrSpinRatio M a ^ 2 - lam * ρ₁ / outerHorizonRadius M a)
/-- Curvature-singularity coordinate `σ_sing = 1 - r_h / (λ ρ₁)` (`L1294`). -/
noncomputable def hypSigmaSing (ρ₁ M a lam : ℝ) : ℝ :=
  1 - outerHorizonRadius M a / (lam * ρ₁)
/-- Hyperboloidal conformal factor `Ω(σ) = σ / λ` (`eq:ConfFact`, `L1250`). -/
noncomputable def hypOmegaConf (σ lam : ℝ) : ℝ := σ / lam
/-- Hyperboloidal conformal tetrad boost `ζ = Ω Δ / λ` (`eq:boost_hyp`, `L1262`). -/
noncomputable def hypBoostZeta (M a σ lam r : ℝ) : ℝ :=
  hypOmegaConf σ lam * kerrHorizonPoly M a r / lam
/-- Minimal-gauge infinity term `x_∞(σ) = ρ₀ / σ - (2 M / λ) ln σ` (`eq:x_terms`, `L1305`). -/
noncomputable def hypXInfty (ρ₁ M a lam σ : ℝ) : ℝ :=
  hypRhoZero ρ₁ M a lam / σ - 2 * M / lam * Real.log σ
/-- Minimal-gauge event-horizon term `x_h(σ) = ln(1 - σ) / (2 λ κ_h)` (`eq:x_terms`, `L1306`). -/
noncomputable def hypXH (M a lam σ : ℝ) : ℝ :=
  1 / (2 * lam * outerSurfaceGravity M a) * Real.log (1 - σ)
/-- Minimal-gauge Cauchy-horizon term `x_c(σ)` (`eq:x_terms`, `L1306`). -/
noncomputable def hypXC (ρ₁ M a lam σ : ℝ) : ℝ :=
  1 / (2 * lam * innerSurfaceGravity M a) * Real.log (1 - σ / hypSigmaC ρ₁ M a lam)
/-- Minimal-gauge constant offset `x_const` (`L1318`). -/
noncomputable def hypXConst (ρ₁ M a lam : ℝ) : ℝ :=
  ρ₁ + (1 / (2 * lam * outerSurfaceGravity M a) +
    1 / (2 * lam * innerSurfaceGravity M a)) *
    Real.log (1 - lam * ρ₁ / outerHorizonRadius M a)
/-- Minimal-gauge dimensionless tortoise coordinate `x(σ)` (`eq:x`, `L1300`). -/
noncomputable def hypXTotal (ρ₁ M a lam σ : ℝ) : ℝ :=
  hypXInfty ρ₁ M a lam σ + hypXH M a lam σ + hypXC ρ₁ M a lam σ + hypXConst ρ₁ M a lam
/-- Minimal-gauge azimuthal phase `χ̄(σ)` (`L1322`). -/
noncomputable def hypChiBar (ρ₁ M a lam σ : ℝ) : ℝ :=
  horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) * Real.log (1 - σ) +
    innerAngularVelocity M a / (2 * innerSurfaceGravity M a) *
      Real.log (1 - σ / hypSigmaC ρ₁ M a lam)
/-- Minimal-gauge height function `H(σ) = -x_∞ + x_h + x_c` (`eq:Height_MinGauge`, `L1328`). -/
noncomputable def hypHeightMinGauge (ρ₁ M a lam σ : ℝ) : ℝ :=
  -hypXInfty ρ₁ M a lam σ + hypXH M a lam σ + hypXC ρ₁ M a lam σ
/-- Hyperboloidal radial mapping factor `Z̄(σ) = Ω Δ^{-s} e^{-iωλH} e^{imχ̄}` (`L1282`). -/
noncomputable def hypZBar (ρ₁ M a lam s m : ℝ) (ω : ℂ) (σ : ℝ) : ℂ :=
  ((hypOmegaConf σ lam : ℝ) : ℂ) *
    ((kerrHorizonPoly M a (hypR ρ₁ M a lam σ) : ℝ) : ℂ) ^ (-s : ℂ) *
    Complex.exp (-Complex.I * ω * lam * hypHeightMinGauge ρ₁ M a lam σ) *
    Complex.exp (Complex.I * m * hypChiBar ρ₁ M a lam σ)

@[simp, grind =] theorem hypRhoZero_apply (ρ₁ M a lam : ℝ) :
    hypRhoZero ρ₁ M a lam = outerHorizonRadius M a / lam - ρ₁ := by
  unfold hypRhoZero; rfl
@[simp, grind =] theorem hypRho_apply (ρ₁ M a lam σ : ℝ) :
    hypRho ρ₁ M a lam σ = hypRhoZero ρ₁ M a lam + ρ₁ * σ := by unfold hypRho; rfl
@[simp, grind =] theorem hypR_apply (ρ₁ M a lam σ : ℝ) :
    hypR ρ₁ M a lam σ = lam * hypRho ρ₁ M a lam σ / σ := by unfold hypR; rfl
@[simp, grind =] theorem hypSigmaOfR_apply (ρ₁ M a lam r : ℝ) :
    hypSigmaOfR ρ₁ M a lam r = (outerHorizonRadius M a - lam * ρ₁) / (r - lam * ρ₁) := by
  unfold hypSigmaOfR; rfl
@[simp, grind =] theorem hypSigmaC_apply (ρ₁ M a lam : ℝ) :
    hypSigmaC ρ₁ M a lam = (1 - lam * ρ₁ / outerHorizonRadius M a) /
      (kerrSpinRatio M a ^ 2 - lam * ρ₁ / outerHorizonRadius M a) := by
  unfold hypSigmaC; rfl
@[simp, grind =] theorem hypSigmaSing_apply (ρ₁ M a lam : ℝ) :
    hypSigmaSing ρ₁ M a lam = 1 - outerHorizonRadius M a / (lam * ρ₁) := by
  unfold hypSigmaSing; rfl
@[simp, grind =] theorem hypOmegaConf_apply (σ lam : ℝ) : hypOmegaConf σ lam = σ / lam := by
  unfold hypOmegaConf; rfl
@[simp, grind =] theorem hypBoostZeta_apply (M a σ lam r : ℝ) :
    hypBoostZeta M a σ lam r = hypOmegaConf σ lam * kerrHorizonPoly M a r / lam := by
  unfold hypBoostZeta; rfl
@[simp, grind =] theorem hypXInfty_apply (ρ₁ M a lam σ : ℝ) :
    hypXInfty ρ₁ M a lam σ = hypRhoZero ρ₁ M a lam / σ - 2 * M / lam * Real.log σ := by
  unfold hypXInfty; rfl
@[simp, grind =] theorem hypXH_apply (M a lam σ : ℝ) :
    hypXH M a lam σ = 1 / (2 * lam * outerSurfaceGravity M a) * Real.log (1 - σ) := by
  unfold hypXH; rfl
@[simp, grind =] theorem hypXC_apply (ρ₁ M a lam σ : ℝ) :
    hypXC ρ₁ M a lam σ = 1 / (2 * lam * innerSurfaceGravity M a) *
      Real.log (1 - σ / hypSigmaC ρ₁ M a lam) := by unfold hypXC; rfl
@[simp, grind =] theorem hypXConst_apply (ρ₁ M a lam : ℝ) :
    hypXConst ρ₁ M a lam = ρ₁ + (1 / (2 * lam * outerSurfaceGravity M a) +
      1 / (2 * lam * innerSurfaceGravity M a)) *
      Real.log (1 - lam * ρ₁ / outerHorizonRadius M a) := by unfold hypXConst; rfl
@[simp, grind =] theorem hypXTotal_apply (ρ₁ M a lam σ : ℝ) :
    hypXTotal ρ₁ M a lam σ = hypXInfty ρ₁ M a lam σ + hypXH M a lam σ +
      hypXC ρ₁ M a lam σ + hypXConst ρ₁ M a lam := by unfold hypXTotal; rfl
@[simp, grind =] theorem hypChiBar_apply (ρ₁ M a lam σ : ℝ) :
    hypChiBar ρ₁ M a lam σ = horizonAngularVelocity M a /
      (2 * outerSurfaceGravity M a) * Real.log (1 - σ) + innerAngularVelocity M a /
      (2 * innerSurfaceGravity M a) * Real.log (1 - σ / hypSigmaC ρ₁ M a lam) := by
  unfold hypChiBar; rfl
@[simp, grind =] theorem hypHeightMinGauge_apply (ρ₁ M a lam σ : ℝ) :
    hypHeightMinGauge ρ₁ M a lam σ = -hypXInfty ρ₁ M a lam σ + hypXH M a lam σ +
      hypXC ρ₁ M a lam σ := by unfold hypHeightMinGauge; rfl
@[simp, grind =] theorem hypZBar_apply (ρ₁ M a lam s m : ℝ) (ω : ℂ) (σ : ℝ) :
    hypZBar ρ₁ M a lam s m ω σ = ((hypOmegaConf σ lam : ℝ) : ℂ) *
      ((kerrHorizonPoly M a (hypR ρ₁ M a lam σ) : ℝ) : ℂ) ^ (-s : ℂ) *
      Complex.exp (-Complex.I * ω * lam * hypHeightMinGauge ρ₁ M a lam σ) *
      Complex.exp (Complex.I * m * hypChiBar ρ₁ M a lam σ) := by unfold hypZBar; rfl

/-- Minimal-gauge surface mappings `r(1) = r_h`, `r(σ_c) = r_c`, `r(σ_sing) = 0`, inverse
`hypSigmaOfR`, and radial derivative `r'(σ) = -λ ρ₀ / σ^2` (`L1292–L1294`). -/
theorem hypR_identities {ρ₁ M a lam : ℝ} (hM : 0 < M) (ha : |a| < M) (hlam : lam ≠ 0) :
    let rh := outerHorizonRadius M a
    hypR ρ₁ M a lam 1 = rh ∧
      (1 - lam * ρ₁ / rh ≠ 0 → kerrSpinRatio M a ^ 2 - lam * ρ₁ / rh ≠ 0 →
        hypR ρ₁ M a lam (hypSigmaC ρ₁ M a lam) = innerHorizonRadius M a) ∧
      (ρ₁ ≠ 0 → lam * ρ₁ - rh ≠ 0 → hypR ρ₁ M a lam (hypSigmaSing ρ₁ M a lam) = 0) ∧
      (∀ σ ≠ 0, HasDerivAt (hypR ρ₁ M a lam) (-lam * hypRhoZero ρ₁ M a lam / σ ^ 2) σ) ∧
      (∀ r, r - lam * ρ₁ ≠ 0 → rh - lam * ρ₁ ≠ 0 →
        hypR ρ₁ M a lam (hypSigmaOfR ρ₁ M a lam r) = r) ∧
      (∀ σ ≠ 0, hypRhoZero ρ₁ M a lam ≠ 0 →
        hypSigmaOfR ρ₁ M a lam (hypR ρ₁ M a lam σ) = σ) := by
  intro rh; have hrh := (outerHorizonRadius_pos hM a).ne'
  have hrc := innerHorizonRadius_eq_kappa_sq hM ha
  refine ⟨?_, fun h1 h2 ↦ ?_, fun hρ hdiff ↦ ?_, fun σ hσ ↦ ?_, fun r hr hrh' ↦ ?_,
    fun σ hσ hρ0 ↦ ?_⟩
  · rw [hypR_apply, hypRho_apply, hypRhoZero_apply]; dsimp only [rh]; field_simp [hlam]; ring
  · have hsc : hypSigmaC ρ₁ M a lam ≠ 0 := div_ne_zero h1 h2
    have h1' : outerHorizonRadius M a - lam * ρ₁ ≠ 0 := fun h ↦ h1 (by
      dsimp only [rh]; rw [show 1 - lam * ρ₁ / outerHorizonRadius M a =
        (outerHorizonRadius M a - lam * ρ₁) / outerHorizonRadius M a by
        field_simp [hrh], h, zero_div])
    have h2' : outerHorizonRadius M a * kerrSpinRatio M a ^ 2 - lam * ρ₁ ≠ 0 := fun h ↦
      h2 (by
        dsimp only [rh]; rw [show kerrSpinRatio M a ^ 2 - lam * ρ₁ /
          outerHorizonRadius M a = (outerHorizonRadius M a * kerrSpinRatio M a ^ 2 -
          lam * ρ₁) / outerHorizonRadius M a by field_simp [hrh], h, zero_div])
    rw [hypR_apply, hypRho_apply, hypRhoZero_apply, hypSigmaC_apply, hrc]
    field_simp [hlam, hrh, h1', h2', hsc]; ring
  · have hss : hypSigmaSing ρ₁ M a lam ≠ 0 := by
      rw [hypSigmaSing_apply, show 1 - rh / (lam * ρ₁) = (lam * ρ₁ - rh) / (lam * ρ₁) by
        field_simp [hlam, hρ]]
      exact div_ne_zero hdiff (mul_ne_zero hlam hρ)
    rw [hypR_apply, hypRho_apply, hypRhoZero_apply, hypSigmaSing_apply]
    field_simp [hlam, hρ, hss, hdiff]; ring
  · have hev : hypR ρ₁ M a lam =ᶠ[𝓝 σ] fun t ↦ lam * hypRhoZero ρ₁ M a lam / t + lam * ρ₁ :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hσ) fun t ht ↦ by
        rw [hypR_apply, hypRho_apply, mul_add, add_div, ← mul_assoc lam ρ₁ t,
          mul_div_cancel_right₀ _ ht]
    have hd := (hasDerivAt_const σ (lam * hypRhoZero ρ₁ M a lam)).div (hasDerivAt_id' σ) hσ
    exact ((hd.add_const (lam * ρ₁)).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · have hsc : hypSigmaOfR ρ₁ M a lam r ≠ 0 := div_ne_zero hrh' hr
    dsimp only [rh] at hrh'
    rw [hypR_apply, hypRho_apply, hypRhoZero_apply, hypSigmaOfR_apply]
    field_simp [hlam, hr, hrh', hsc]; ring
  · rw [hypRhoZero_apply] at hρ0
    have hden' : outerHorizonRadius M a - lam * ρ₁ ≠ 0 := fun h ↦ hρ0 (by
      rw [show outerHorizonRadius M a / lam - ρ₁ =
        (outerHorizonRadius M a - lam * ρ₁) / lam by field_simp [hlam], h, zero_div])
    have hden : hypR ρ₁ M a lam σ - lam * ρ₁ ≠ 0 := by
      rw [hypR_apply, hypRho_apply, hypRhoZero_apply,
        show lam * (outerHorizonRadius M a / lam - ρ₁ + ρ₁ * σ) / σ - lam * ρ₁ =
          (outerHorizonRadius M a - lam * ρ₁) / σ by field_simp [hlam, hσ]; ring]
      exact div_ne_zero hden' hσ
    rw [hypSigmaOfR_apply, hypR_apply, hypRho_apply, hypRhoZero_apply]
    field_simp [hlam, hσ, hden, hden']
    ring

/-- Log cancellations in the minimal gauge (`eq:x`, `eq:r* infty`–`eq:r* c`, `L1300–L1322`):
`r*(r(σ))/λ = x_∞ + x_h + x_c + x_const` and `χ(r(σ)) = χ̄(σ)` when `0 < σ < 1`,
`0 < 1 - λ ρ₁ / r_h`, and `0 < 1 - σ / σ_c`. -/
theorem minimalGauge_tortoise_and_phase_eq {ρ₁ M a lam σ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hlam : 0 < lam) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hV : 0 < 1 - lam * ρ₁ / outerHorizonRadius M a)
    (hSC : 0 < 1 - σ / hypSigmaC ρ₁ M a lam) (hσc_ne : hypSigmaC ρ₁ M a lam ≠ 0) :
    let r := hypR ρ₁ M a lam σ
    kerrPaperTortoise M a r / lam = hypXTotal ρ₁ M a lam σ ∧
      kerrAngularPhase M a r = hypChiBar ρ₁ M a lam σ := by
  intro r; let rh := outerHorizonRadius M a
  obtain ⟨hrh, _, _, _, _, _, hrc_eq, _, _, _, _⟩ := kerr_real_rates hM ha ha0
  obtain ⟨hsum_κ, hsum_Ω⟩ := kerr_sum_rates hM ha ha0
  let V := 1 - lam * ρ₁ / rh; let U := 1 - lam * ρ₁ / rh * (1 - σ)
  have hU_eq : U = σ + (1 - σ) * V := by dsimp [U, V]; ring
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hU : 0 < U := by rw [hU_eq]; positivity
  have hV' : outerHorizonRadius M a - lam * ρ₁ ≠ 0 := fun h ↦ hV.ne' (by
    rw [show 1 - lam * ρ₁ / outerHorizonRadius M a =
      (outerHorizonRadius M a - lam * ρ₁) / outerHorizonRadius M a by
      field_simp [hrh.ne'], h, zero_div])
  have hκ2_den : kerrSpinRatio M a ^ 2 - lam * ρ₁ / rh ≠ 0 := fun h ↦
    hσc_ne (by rw [hypSigmaC_apply, h, div_zero])
  have hU' : rh + σ * lam * ρ₁ - lam * ρ₁ ≠ 0 := by
    rw [show rh + σ * lam * ρ₁ - lam * ρ₁ = rh * U by
      dsimp only [U, rh]; field_simp [hrh.ne']; ring]
    exact mul_ne_zero hrh.ne' hU.ne'
  have hr_div : r / rh = U / σ := by
    dsimp only [r, U, rh]; rw [hypR_apply, hypRho_apply, hypRhoZero_apply]
    field_simp [hlam.ne', hrh.ne', hσ0.ne']; ring
  have h1_rh : 1 - rh / r = (1 - σ) * V / U := by
    rw [show 1 - rh / r = 1 - (r / rh)⁻¹ by field_simp, hr_div]
    field_simp [hσ0.ne', hU.ne']; dsimp [U, V]; ring
  have h1_rc : 1 - innerHorizonRadius M a / r =
      (1 - σ / hypSigmaC ρ₁ M a lam) * V / U := by
    rw [hrc_eq, show 1 - rh * kerrSpinRatio M a ^ 2 / r = 1 - kerrSpinRatio M a ^ 2 * (r / rh)⁻¹
      by dsimp only [rh]; field_simp [hrh.ne'], hr_div,
      show hypSigmaC ρ₁ M a lam = (rh - lam * ρ₁) / (rh * kerrSpinRatio M a ^ 2 - lam * ρ₁) by
        rw [hypSigmaC_apply]; dsimp only [rh]; field_simp [hrh.ne']]
    have hrh_ne : rh ≠ 0 := hrh.ne'
    have hV_eq : V = (rh - lam * ρ₁) / rh := by dsimp only [V]; field_simp [hrh_ne]
    have hU_eq2 : U = (rh - lam * ρ₁ * (1 - σ)) / rh := by dsimp only [U]; field_simp [hrh_ne]
    rw [hV_eq, hU_eq2]
    have hκ2_den' : rh * kerrSpinRatio M a ^ 2 - lam * ρ₁ ≠ 0 := fun h ↦ hκ2_den (by
      rw [show kerrSpinRatio M a ^ 2 - lam * ρ₁ / rh = (rh * kerrSpinRatio M a ^ 2 - lam * ρ₁) / rh
        by field_simp [hrh_ne], h, zero_div])
    have hU'' : rh - lam * ρ₁ * (1 - σ) ≠ 0 := fun h ↦ hU' (by linear_combination h)
    dsimp only [rh] at hV' hκ2_den' hU'' ⊢
    field_simp [hrh.ne', hσ0.ne', hV', hκ2_den', hU'']; ring
  have hlog_r : Real.log (r / rh) = Real.log U - Real.log σ := by
    rw [hr_div, Real.log_div hU.ne' hσ0.ne']
  have hlog_h : Real.log (1 - rh / r) = Real.log (1 - σ) - Real.log U + Real.log V := by
    rw [h1_rh, Real.log_div (mul_pos h1σ hV).ne' hU.ne', Real.log_mul h1σ.ne' hV.ne']; ring
  have hlog_c : Real.log (1 - innerHorizonRadius M a / r) =
      Real.log (1 - σ / hypSigmaC ρ₁ M a lam) - Real.log U + Real.log V := by
    rw [h1_rc, Real.log_div (mul_pos hSC hV).ne' hU.ne', Real.log_mul hSC.ne' hV.ne']; ring
  have hr_lam : r = lam * (hypRhoZero ρ₁ M a lam / σ + ρ₁) := by
    dsimp only [r]; rw [hypR_apply, hypRho_apply]; field_simp [hlam.ne', hσ0.ne']
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hlam.ne', kerrPaperTortoise_apply,
      show hypXTotal ρ₁ M a lam σ * lam =
        lam * (hypRhoZero ρ₁ M a lam / σ) - 2 * M * Real.log σ +
          1 / (2 * outerSurfaceGravity M a) * Real.log (1 - σ) +
          1 / (2 * innerSurfaceGravity M a) * Real.log (1 - σ / hypSigmaC ρ₁ M a lam) +
          (lam * ρ₁ + (1 / (2 * outerSurfaceGravity M a) +
            1 / (2 * innerSurfaceGravity M a)) *
            Real.log (1 - lam * ρ₁ / outerHorizonRadius M a)) by
        rw [hypXTotal_apply, hypXInfty_apply, hypXH_apply, hypXC_apply, hypXConst_apply]
        field_simp [hlam.ne']]
    dsimp only [rh] at hlog_r hlog_h ⊢
    rw [hlog_r, hlog_h, hlog_c, hr_lam]
    linear_combination -(Real.log U) * hsum_κ
  · rw [kerrAngularPhase_apply, hypChiBar_apply, hlog_h, hlog_c]
    linear_combination (-Real.log U + Real.log V) * hsum_Ω

/-- Counterexample refuting `eq:TeukFunc_BL_HypRadial` (`L1269`) combined with `L1276` against
`eq:HyperRadialtransf` (`L1281–L1282`) on `(M=5, a=3, s=-2, m=2, ω=1/3, λ=2, σ=1/2)` with
`R̄(σ) = 1`: `Φ̄ = Ω Δ^{-s} Ψ` with `e^{-iω t̄}` induces `Ω⁻¹ Δ^s e^{-iω H + imχ̄} ≠ Z̄`. -/
theorem l1269_l1282_inverse_normalization_counterexample :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let m : ℝ := 2
    let ω : ℂ := 1 / 3; let lam : ℝ := 2; let σ : ℝ := 1 / 2
    let r := hypR 0 M a lam σ; let Ω := hypOmegaConf σ lam
    let Δ := kerrHorizonPoly M a r
    let H := hypHeightMinGauge 0 M a lam σ; let χ := hypChiBar 0 M a lam σ
    let zLiteralL1269 : ℂ := ((Ω : ℝ) : ℂ)⁻¹ * ((Δ : ℝ) : ℂ) ^ (s : ℂ) *
      Complex.exp (-Complex.I * ω * H) * Complex.exp (Complex.I * m * χ)
    zLiteralL1269 ≠ hypZBar 0 M a lam s m ω σ := by
  intro M a s m ω lam σ r Ω Δ H χ zLiteralL1269 heq
  obtain ⟨_, _, _, hrh, _, _, _, _, _, _⟩ := witness_hyp_setup
  have hr_eq : r = 18 := by
    dsimp [r, M, a, lam, σ]; rw [hypR_apply, hypRho_apply, hypRhoZero_apply, hrh]; norm_num
  have hΔ : Δ = 153 := by
    dsimp [Δ]; rw [hr_eq, kerrHorizonPoly_apply]; dsimp [M, a]; norm_num
  have hΩ : Ω = 1 / 4 := by dsimp [Ω, lam, σ]; rw [hypOmegaConf_apply]; norm_num
  have hm1 : ‖zLiteralL1269‖ = (1 / 4 : ℝ)⁻¹ * (153 : ℝ) ^ (-2 : ℝ) := by
    dsimp only [zLiteralL1269]; rw [hΩ, hΔ, norm_mul, norm_mul, norm_mul]
    have h1 : Complex.exp (-Complex.I * ω * H) =
        Complex.exp (((-(1 / 3 : ℝ) * H : ℝ) : ℂ) * Complex.I) := by
      congr 1; dsimp [ω]; push_cast; ring
    have h2 : Complex.exp (Complex.I * (m : ℂ) * χ) =
        Complex.exp (((m * χ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_cpow_of_ne_zero
      (by norm_num), Complex.arg_ofReal_of_nonneg (by norm_num), zero_mul, Real.exp_zero, div_one,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num [s]
  have hm2 : ‖hypZBar 0 M a lam s m ω σ‖ = (1 / 4 : ℝ) * (153 : ℝ) ^ (2 : ℝ) := by
    rw [hypZBar_apply]; change ‖((Ω : ℝ) : ℂ) * ((Δ : ℝ) : ℂ) ^ (-s : ℂ) *
      Complex.exp (-Complex.I * ω * lam * H) * Complex.exp (Complex.I * m * χ)‖ = _
    rw [hΩ, hΔ, norm_mul, norm_mul, norm_mul]
    have h1 : Complex.exp (-Complex.I * ω * (lam : ℂ) * H) =
        Complex.exp (((-(2 / 3 : ℝ) * H : ℝ) : ℂ) * Complex.I) := by
      congr 1; dsimp [ω, lam]; push_cast; ring
    have h2 : Complex.exp (Complex.I * (m : ℂ) * χ) =
        Complex.exp (((m * χ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_cpow_of_ne_zero
      (by norm_num), Complex.arg_ofReal_of_nonneg (by norm_num), zero_mul, Real.exp_zero, div_one,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num [s]
  have hn := congrArg (‖·‖) heq; rw [hm1, hm2] at hn; norm_num at hn

/-! ### 2. Complex Möbius Chain Rules for Compactified Radial ODEs -/

/-- General complex Möbius chain-rule equivalence transforming `teukolskyRadialComplexOp`
via `r(σ) = yScale / σ + yShift` and `R(r) = Z(r) * RBar(σ)`. -/
theorem mobius_log_ode_equiv {M a s m : ℝ} {ω Alm : ℂ} {yScale yShift : ℂ}
    (hy : yScale ≠ 0) {S₀ : Set ℂ} (hS₀ : IsOpen S₀) (hS0_ne : (0 : ℂ) ∉ S₀)
    (hS_Δ : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 ≠ 0)
    {Z R RBar q q' : ℂ → ℂ} {c₁ c₀ : ℂ → ℂ}
    (hZ : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      Z r ≠ 0 ∧ HasDerivAt Z (q r * Z r) r ∧ HasDerivAt q (q' r) r)
    (hEq : ∀ σ ∈ S₀, R (yScale / σ + yShift) = Z (yScale / σ + yShift) * RBar σ)
    (hc1 : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      let Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
      c₁ σ = 2 / σ - (yScale / σ ^ 2) * (2 * q r + P₁))
    (hc0 : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      let Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
      let P₀ := (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        ((ω * (r ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) / Δ
      c₀ σ = (yScale ^ 2 / σ ^ 4) * (q' r + q r ^ 2 + P₁ * q r + P₀)) :
    (∀ r ∈ ((fun σ : ℂ ↦ yScale / σ + yShift) '' S₀),
        DifferentiableAt ℂ R r ∧ DifferentiableAt ℂ (deriv R) r ∧
          teukolskyRadialComplexOp M a s m ω Alm R r = 0) ↔
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) c₁ c₀ RBar S₀ := by
  let φ : ℂ → ℂ := fun σ ↦ yScale / σ + yShift
  let ψ : ℂ → ℂ := fun r ↦ yScale / (r - yShift)
  have hU₀_open : IsOpen (ψ ⁻¹' S₀ \ {yShift}) := by
    refine isOpen_iff_mem_nhds.mpr fun r hr ↦ Filter.inter_mem ?_ (isOpen_ne.mem_nhds hr.2)
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hr.2)).preimage_mem_nhds (hS₀.mem_nhds hr.1)
  have hd_φ (σ : ℂ) (hσ : σ ≠ 0) : HasDerivAt φ (-yScale / σ ^ 2) σ :=
    (((hasDerivAt_const σ yScale).div (hasDerivAt_id' σ) hσ).add_const yShift).congr_deriv
      (by ring)
  have hd_ψ (r : ℂ) (hr : r - yShift ≠ 0) : HasDerivAt ψ (-yScale / (r - yShift) ^ 2) r :=
    ((hasDerivAt_const r yScale).div ((hasDerivAt_id' r).sub_const yShift) hr).congr_deriv (by ring)
  have hφ_mem (σ : ℂ) (hσ : σ ∈ S₀) : φ σ ∈ ψ ⁻¹' S₀ \ {yShift} := by
    have hσ0 : σ ≠ 0 := fun h ↦ hS0_ne (h ▸ hσ)
    have hψφ : ψ (φ σ) = σ := by
      dsimp only [ψ, φ]; rw [show yScale / σ + yShift - yShift = yScale / σ by ring]
      field_simp [hy, hσ0]
    refine ⟨by simpa [mem_preimage, hψφ] using hσ, fun h ↦ ?_⟩
    have h' : yScale / σ + yShift = yShift := h
    exact div_ne_zero hy hσ0 (by linear_combination h')
  have hU₀_eq : φ '' S₀ = ψ ⁻¹' S₀ \ {yShift} := by
    ext r; constructor
    · rintro ⟨σ, hσ, rfl⟩; exact hφ_mem σ hσ
    · rintro ⟨h1, h2⟩; refine ⟨ψ r, h1, ?_⟩
      dsimp [φ, ψ]; field_simp [hy, sub_ne_zero.mpr h2]; ring
  rw [hU₀_eq, ODE.isSecondOrderLinearODESolOn_iff]
  constructor
  · intro hR σ hσ
    have hσ0 : σ ≠ 0 := fun h ↦ hS0_ne (h ▸ hσ)
    have hr_U := hφ_mem σ hσ
    obtain ⟨hR1, hR2, hRode⟩ := hR (φ σ) hr_U
    obtain ⟨hZ_ne, hZ1, hq1⟩ := hZ σ hσ
    have hRBar_eq : ∀ w ∈ S₀, RBar w = (Z (φ w))⁻¹ * R (φ w) := fun w hw ↦ by
      rw [hEq w hw, ← mul_assoc, inv_mul_cancel₀ (hZ w hw).1, one_mul]
    have hRBar_ev : RBar =ᶠ[𝓝 σ] fun w ↦ (Z (φ w))⁻¹ * R (φ w) :=
      Filter.eventually_of_mem (hS₀.mem_nhds hσ) hRBar_eq
    have hd_Zinv (w : ℂ) (hw : w ∈ S₀) :
        HasDerivAt (fun t ↦ (Z (φ t))⁻¹) ((q (φ w) * (yScale / w ^ 2)) * (Z (φ w))⁻¹) w := by
      have hw0 : w ≠ 0 := fun h ↦ hS0_ne (h ▸ hw)
      obtain ⟨hZw_ne, hZw1, _⟩ := hZ w hw
      change Z (φ w) ≠ 0 at hZw_ne
      change HasDerivAt Z (q (φ w) * Z (φ w)) (φ w) at hZw1
      refine ((hZw1.comp w (hd_φ w hw0)).inv hZw_ne).congr_deriv ?_
      simp only [Function.comp_apply]; field_simp [hZw_ne]
    have hd1 := ((hd_Zinv σ hσ).fun_mul (hR1.hasDerivAt.comp σ (hd_φ σ hσ0))).congr_of_eventuallyEq
      hRBar_ev
    have hd1_val : deriv RBar σ =
        ((q (φ σ) * (yScale / σ ^ 2)) * (Z (φ σ))⁻¹) * R (φ σ) +
          (Z (φ σ))⁻¹ * ((-yScale / σ ^ 2) * deriv R (φ σ)) := by
      rw [hd1.deriv]; dsimp only [Function.comp_apply]; ring
    have hdRBar_ev : deriv RBar =ᶠ[𝓝 σ] fun w ↦
        ((q (φ w) * (yScale / w ^ 2)) * (Z (φ w))⁻¹) * R (φ w) +
          (Z (φ w))⁻¹ * ((-yScale / w ^ 2) * deriv R (φ w)) := by
      filter_upwards [hS₀.mem_nhds hσ] with w hw
      have hw0 : w ≠ 0 := fun h ↦ hS0_ne (h ▸ hw)
      have hw_U := hφ_mem w hw
      have hRw1 := (hR (φ w) hw_U).1
      have hw_ev : RBar =ᶠ[𝓝 w] fun t ↦ (Z (φ t))⁻¹ * R (φ t) :=
        Filter.eventually_of_mem (hS₀.mem_nhds hw) hRBar_eq
      rw [(((hd_Zinv w hw).fun_mul (hRw1.hasDerivAt.comp w (hd_φ w hw0))).congr_of_eventuallyEq
        hw_ev).deriv]
      dsimp only [Function.comp_apply]; ring
    have hd_ys : HasDerivAt (fun t : ℂ ↦ yScale / t ^ 2) (-2 * yScale / σ ^ 3) σ := by
      have hsq : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * σ) σ := by simpa using hasDerivAt_pow 2 σ
      exact ((hasDerivAt_const σ yScale).div hsq (pow_ne_zero 2 hσ0)).congr_deriv
        (by field_simp [hσ0]; ring)
    have hd_negys : HasDerivAt (fun t : ℂ ↦ -yScale / t ^ 2) (2 * yScale / σ ^ 3) σ := by
      have hsq : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * σ) σ := by simpa using hasDerivAt_pow 2 σ
      exact ((hasDerivAt_const σ (-yScale)).div hsq (pow_ne_zero 2 hσ0)).congr_deriv
        (by field_simp [hσ0]; ring)
    have hd_qφ : HasDerivAt (fun t ↦ q (φ t)) (q' (φ σ) * (-yScale / σ ^ 2)) σ :=
      hq1.comp σ (hd_φ σ hσ0)
    have hd2_expr : DifferentiableAt ℂ (fun w ↦
        ((q (φ w) * (yScale / w ^ 2)) * (Z (φ w))⁻¹) * R (φ w) +
          (Z (φ w))⁻¹ * ((-yScale / w ^ 2) * deriv R (φ w))) σ ∧
        deriv (deriv RBar) σ =
          ((q' (φ σ) * (-yScale / σ ^ 2) * (yScale / σ ^ 2) +
              q (φ σ) * (-2 * yScale / σ ^ 3)) * (Z (φ σ))⁻¹ +
            (q (φ σ) * (yScale / σ ^ 2)) * ((q (φ σ) * (yScale / σ ^ 2)) * (Z (φ σ))⁻¹)) *
            R (φ σ) +
          ((q (φ σ) * (yScale / σ ^ 2)) * (Z (φ σ))⁻¹) * ((-yScale / σ ^ 2) * deriv R (φ σ)) +
          (((q (φ σ) * (yScale / σ ^ 2)) * (Z (φ σ))⁻¹) * ((-yScale / σ ^ 2) * deriv R (φ σ)) +
            (Z (φ σ))⁻¹ * ((2 * yScale / σ ^ 3) * deriv R (φ σ) +
              (-yScale / σ ^ 2) * ((-yScale / σ ^ 2) * deriv (deriv R) (φ σ)))) := by
      have hda := (((hd_qφ.fun_mul hd_ys).fun_mul (hd_Zinv σ hσ)).fun_mul
        (hR1.hasDerivAt.comp σ (hd_φ σ hσ0))).fun_add ((hd_Zinv σ hσ).fun_mul
        (hd_negys.fun_mul (hR2.hasDerivAt.comp σ (hd_φ σ hσ0))))
      refine ⟨hda.differentiableAt, ?_⟩
      exact ((hda.congr_deriv (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq
        hdRBar_ev).deriv
    refine ⟨hd1.differentiableAt, hd2_expr.1.congr_of_eventuallyEq hdRBar_ev, ?_⟩
    rw [hc1 σ hσ, hc0 σ hσ, hd1_val, hd2_expr.2]
    have hRφ := hEq σ hσ; change R (φ σ) = Z (φ σ) * RBar σ at hRφ; rw [hRφ]
    set r := φ σ
    have hΔφ : r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 ≠ 0 := hS_Δ σ hσ
    set Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
    set P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
    set P₀ := (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
      ((ω * (r ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
        2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) / Δ
    rw [teukolskyRadialComplexOp_apply] at hRode; dsimp only at hRode
    have hP₀ : (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        ((ω * (r ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) =
        Δ * P₀ := by dsimp only [P₀]; field_simp [hΔφ]
    have hlin : deriv (deriv R) r = -P₁ * deriv R r - P₀ * (Z r * RBar σ) := by
      rw [hP₀] at hRode
      change Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * (r - M) * deriv R r +
        (Δ * P₀) * R r = 0 at hRode
      rw [hRφ] at hRode
      dsimp only [P₁]; field_simp [hΔφ] at hRode ⊢; linear_combination hRode
    change (1 : ℂ) * _ + (2 / σ - yScale / σ ^ 2 * (2 * q r + P₁)) * _ +
      (yScale ^ 2 / σ ^ 4 * (q' r + q r ^ 2 + P₁ * q r + P₀)) * _ = 0
    have hZ_ne' : Z r ≠ 0 := hZ_ne
    rw [hlin]; field_simp [hσ0, hy, hZ_ne']; ring
  · intro hBar r hr
    set σ := ψ r
    have hσS : σ ∈ S₀ := hr.1
    have hσ0 : σ ≠ 0 := fun h ↦ hS0_ne (h ▸ hσS)
    have hr_sub : r - yShift ≠ 0 := sub_ne_zero.mpr hr.2
    have hφσ : φ σ = r := by dsimp [φ, σ, ψ]; field_simp [hy, hr_sub]; ring
    obtain ⟨hB1, hB2, hBode⟩ := hBar σ hσS
    have hZr := hZ σ hσS; dsimp only at hZr; rw [show yScale / σ + yShift = r from hφσ] at hZr
    obtain ⟨hZ_ne, hZ1, hq1⟩ := hZr
    have hR_ev : R =ᶠ[𝓝 r] fun x ↦ Z x * RBar (ψ x) :=
      Filter.eventually_of_mem (hU₀_open.mem_nhds hr) fun x hx ↦ by
        have hx_sub := sub_ne_zero.mpr hx.2
        have hφψ : φ (ψ x) = x := by dsimp [φ, ψ]; field_simp [hy, hx_sub]; ring
        dsimp only [φ] at hφψ
        have hxEq := hEq (ψ x) hx.1; rwa [hφψ] at hxEq
    have hB1' : HasDerivAt RBar (deriv RBar σ) (ψ r) := hB1.hasDerivAt
    have hd1 := (hZ1.fun_mul (hB1'.comp r (hd_ψ r hr_sub))).congr_of_eventuallyEq hR_ev
    have hdR_ev : deriv R =ᶠ[𝓝 r] fun x ↦
        (q x * Z x) * RBar (ψ x) + Z x * ((-yScale / (x - yShift) ^ 2) * deriv RBar (ψ x)) := by
      filter_upwards [hU₀_open.mem_nhds hr] with x hx
      have hx_sub := sub_ne_zero.mpr hx.2
      have hφψ : φ (ψ x) = x := by dsimp [φ, ψ]; field_simp [hy, hx_sub]; ring
      have hZx := hZ (ψ x) hx.1; dsimp only at hZx
      rw [show yScale / ψ x + yShift = x from hφψ] at hZx
      have hBx1 := (hBar (ψ x) hx.1).1
      have hx_ev : R =ᶠ[𝓝 x] fun t ↦ Z t * RBar (ψ t) :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hx) fun t ht ↦ by
          have ht_sub := sub_ne_zero.mpr ht.2
          have hφt : φ (ψ t) = t := by dsimp [φ, ψ]; field_simp [hy, ht_sub]; ring
          dsimp only [φ] at hφt
          have htEq := hEq (ψ t) ht.1; rwa [hφt] at htEq
      rw [((hZx.2.1.fun_mul (hBx1.hasDerivAt.comp x (hd_ψ x hx_sub))).congr_of_eventuallyEq
        hx_ev).deriv]
      dsimp only [Function.comp_apply]; ring
    have hd_negys : HasDerivAt (fun t : ℂ ↦ -yScale / (t - yShift) ^ 2)
        (2 * yScale / (r - yShift) ^ 3) r := by
      have hsq : HasDerivAt (fun t : ℂ ↦ (t - yShift) ^ 2) (2 * (r - yShift)) r :=
        (((hasDerivAt_id' r).sub_const yShift).pow 2).congr_deriv (by ring)
      exact ((hasDerivAt_const r (-yScale)).div hsq (pow_ne_zero 2 hr_sub)).congr_deriv
        (by field_simp [hr_sub]; ring)
    have hB2' : HasDerivAt (deriv RBar) (deriv (deriv RBar) σ) (ψ r) := hB2.hasDerivAt
    have hd2_expr := ((hq1.fun_mul hZ1).fun_mul (hB1'.comp r (hd_ψ r hr_sub))).fun_add
      (hZ1.fun_mul (hd_negys.fun_mul (hB2'.comp r (hd_ψ r hr_sub))))
    refine ⟨hd1.differentiableAt, hd2_expr.differentiableAt.congr_of_eventuallyEq hdR_ev, ?_⟩
    have hR_val : R r = Z r * RBar σ := by
      have h := hEq σ hσS; dsimp only [φ] at hφσ; rwa [hφσ] at h
    rw [teukolskyRadialComplexOp_apply]; dsimp only
    rw [hR_val, hd1.deriv, (hd2_expr.congr_of_eventuallyEq hdR_ev).deriv]
    have hΔ_ne : r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 ≠ 0 := by
      have h := hS_Δ σ hσS; dsimp only at h; rwa [show yScale / σ + yShift = r from hφσ] at h
    set Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
    have hc1s := hc1 σ hσS; have hc0s := hc0 σ hσS
    dsimp only at hc1s hc0s; rw [show yScale / σ + yShift = r from hφσ] at hc1s hc0s
    have hlin : deriv (deriv RBar) σ = -(c₁ σ * deriv RBar σ + c₀ σ * RBar σ) := by
      linear_combination hBode
    have hB_dd : deriv (deriv RBar) σ =
        -((2 / σ - yScale / σ ^ 2 * (2 * q r + 2 * ((s : ℂ) + 1) * (r - M) / Δ)) *
          deriv RBar σ +
          (yScale ^ 2 / σ ^ 4 * (q' r + q r ^ 2 +
            2 * ((s : ℂ) + 1) * (r - M) / Δ * q r +
            (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
              ((ω * (r ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * r +
                (a : ℂ) ^ 2 * m ^ 2 + 2 * Complex.I * s *
                ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) / Δ)) * RBar σ) := by
      rw [← hc1s, ← hc0s]; exact hlin
    dsimp only [Function.comp_apply]
    change _ = _ at hB_dd
    rw [show ψ r = σ from rfl, hB_dd]
    have hrσ : r - yShift = yScale / σ := by
      calc r - yShift = φ σ - yShift := by rw [hφσ]
        _ = yScale / σ := by dsimp [φ]; ring
    rw [hrσ]; change _ = 0
    field_simp [hσ0, hy, hZ_ne, hΔ_ne]; ring

/-- Bridge from holomorphic vanishing of `teukolskyRadialComplexOp` on `U` to
`teukolskyRadialOp` vanishing on an open real interval `I`. -/
theorem real_to_complex_radial_zero {M a s m ω : ℝ} (Alm : ℂ) {I : Set ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hIU : ∀ r ∈ I, (r : ℂ) ∈ U) {R : ℝ → ℂ} {RC : ℂ → ℂ}
    (hEq : ∀ r ∈ I, R r = RC (r : ℂ)) (hI : IsOpen I)
    (hC : ∀ z ∈ U, DifferentiableAt ℂ RC z ∧ DifferentiableAt ℂ (deriv RC) z ∧
      teukolskyRadialComplexOp M a s m (ω : ℂ) Alm RC z = 0) :
    ∀ r ∈ I, kerrHorizonPoly M a r ≠ 0 →
      teukolskyRadialOp M a s m ω (Alm + ((a ^ 2 * ω ^ 2 - 2 * a * m * ω : ℝ) : ℂ))
        R r = 0 := by
  intro r hrI hΔ
  have hmem : (r : ℂ) ∈ U := hIU r hrI
  obtain ⟨hC1, hC2, hCode⟩ := hC (r : ℂ) hmem
  have hR_ev : R =ᶠ[𝓝 r] fun t : ℝ ↦ RC (t : ℂ) := Filter.eventually_of_mem (hI.mem_nhds hrI) hEq
  have hd1 : deriv R r = deriv RC (r : ℂ) :=
    ((hC1.hasDerivAt.comp_ofReal (e := RC)).congr_of_eventuallyEq hR_ev).deriv
  have hd_ev : deriv R =ᶠ[𝓝 r] fun t : ℝ ↦ deriv RC (t : ℂ) := by
    have hpre : (fun t : ℝ ↦ (t : ℂ)) ⁻¹' U ∈ 𝓝 r :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem)
    filter_upwards [hpre, hI.mem_nhds hrI] with t htU htI
    have hCt := (hC (t : ℂ) htU).1
    have ht_ev : R =ᶠ[𝓝 t] fun x : ℝ ↦ RC (x : ℂ) := Filter.eventually_of_mem (hI.mem_nhds htI) hEq
    exact ((hCt.hasDerivAt.comp_ofReal (e := RC)).congr_of_eventuallyEq ht_ev).deriv
  have hd2 : deriv (deriv R) r = deriv (deriv RC) (r : ℂ) := by
    rw [hd_ev.deriv_eq]; exact (hC2.hasDerivAt.comp_ofReal (e := deriv RC)).deriv
  rw [← radialTeukolskyPaperOp_eq_tauCeti hΔ, radialTeukolskyPaperOp_apply, hEq r hrI, hd1, hd2]
  have heq : (kerrHorizonPoly M a r : ℂ) * deriv (deriv RC) (r : ℂ) +
      2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv RC (r : ℂ) +
      (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        (((ω : ℂ) * kerrSigmaZero a r) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s *
            ((a : ℂ) * m * (r - M) - M * ω * ((r : ℂ) ^ 2 - a ^ 2))) /
          (kerrHorizonPoly M a r : ℂ)) * RC (r : ℂ) =
      teukolskyRadialComplexOp M a s m (ω : ℂ) Alm RC (r : ℂ) := by
    simp only [teukolskyRadialComplexOp_apply, kerrHorizonPoly_apply, kerrSigmaZero_apply,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  rw [heq, hCode]

private lemma hasDerivAt_linear_cpow (a b r : ℂ) (hr : r - b ∈ Complex.slitPlane) :
    HasDerivAt (fun x : ℂ ↦ (x - b) ^ a) ((a / (r - b)) * (r - b) ^ a) r := by
  have hne : r - b ≠ 0 := Complex.slitPlane_ne_zero hr
  have hd := ((Complex.hasStrictDerivAt_cpow_const (c := a) hr).hasDerivAt.comp r
    ((hasDerivAt_id' r).sub_const b)).congr_deriv (mul_one _)
  refine hd.congr_deriv ?_
  have hpow : (r - b) ^ a = (r - b) ^ (a - 1) * (r - b) := by
    conv_lhs => rw [show a = (a - 1) + 1 by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
  rw [hpow]; field_simp [hne]

/-- Holomorphicity and logarithmic derivative of the universal power-product radial factor
`Z(r) = c * r^{μ_∞} (r - r_h)^{μ_h} (r - r_c)^{μ_c} exp(ν r)` on `{r : ℂ | r_h < r.re}`. -/
theorem hasDerivAt_power_prod_factor (c μInf μH μC ν : ℂ) {rh rc : ℝ} (hrh : 0 < rh)
    (hlt : rc < rh) (hc : c ≠ 0) :
    let Z : ℂ → ℂ := fun r ↦ c * r ^ μInf * (r - rh) ^ μH * (r - rc) ^ μC *
      Complex.exp (ν * r)
    ∀ r : ℂ, rh < r.re →
      Z r ≠ 0 ∧ HasDerivAt Z ((μInf / r + μH / (r - rh) + μC / (r - rc) + ν) * Z r) r := by
  intro Z r hr
  have hr0_re : 0 < r.re := hrh.trans hr
  have hrh_re : 0 < (r - (rh : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hrc_re : 0 < (r - (rc : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have h0s : r - 0 ∈ Complex.slitPlane := Or.inl (by simpa using hr0_re)
  have hhs : r - rh ∈ Complex.slitPlane := Or.inl hrh_re
  have hcs : r - rc ∈ Complex.slitPlane := Or.inl hrc_re
  have hd0 : HasDerivAt (fun x : ℂ ↦ x ^ μInf) ((μInf / r) * r ^ μInf) r := by
    simpa only [sub_zero] using hasDerivAt_linear_cpow μInf 0 r h0s
  have hdh := hasDerivAt_linear_cpow μH rh r hhs
  have hdc := hasDerivAt_linear_cpow μC rc r hcs
  have hde : HasDerivAt (fun x : ℂ ↦ Complex.exp (ν * x)) (ν * Complex.exp (ν * r)) r := by
    have hm : HasDerivAt (fun x : ℂ ↦ ν * x) ν r := by
      simpa using (hasDerivAt_id' r).const_mul ν
    exact hm.cexp.congr_deriv (mul_comm _ _)
  have hne0 : r ^ μInf ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (Or.inl hr0_re)))
  have hneh : (r - rh) ^ μH ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hhs))
  have hnec : (r - rc) ^ μC ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hcs))
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hne0) hneh) hnec)
    (Complex.exp_ne_zero _), ?_⟩
  exact (((((hd0.const_mul c).mul hdh).mul hdc).mul hde).congr_deriv (by dsimp [Z]; ring))

end Papers.arxiv_2411_19740
