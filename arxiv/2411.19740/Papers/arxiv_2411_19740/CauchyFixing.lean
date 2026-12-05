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
public import Papers.arxiv_2411_19740.ConfluentHeun
public import Papers.arxiv_2411_19740.KerrGeometry
public import Papers.arxiv_2411_19740.KerrTeukolsky
public import Papers.arxiv_2411_19740.TeukolskyTables
public import Papers.arxiv_2411_19740.HeunSlices
public import Papers.arxiv_2411_19740.Hyperboloidal
public import Papers.arxiv_2411_19740.RadialFixing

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
# Cauchy-Fixing Minimal Gauge (`ρ₁ = r_c / λ`, Sec. 5.1.2)

Formalization of Section 5.1.2 (`HypHeunC.tex` `L1462–L1523`, Figure 3 right panel) of Minucci
and Panosso Macedo (2024, `arXiv:2411.19740v1`):
- Cauchy-fixing gauge (`ρ₁ = r_c / λ`): radial coordinate `r(σ) = (r_h - r_c)/σ + r_c`,
  conformal null vectors (`L1477–L1478`) and null generators at `σ = 0` (`ℐ^+`) and `σ = 1`
  (`ℋ_f^+`), singular accumulation as `σ → ∞`, exact compact CHE coefficients (`L1500–L1505`,
  `0`-based `E₀, E₁` and `D₀..D₃` mapped to `1`-based `E₁, E₂` and `D₁..D₄`), failure of
  `SatisfiesInfRegularity` (`L1507`), non-compact height expansion (`L1510–L1513`), radial
  factor `Z̄_cf` (`eq:Z_coeff_Cauchy`, `L1518`), shifted characteristic exponents (`L1522`),
  and radial Teukolsky ODE equivalence.
- See `BeyondMinGauge.lean` for Section 5.2 (`L1524–L1533`).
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

private lemma cf_real_rates {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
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

private lemma cf_sum_rates {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    (1 / (2 * outerSurfaceGravity M a) + 1 / (2 * innerSurfaceGravity M a) = 2 * M) ∧
      (horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) +
        innerAngularVelocity M a / (2 * innerSurfaceGravity M a) = 0) := by
  obtain ⟨hrh, hκ, h1κ, hκ2, _, h2M, _, hoc, hoh, hkc, hkh⟩ := cf_real_rates hM ha ha0
  exact ⟨by rw [h2M, hkh, hkc]; field_simp [hrh.ne', hκ, h1κ.ne', hκ2.ne']; ring,
    by rw [hoh, hoc, hkh, hkc]; field_simp [hrh.ne', hκ, h1κ.ne', hκ2.ne']; ring⟩

private lemma cpow_cexp_log {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    (x : ℂ) ^ μ = Complex.exp (μ * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

/-! ### 1. Cauchy-Fixing Gauge Definitions and Coordinate Identities (`Sec. 5.1.2`) -/

/-- Radial coordinate in Cauchy fixing `r(σ) = (r_h - r_c) / σ + r_c` (`eq:r_of_sigma_Cauchy`). -/
noncomputable def cfR (M a σ : ℝ) : ℝ :=
  (outerHorizonRadius M a - innerHorizonRadius M a) / σ +
    innerHorizonRadius M a

/-- Inverse radial map in Cauchy fixing `σ(r) = (r_h - r_c) / (r - r_c)` (`L1470`). -/
noncomputable def cfSigmaOfR (M a r : ℝ) : ℝ :=
  (outerHorizonRadius M a - innerHorizonRadius M a) /
    (r - innerHorizonRadius M a)

/-- Curvature-singularity coordinate `σ_sing = 1 - κ^{-2}` (`L1472`). -/
noncomputable def cfSigmaSing (M a : ℝ) : ℝ := 1 - kerrSpinRatio M a ^ (-2 : ℤ)

/-- Cauchy-fixing minimal-gauge height function `H_cf(σ)` (`ρ₁ = r_c / λ`, `L1465, L1511`). -/
noncomputable def cfHeight (M a lam σ : ℝ) : ℝ :=
  -(hypRhoZero (innerHorizonRadius M a / lam) M a lam / σ -
    2 * M / lam * Real.log σ) + hypXH M a lam σ

/-- Cauchy-fixing azimuthal phase `χ̄_cf(σ) = Ω_h / (2 κ_h) ln(1 - σ)` (`L1465, L1322`). -/
noncomputable def cfChiBar (M a σ : ℝ) : ℝ :=
  horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) * Real.log (1 - σ)

/-- Outgoing conformal null vector `ℓ̄_+^μ` in Cauchy fixing (`L1477`). -/
noncomputable def cfLPlus (M a lam σ : ℝ) : Fin 4 → ℝ :=
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  ![2 * rh ^ 2 / lam ^ 2 * (1 + κ ^ 2), -rh / lam * (1 - σ) * (1 - κ ^ 2), 0, 2 * rh * κ / lam]

/-- Ingoing conformal null vector `ℓ̄_-^μ` in Cauchy fixing (`L1478`). -/
noncomputable def cfLMinus (M a lam σ θ : ℝ) : Fin 4 → ℝ :=
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  let fac := lam ^ 2 / (rh ^ 2 * (1 - κ ^ 2) *
    ((1 - κ ^ 2 * (1 - σ)) ^ 2 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2))
  ![fac * (1 + σ - κ ^ 2 * (1 - σ)), fac * (lam * σ ^ 2 / (2 * rh)), 0, 0]

/-- Cauchy-fixing asymptotic exponent `μ̄_∞ = 0` (`eq:Z_coeff_Cauchy`, `L1518`). -/
noncomputable def cfMuBarInf : ℂ := 0
/-- Cauchy-fixing event-horizon exponent `μ̄_h = rfMuBarH` (`L1518`). -/
noncomputable def cfMuBarH (M a s m : ℝ) (ω : ℂ) : ℂ := rfMuBarH M a s m ω
/-- Cauchy-fixing Cauchy-horizon exponent `μ̄_c = -μ̄_h - 1 + 2 i M ω - 2 s` (`L1518`). -/
noncomputable def cfMuBarC (M a s m : ℝ) (ω : ℂ) : ℂ :=
  -cfMuBarH M a s m ω - 1 + 2 * Complex.I * M * ω - 2 * s
/-- Cauchy-fixing exponential parameter `ν̄ = i ω` (`L1518`). -/
noncomputable def cfNuBar (ω : ℂ) : ℂ := Complex.I * ω

/-- Cauchy-fixing radial factor `Z̄_cf(σ) = hypZBar (r_c / λ) M a lam s m ω σ` (`L1282`). -/
noncomputable def cfZBar (M a lam s m : ℝ) (ω : ℂ) (σ : ℝ) : ℂ :=
  ((hypOmegaConf σ lam : ℝ) : ℂ) *
    ((kerrHorizonPoly M a (cfR M a σ) : ℝ) : ℂ) ^ (-s : ℂ) *
    Complex.exp (-Complex.I * ω * lam * cfHeight M a lam σ) *
    Complex.exp (Complex.I * m * cfChiBar M a σ)

/-- Exact compact CHE coefficients in Cauchy fixing (`L1500–L1505`, `0`-based `E₀, E₁` and
`D₀..D₃` mapped to `1`-based `E₁, E₂` and `D₁..D₄`; `σ_c → ∞` removes `1/(σ - σ₀)` terms). -/
noncomputable def cfCompactCheCoeffs (M a s m : ℝ) (ω Alm : ℂ) : CompactCheCoeffs :=
  let rh : ℂ := outerHorizonRadius M a; let κ : ℂ := kerrSpinRatio M a
  let Omh : ℂ := horizonAngularVelocity M a; let kh : ℂ := outerSurfaceGravity M a
  { σ₀ := 0, σ₁ := 1, σ₂ := 0
    A₀ := 0
    A₁ := 1 - s + Complex.I * (m * Omh - ω) / kh
    B₀ := 0, B₁ := 0, C₀ := 0
    C₁ := 1 + s + Alm + 4 * Complex.I * rh * ω / (-1 + κ ^ 2) +
      rh ^ 2 * (8 + κ ^ 2 * (7 + κ ^ 2)) * ω ^ 2 / (-1 + κ ^ 2) +
      m * Omh * (Complex.I + rh * (3 + κ ^ 2) * ω) / kh
    E₁ := 2 * (1 - Complex.I * rh * (1 + κ ^ 2) * ω + s)
    E₂ := 2 * Complex.I * rh * (-1 + κ ^ 2) * ω
    D₁ := -1 - s - Alm - 4 * Complex.I * rh * ω / (-1 + κ ^ 2) -
      rh ^ 2 * (8 + κ ^ 2 * (7 + κ ^ 2)) * ω ^ 2 / (-1 + κ ^ 2) -
      m * Omh * (Complex.I + rh * (3 + κ ^ 2) * ω) / kh
    D₂ := -Alm + rh * ω * (4 * rh * ω - 2 * Complex.I * s +
      κ * (-2 * m + 3 * rh * κ * ω - 2 * Complex.I * κ * (1 + s)))
    D₃ := 0, D₄ := 0 }

@[simp, grind =] theorem cfR_apply (M a σ : ℝ) :
    cfR M a σ = (outerHorizonRadius M a - innerHorizonRadius M a) / σ +
      innerHorizonRadius M a := by unfold cfR; rfl
@[simp, grind =] theorem cfSigmaOfR_apply (M a r : ℝ) :
    cfSigmaOfR M a r = (outerHorizonRadius M a - innerHorizonRadius M a) /
      (r - innerHorizonRadius M a) := by unfold cfSigmaOfR; rfl
@[simp, grind =] theorem cfSigmaSing_apply (M a : ℝ) :
    cfSigmaSing M a = 1 - kerrSpinRatio M a ^ (-2 : ℤ) := by unfold cfSigmaSing; rfl
@[simp, grind =] theorem cfHeight_apply (M a lam σ : ℝ) :
    cfHeight M a lam σ = -(hypRhoZero (innerHorizonRadius M a / lam) M a lam / σ -
      2 * M / lam * Real.log σ) + hypXH M a lam σ := by unfold cfHeight; rfl
@[simp, grind =] theorem cfChiBar_apply (M a σ : ℝ) :
    cfChiBar M a σ = horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) *
      Real.log (1 - σ) := by unfold cfChiBar; rfl
@[simp, grind =] theorem cfLPlus_apply (M a lam σ : ℝ) (i : Fin 4) :
    cfLPlus M a lam σ i = (let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
      ![2 * rh ^ 2 / lam ^ 2 * (1 + κ ^ 2), -rh / lam * (1 - σ) * (1 - κ ^ 2), 0,
        2 * rh * κ / lam] i) := by unfold cfLPlus; rfl
@[simp, grind =] theorem cfLMinus_apply (M a lam σ θ : ℝ) (i : Fin 4) :
    cfLMinus M a lam σ θ i = (let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
      let fac := lam ^ 2 / (rh ^ 2 * (1 - κ ^ 2) *
        ((1 - κ ^ 2 * (1 - σ)) ^ 2 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2))
      ![fac * (1 + σ - κ ^ 2 * (1 - σ)), fac * (lam * σ ^ 2 / (2 * rh)), 0, 0] i) := by
  unfold cfLMinus; rfl
@[simp, grind =] theorem cfMuBarInf_eq : cfMuBarInf = 0 := by unfold cfMuBarInf; rfl
@[simp, grind =] theorem cfMuBarH_apply (M a s m : ℝ) (ω : ℂ) :
    cfMuBarH M a s m ω = rfMuBarH M a s m ω := by unfold cfMuBarH; rfl
@[simp, grind =] theorem cfMuBarC_apply (M a s m : ℝ) (ω : ℂ) :
    cfMuBarC M a s m ω = -cfMuBarH M a s m ω - 1 + 2 * Complex.I * M * ω - 2 * s := by
  unfold cfMuBarC; rfl
@[simp, grind =] theorem cfNuBar_apply (ω : ℂ) : cfNuBar ω = Complex.I * ω := by
  unfold cfNuBar; rfl
@[simp, grind =] theorem cfZBar_apply (M a lam s m : ℝ) (ω : ℂ) (σ : ℝ) :
    cfZBar M a lam s m ω σ = ((hypOmegaConf σ lam : ℝ) : ℂ) *
      ((kerrHorizonPoly M a (cfR M a σ) : ℝ) : ℂ) ^ (-s : ℂ) *
      Complex.exp (-Complex.I * ω * lam * cfHeight M a lam σ) *
      Complex.exp (Complex.I * m * cfChiBar M a σ) := by unfold cfZBar; rfl
@[simp, grind =] theorem cfCompactCheCoeffs_σ₀ (M a s m : ℝ) (ω Alm : ℂ) :
    (cfCompactCheCoeffs M a s m ω Alm).σ₀ = 0 := by unfold cfCompactCheCoeffs; rfl
@[simp, grind =] theorem cfCompactCheCoeffs_σ₁ (M a s m : ℝ) (ω Alm : ℂ) :
    (cfCompactCheCoeffs M a s m ω Alm).σ₁ = 1 := by unfold cfCompactCheCoeffs; rfl
@[simp, grind =] theorem cfCompactCheCoeffs_σ₂ (M a s m : ℝ) (ω Alm : ℂ) :
    (cfCompactCheCoeffs M a s m ω Alm).σ₂ = 0 := by unfold cfCompactCheCoeffs; rfl

/-- Cauchy-fixing minimal-gauge reduction (`ρ₁ = r_c / λ`, `L1464–L1473`): coordinate maps,
`σ_sing < 0`, horizon/singularity values, inverse laws, derivative, and `r(σ) → r_c`. -/
theorem cf_gauge_identities {M a lam : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hlam : lam ≠ 0) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let ρ₁ := rc / lam
    (hypRhoZero ρ₁ M a lam = (rh - rc) / lam ∧
      (∀ σ ≠ 0, hypR ρ₁ M a lam σ = cfR M a σ) ∧
      (∀ r, hypSigmaOfR ρ₁ M a lam r = cfSigmaOfR M a r) ∧
      (∀ σ, hypHeightMinGauge ρ₁ M a lam σ = cfHeight M a lam σ) ∧
      (∀ σ, hypChiBar ρ₁ M a lam σ = cfChiBar M a σ)) ∧
    (hypSigmaC ρ₁ M a lam = 0 ∧ hypSigmaSing ρ₁ M a lam = cfSigmaSing M a ∧
      cfSigmaSing M a < 0) ∧
    (cfR M a 1 = rh ∧ cfR M a (cfSigmaSing M a) = 0 ∧
      (∀ r ≠ rc, cfR M a (cfSigmaOfR M a r) = r) ∧
      (∀ σ ≠ 0, cfSigmaOfR M a (cfR M a σ) = σ) ∧
      (∀ σ ≠ 0, HasDerivAt (cfR M a) (-(rh - rc) / σ ^ 2) σ) ∧
      Tendsto (cfR M a) atTop (𝓝 rc)) := by
  intro rh rc ρ₁
  obtain ⟨hrh, hκ, h1κ, _, _, _, hrc_eq, _, _, _, _⟩ := cf_real_rates hM ha ha0
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hκ0 : kerrSpinRatio M a ≠ 0 := hκ
  have hρ₁ : lam * ρ₁ = rc := by dsimp [ρ₁]; field_simp [hlam]
  have hρ0 : hypRhoZero ρ₁ M a lam = (rh - rc) / lam := by
    rw [hypRhoZero_apply]; dsimp only [ρ₁, rh, rc]; ring
  have hsc : hypSigmaC ρ₁ M a lam = 0 := by
    rw [hypSigmaC_apply, hρ₁]; dsimp only [rh, rc] at hrc_eq ⊢
    rw [hrc_eq, show outerHorizonRadius M a * kerrSpinRatio M a ^ 2 /
      outerHorizonRadius M a = kerrSpinRatio M a ^ 2 by field_simp [hrh.ne'],
      sub_self, div_zero]
  have hsing_eq : hypSigmaSing ρ₁ M a lam = cfSigmaSing M a := by
    rw [hypSigmaSing_apply, cfSigmaSing_apply, hρ₁]; dsimp only [rh, rc] at hrc_eq ⊢
    rw [hrc_eq, zpow_neg, zpow_two]; field_simp [hrh.ne', hκ0]
  have hsing_neg : cfSigmaSing M a < 0 := by
    rw [cfSigmaSing_apply, zpow_neg, zpow_two, ← sq, sub_neg, one_lt_inv₀ (sq_pos_of_ne_zero hκ0)]
    linarith [h1κ]
  have hR_eq : ∀ σ ≠ 0, hypR ρ₁ M a lam σ = cfR M a σ := fun σ hσ ↦ by
    rw [hypR_apply, hypRho_apply, hρ0, cfR_apply]; dsimp only [ρ₁]; field_simp [hlam, hσ]; ring
  refine ⟨⟨hρ0, hR_eq, fun r ↦ by rw [hypSigmaOfR_apply, cfSigmaOfR_apply, hρ₁],
      fun σ ↦ by rw [hypHeightMinGauge_apply, hypXC_apply, hsc, div_zero, sub_zero, Real.log_one,
        mul_zero, add_zero, cfHeight_apply, hypXInfty_apply],
      fun σ ↦ by rw [hypChiBar_apply, hsc, div_zero, sub_zero, Real.log_one, mul_zero, add_zero,
        cfChiBar_apply]⟩,
    ⟨hsc, hsing_eq, hsing_neg⟩, ⟨?_, ?_, fun r hr ↦ ?_, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_, ?_⟩⟩
  · rw [cfR_apply, div_one]; dsimp only [rh, rc]; ring
  · have h1 : 1 - (kerrSpinRatio M a) ^ (-2 : ℤ) = -(1 - kerrSpinRatio M a ^ 2) /
        kerrSpinRatio M a ^ 2 := by rw [zpow_neg, zpow_two]; field_simp [hκ0]; ring
    rw [cfR_apply, cfSigmaSing_apply, h1]
    rw [hrc_eq]; field_simp [hrh.ne', hκ0, h1κ.ne']; ring
  · have hr' : r - rc ≠ 0 := sub_ne_zero.mpr hr
    have hsc' : cfSigmaOfR M a r ≠ 0 := by
      rw [cfSigmaOfR_apply]; exact div_ne_zero (sub_pos.mpr hlt).ne' hr'
    rw [cfR_apply, cfSigmaOfR_apply]; dsimp only [rh, rc] at hr' ⊢; field_simp [hr', hsc']; ring
  · rw [cfSigmaOfR_apply, cfR_apply, add_sub_cancel_right, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (sub_pos.mpr hlt).ne']
  · have h := (hypR_identities (ρ₁ := ρ₁) hM ha hlam).2.2.2.1 σ hσ
    rw [hρ0, show -lam * ((rh - rc) / lam) / σ ^ 2 = -(rh - rc) / σ ^ 2 by
      field_simp [hlam]] at h
    exact h.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hσ) fun t ht ↦ (hR_eq t ht).symm)
  · have hev : cfR M a = fun x ↦ (rh - rc) / x + rc := funext (cfR_apply M a)
    rw [hev, show 𝓝 rc = 𝓝 (0 + rc) by rw [zero_add]]
    exact ((tendsto_const_nhds (x := rh - rc)).div_atTop tendsto_id).add tendsto_const_nhds

/-- Tortoise/phase log cancellation (`0 < σ < 1`) and non-compact height formula `λ H(σ(r))`
(`L1510–L1513`) matching Table 3 Cauchy-horizon exponent `-1 + 2 κ^{-2}`. -/
theorem cf_tortoise_and_height_of_r {M a lam : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hlam : 0 < lam) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a; let kh := outerSurfaceGravity M a
    let kc := innerSurfaceGravity M a
    (∀ σ : ℝ, 0 < σ → σ < 1 →
      kerrPaperTortoise M a (cfR M a σ) / lam =
        hypXInfty (rc / lam) M a lam σ + hypXH M a lam σ +
          (rc / lam + 2 * M / lam * Real.log (1 - κ ^ 2)) ∧
      kerrAngularPhase M a (cfR M a σ) = cfChiBar M a σ) ∧
    (∀ r : ℝ, rh < r →
      lam * cfHeight M a lam (cfSigmaOfR M a r) =
        -r - 2 * M * Real.log (r / rh) + 1 / (2 * kh) * Real.log (1 - rh / r) -
          (2 * M + 1 / (2 * kh)) * Real.log (1 - rc / r) +
          (rc + 2 * M * Real.log (1 - κ ^ 2))) ∧
    -(2 * M + 1 / (2 * kh)) = (-1 + 2 * κ ^ (-2 : ℤ)) / (2 * kc) := by
  intro rh rc κ kh kc
  obtain ⟨hrh, hκ, h1κ, hκ2, _, h2M, hrc_eq, _, _, hkc, hkh⟩ := cf_real_rates hM ha ha0
  obtain ⟨hsum_κ, hsum_Ω⟩ := cf_sum_rates hM ha ha0
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hexp : -(2 * M + 1 / (2 * kh)) = (-1 + 2 * κ ^ (-2 : ℤ)) / (2 * kc) := by
    dsimp only [kh, kc, κ]; rw [h2M, hkh, hkc, zpow_neg, zpow_two]
    field_simp [hrh.ne', hκ, h1κ.ne', hκ2.ne']; ring
  refine ⟨fun σ hσ0 hσ1 ↦ ?_, fun r hr ↦ ?_, hexp⟩
  · let r := cfR M a σ; let W := 1 - κ ^ 2 * (1 - σ)
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
    have hW : 0 < W := by
      rw [show W = σ + (1 - σ) * (1 - κ ^ 2) by dsimp [W]; ring]; positivity
    have hr_div : r / rh = W / σ := by
      dsimp only [r, W, rh]; rw [cfR_apply, hrc_eq]; field_simp [hrh.ne', hσ0.ne']; ring
    have h1_rh : 1 - rh / r = (1 - σ) * (1 - κ ^ 2) / W := by
      rw [show 1 - rh / r = 1 - (r / rh)⁻¹ by field_simp, hr_div]
      field_simp [hσ0.ne', hW.ne']; dsimp [W]; ring
    have h1_rc : 1 - rc / r = (1 - κ ^ 2) / W := by
      rw [show 1 - rc / r = 1 - κ ^ 2 * (r / rh)⁻¹ by
        dsimp only [rc, rh, κ]; rw [hrc_eq]; field_simp [hrh.ne'], hr_div]
      field_simp [hσ0.ne', hW.ne']; dsimp [W]; ring
    have hlog_r : Real.log (r / rh) = Real.log W - Real.log σ := by
      rw [hr_div, Real.log_div hW.ne' hσ0.ne']
    have hlog_h : Real.log (1 - rh / r) = Real.log (1 - σ) + Real.log (1 - κ ^ 2) - Real.log W := by
      rw [h1_rh, Real.log_div (mul_pos h1σ h1κ).ne' hW.ne', Real.log_mul h1σ.ne' h1κ.ne']
    have hlog_c : Real.log (1 - rc / r) = Real.log (1 - κ ^ 2) - Real.log W := by
      rw [h1_rc, Real.log_div h1κ.ne' hW.ne']
    have hr_sum : r = (rh - rc) / σ + rc := cfR_apply M a σ
    refine ⟨?_, ?_⟩
    · rw [div_eq_iff hlam.ne', kerrPaperTortoise_apply,
        show (hypXInfty (rc / lam) M a lam σ + hypXH M a lam σ +
            (rc / lam + 2 * M / lam * Real.log (1 - κ ^ 2))) * lam =
          (rh - rc) / σ - 2 * M * Real.log σ + 1 / (2 * kh) * Real.log (1 - σ) +
            rc + 2 * M * Real.log (1 - κ ^ 2) by
          rw [hypXInfty_apply, hypXH_apply, hypRhoZero_apply]; dsimp only [rh, rc, kh]
          field_simp [hlam.ne']; ring]
      dsimp only [r, rh, rc, kh] at hlog_r hlog_h hlog_c hsum_κ ⊢
      rw [hlog_r, hlog_h, hlog_c, cfR_apply]
      linear_combination (Real.log (1 - κ ^ 2) - Real.log W) * hsum_κ
    · rw [kerrAngularPhase_apply, cfChiBar_apply, hlog_h, hlog_c]
      linear_combination (Real.log (1 - κ ^ 2) - Real.log W) * hsum_Ω
  · have hr_pos : 0 < r := hrh.trans hr
    have hrc_sub : 0 < r - rc := sub_pos.mpr (hlt.trans hr)
    have h1_rh : 0 < 1 - rh / r := by rw [sub_pos, div_lt_one hr_pos]; exact hr
    have h1_rc : 0 < 1 - rc / r := by rw [sub_pos, div_lt_one hr_pos]; exact hlt.trans hr
    have hσ_eq : cfSigmaOfR M a r = (rh / r) * (1 - κ ^ 2) / (1 - rc / r) := by
      dsimp only [rh, rc, κ] at hrc_eq ⊢; rw [cfSigmaOfR_apply, hrc_eq]
      field_simp [hr_pos.ne', hrh.ne']
    have h1σ_eq : 1 - cfSigmaOfR M a r = (1 - rh / r) / (1 - rc / r) := by
      dsimp only [rh, rc] at hrc_sub hr_pos ⊢; rw [cfSigmaOfR_apply]
      field_simp [hr_pos.ne', hrc_sub.ne']; ring
    have hlog_σ : Real.log (cfSigmaOfR M a r) =
        -Real.log (r / rh) + Real.log (1 - κ ^ 2) - Real.log (1 - rc / r) := by
      have hdiv : Real.log (rh / r) = -Real.log (r / rh) := by
        rw [Real.log_div hrh.ne' hr_pos.ne', Real.log_div hr_pos.ne' hrh.ne']; ring
      rw [hσ_eq, Real.log_div (mul_pos (div_pos hrh hr_pos) h1κ).ne' h1_rc.ne',
        Real.log_mul (div_pos hrh hr_pos).ne' h1κ.ne', hdiv]
    have hlog_1σ : Real.log (1 - cfSigmaOfR M a r) =
        Real.log (1 - rh / r) - Real.log (1 - rc / r) := by
      rw [h1σ_eq, Real.log_div h1_rh.ne' h1_rc.ne']
    have hinv_σ : (rh - rc) / cfSigmaOfR M a r = r - rc := by
      rw [cfSigmaOfR_apply]; dsimp only [rh, rc]; field_simp [(sub_pos.mpr hlt).ne', hrc_sub.ne']
    rw [cfHeight_apply, hypRhoZero_apply, hypXH_apply]
    rw [show lam * (-((rh / lam - rc / lam) / cfSigmaOfR M a r -
          2 * M / lam * Real.log (cfSigmaOfR M a r)) +
        1 / (2 * lam * kh) * Real.log (1 - cfSigmaOfR M a r)) =
        -((rh - rc) / cfSigmaOfR M a r) + 2 * M * Real.log (cfSigmaOfR M a r) +
          1 / (2 * kh) * Real.log (1 - cfSigmaOfR M a r) by
      dsimp only [rh, rc, kh]; field_simp [hlam.ne']; ring]
    rw [hinv_σ, hlog_σ, hlog_1σ]; ring

/-- Conformal tetrad pushforward + boost (`L1257, L1262`) equals `cfLPlus`/`cfLMinus`
(`L1477–L1478`) on `0 < σ < 1`, null generators at `σ = 0` (`ℐ^+`) and `σ = 1` (`ℋ_f^+`), and
singular growth of `cfLPlus` as `σ → ∞` (`L1486–L1495`). -/
theorem cf_tetrad_pushforward_and_generators {M a lam θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hlam : 0 < lam) :
    (∀ σ : ℝ, 0 < σ → σ < 1 →
      let r := cfR M a σ; let Ω := hypOmegaConf σ lam; let ζ := hypBoostZeta M a σ lam r
      let dH_dr := -σ ^ 2 / (outerHorizonRadius M a - innerHorizonRadius M a) *
        deriv (cfHeight M a lam) σ
      let dχ_dr := -σ ^ 2 / (outerHorizonRadius M a - innerHorizonRadius M a) *
        deriv (cfChiBar M a) σ
      let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
        ![1 / lam, dH_dr, 0, 0],
        ![0, -σ ^ 2 / (outerHorizonRadius M a - innerHorizonRadius M a), 0, 0],
        ![0, 0, 1, 0], ![0, dχ_dr, 0, 1]]
      (ζ / Ω) • (J *ᵥ kinnersleyLPlus M a r) = cfLPlus M a lam σ ∧
        (ζ * Ω)⁻¹ • (J *ᵥ kinnersleyLMinus M a r θ) = cfLMinus M a lam σ θ) ∧
    (cfLMinus M a lam 0 θ 1 = 0 ∧ cfLMinus M a lam 0 θ 0 ≠ 0 ∧ cfLPlus M a lam 0 1 ≠ 0) ∧
    (cfLPlus M a lam 1 1 = 0 ∧ cfLPlus M a lam 1 0 ≠ 0 ∧ cfLMinus M a lam 1 θ 1 ≠ 0) ∧
    Tendsto (fun σ ↦ |cfLPlus M a lam σ 1|) atTop atTop := by
  let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
  let κ := kerrSpinRatio M a
  obtain ⟨hrh, hκ, h1κ, hκ2, ha_eq, h2M, hrc_eq, _, hoh, _, hkh⟩ := cf_real_rates hM ha ha0
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hrc_lt : rh - rc ≠ 0 := (sub_pos.mpr hlt).ne'
  refine ⟨fun σ hσ0 hσ1 ↦ ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · let r := cfR M a σ
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
    have hd_inf : HasDerivAt (fun t ↦ hypRhoZero (rc / lam) M a lam / t -
        2 * M / lam * Real.log t) (-(hypRhoZero (rc / lam) M a lam) / σ ^ 2 - 2 * M / lam / σ)
        σ :=
      (((hasDerivAt_const σ _).div (hasDerivAt_id' σ) hσ0.ne').congr_deriv (by ring)).sub
        ((Real.hasDerivAt_log hσ0.ne').const_mul _)
    have hd_h : HasDerivAt (hypXH M a lam)
        (-1 / (2 * lam * outerSurfaceGravity M a) / (1 - σ)) σ := by
      rw [show hypXH M a lam = fun t ↦ 1 / (2 * lam * outerSurfaceGravity M a) *
        Real.log (1 - t) from funext fun t ↦ by simp [hypXH_apply]]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) σ :=
        ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).congr_deriv (by ring)
      exact ((hsub.log h1σ.ne').const_mul _).congr_deriv (by ring)
    have hd_H : deriv (cfHeight M a lam) σ =
        -(-(hypRhoZero (rc / lam) M a lam) / σ ^ 2 - 2 * M / lam / σ) +
          -1 / (2 * lam * outerSurfaceGravity M a) / (1 - σ) := by
      rw [show cfHeight M a lam = fun t ↦ -(hypRhoZero (rc / lam) M a lam / t -
        2 * M / lam * Real.log t) + hypXH M a lam t from funext (cfHeight_apply M a lam)]
      exact (hd_inf.neg.add hd_h).deriv
    have hd_chi : deriv (cfChiBar M a) σ =
        -(horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) /
          (1 - σ)) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - σ)) σ :=
        (((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).congr_deriv (by ring)).log
          h1σ.ne'
      rw [show cfChiBar M a = fun t ↦ horizonAngularVelocity M a /
        (2 * outerSurfaceGravity M a) * Real.log (1 - t) from funext (cfChiBar_apply M a)]
      exact (hsub.const_mul _).deriv.trans (by ring)
    have hΔ_eq : kerrHorizonPoly M a r = rh ^ 2 * (1 - κ ^ 2) ^ 2 * (1 - σ) / σ ^ 2 := by
      rw [kerrHorizonPoly_eq_mul_roots ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) r,
        hrc_eq]
      dsimp only [r, rh, κ]; rw [cfR_apply, hrc_eq]; field_simp [hσ0.ne']; ring
    have hSig_eq : kerrRadialSigma a r θ =
        rh ^ 2 * ((1 - κ ^ 2 * (1 - σ)) ^ 2 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2) / σ ^ 2 := by
      rw [kerrRadialSigma_apply, show a ^ 2 = (κ * rh) ^ 2 by rw [ha_eq]]
      dsimp only [r, rh, κ]; rw [cfR_apply, hrc_eq]; field_simp [hσ0.ne']; ring
    have ha_sq : a ^ 2 = κ ^ 2 * rh ^ 2 := by rw [ha_eq]; ring
    have hρ0 : hypRhoZero (rc / lam) M a lam = (rh - rc) / lam := by
      rw [hypRhoZero_apply]; dsimp only [rh, rc]; ring
    have hSig_den : (1 - κ ^ 2 * (1 - σ)) ^ 2 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2 ≠ 0 := by
      have h1 : 0 < 1 - κ ^ 2 * (1 - σ) := by nlinarith [h1κ]
      positivity
    refine ⟨?_, ?_⟩ <;> refine fin4_ext ?_ ?_ ?_ ?_ <;>
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, kinnersleyLPlus_0, kinnersleyLPlus_1,
        kinnersleyLPlus_2, kinnersleyLPlus_3, kinnersleyLMinus_0, kinnersleyLMinus_1,
        kinnersleyLMinus_2, kinnersleyLMinus_3, cfLPlus_apply, cfLMinus_apply, hypBoostZeta_apply,
        hypOmegaConf_apply, add_zero, zero_mul, zero_add]
    · rw [hd_H, hρ0, hΔ_eq, h2M, ha_sq, hkh, hrc_eq]; dsimp only [r, rh, rc, κ]
      rw [cfR_apply, hrc_eq]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1κ.ne', hκ2.ne', h1σ.ne', hrc_lt]; ring
    · rw [hΔ_eq, hrc_eq]; dsimp only [rh, rc, κ]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1κ.ne', hrc_lt]
    · ring
    · rw [show a / kerrHorizonPoly M a r = (κ * rh) / kerrHorizonPoly M a r by
        rw [← ha_eq], hd_chi, hoh, hkh, hΔ_eq, hrc_eq]; dsimp only [rh, rc, κ]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1κ.ne', hκ2.ne', h1σ.ne', hrc_lt]; ring
    · rw [hd_H, hρ0, hΔ_eq, hSig_eq, h2M, ha_sq, hkh, hrc_eq]; dsimp only [r, rh, rc, κ]
      rw [cfR_apply, hrc_eq]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1κ.ne', hκ2.ne', h1σ.ne', hrc_lt, hSig_den]; ring
    · rw [hΔ_eq, hSig_eq, hrc_eq]; dsimp only [rh, rc, κ]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1κ.ne', h1σ.ne', hrc_lt, hSig_den]
    · ring
    · rw [show a / (2 * kerrRadialSigma a r θ) = (κ * rh) / (2 * kerrRadialSigma a r θ) by
        rw [← ha_eq], hd_chi, hoh, hkh, hΔ_eq, hSig_eq, hrc_eq]; dsimp only [rh, rc, κ]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1κ.ne', hκ2.ne', h1σ.ne', hrc_lt, hSig_den]; ring
  · simp [cfLMinus_apply]
  · simp only [cfLMinus_apply, vec4_0]
    have h1 : (1 - κ ^ 2 * (1 - (0 : ℝ))) ^ 2 + κ ^ 2 * 0 ^ 2 * Real.cos θ ^ 2 =
        (1 - κ ^ 2) ^ 2 := by ring
    have h2 : 1 + (0 : ℝ) - κ ^ 2 * (1 - 0) = 1 - κ ^ 2 := by ring
    dsimp only [rh, κ] at hrh h1κ h1 h2 ⊢; rw [h1, h2]; positivity
  · simp only [cfLPlus_apply, vec4_1]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hrh.ne') hlam.ne') (by norm_num))
      h1κ.ne'
  · simp [cfLPlus_apply]
  · simp only [cfLPlus_apply, vec4_0]; positivity
  · simp only [cfLMinus_apply, vec4_1]
    rw [show (1 : ℝ) - kerrSpinRatio M a ^ 2 * (1 - 1) = 1 by ring]; positivity
  · have hc : 0 < rh / lam * (1 - κ ^ 2) := by dsimp only [rh, κ]; positivity
    have heq : (fun σ ↦ |cfLPlus M a lam σ 1|) =
        fun σ ↦ (rh / lam * (1 - κ ^ 2)) * |σ - 1| := funext fun σ ↦ by
      simp only [cfLPlus_apply, vec4_1]
      rw [show -rh / lam * (1 - σ) * (1 - κ ^ 2) = (rh / lam * (1 - κ ^ 2)) * (σ - 1) by ring,
        abs_mul, abs_of_pos hc]
    rw [heq]
    exact (tendsto_abs_atTop_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)).const_mul_atTop
      hc

/-! ### 2. Compact CHE Equivalence, Teukolsky Bridge, Characteristic Exponents, and Regularity -/

private lemma cf_hc0_re_poly (rk kk s m ω Alm σ : ℂ) (hrk0 : rk ≠ 0)
    (hB : 1 - kk ^ 2 ≠ 0) (hU : 1 - σ ≠ 0) (hσ0 : σ ≠ 0) :
    let B := 1 - kk ^ 2; let U := 1 - σ; let r₁ := rk * (1 - kk ^ 2 * (1 - σ))
    let Qre := -(s * σ - 2 * s + σ - 1) / (σ * (σ - 1))
    let Qim := (kk ^ 4 * rk * σ ^ 2 * ω - 2 * kk ^ 4 * rk * σ * ω + kk ^ 4 * rk * ω -
      kk ^ 2 * rk * σ ^ 2 * ω + 2 * kk ^ 2 * rk * σ * ω - 2 * kk ^ 2 * rk * ω + kk * m * σ ^ 2 -
      2 * rk * σ ^ 2 * ω + rk * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1))
    let QpRe := (s * σ ^ 2 - 2 * s * σ + 2 * s + σ ^ 2 - 2 * σ + 1) / (σ ^ 2 * (σ - 1) ^ 2)
    let P1Re := (s + 1) * (σ - 2) / (σ * (σ - 1))
    let P0Re := (-(kk * rk) ^ 2 * ω ^ 2 - Alm) / (σ ^ 2 * U) +
      ((ω * (r₁ ^ 2 + (kk * rk) ^ 2 * σ ^ 2)) ^ 2 -
        2 * rk * (1 + kk ^ 2) * (kk * rk) * m * ω * r₁ * σ ^ 3 + (kk * rk) ^ 2 * m ^ 2 * σ ^ 4) /
        (rk ^ 2 * B ^ 2 * U ^ 2 * σ ^ 4);
    (Alm * kk ^ 2 - Alm + 4 * kk ^ 4 * rk ^ 2 * σ * ω ^ 2 - 3 * kk ^ 4 * rk ^ 2 * ω ^ 2 -
      4 * kk ^ 3 * m * rk * σ * ω + 2 * kk ^ 3 * m * rk * ω + 8 * kk ^ 2 * rk ^ 2 * σ * ω ^ 2 -
      kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s * σ + kk ^ 2 * σ - 4 * kk * m * rk * σ * ω -
      2 * kk * m * rk * ω + 4 * rk ^ 2 * σ * ω ^ 2 + 4 * rk ^ 2 * ω ^ 2 - s * σ - σ) /
      (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1)) =
    QpRe + Qre ^ 2 - Qim ^ 2 + P1Re * Qre + P0Re := by
  intro B U r₁ Qre Qim QpRe P1Re P0Re
  have hBm : kk ^ 2 - 1 ≠ 0 := fun h ↦ hB (by linear_combination -h)
  have hUm : σ - 1 ≠ 0 := fun h ↦ hU (by linear_combination -h)
  dsimp only [B, U, r₁, Qre, Qim, QpRe, P1Re, P0Re]
  field_simp [hrk0, hB, hBm, hU, hUm, hσ0]; ring

private lemma cf_hc0_im_poly (rk kk s m ω σ : ℂ) (hrk0 : rk ≠ 0)
    (hB : 1 - kk ^ 2 ≠ 0) (hU : 1 - σ ≠ 0) (hσ0 : σ ≠ 0) :
    let B := 1 - kk ^ 2; let U := 1 - σ; let r₁ := rk * (1 - kk ^ 2 * (1 - σ))
    let Qre := -(s * σ - 2 * s + σ - 1) / (σ * (σ - 1))
    let Qim := (kk ^ 4 * rk * σ ^ 2 * ω - 2 * kk ^ 4 * rk * σ * ω + kk ^ 4 * rk * ω -
      kk ^ 2 * rk * σ ^ 2 * ω + 2 * kk ^ 2 * rk * σ * ω - 2 * kk ^ 2 * rk * ω + kk * m * σ ^ 2 -
      2 * rk * σ ^ 2 * ω + rk * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1))
    let QpIm := -(kk ^ 4 * rk * σ ^ 2 * ω - 2 * kk ^ 4 * rk * σ * ω + kk ^ 4 * rk * ω -
      kk ^ 2 * rk * σ ^ 2 * ω + 2 * kk ^ 2 * rk * σ * ω + kk * m * σ ^ 2 - 2 * kk * m * σ -
      2 * rk * σ ^ 2 * ω + 4 * rk * σ * ω - rk * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1) ^ 2)
    let P1Re := (s + 1) * (σ - 2) / (σ * (σ - 1))
    let P0Im := 2 * s * ω * r₁ / (σ ^ 3 * U) + 2 * s * (kk * rk * m *
      (r₁ * σ - rk * (1 + kk ^ 2) / 2 * σ ^ 2) - rk * (1 + kk ^ 2) / 2 * ω *
      (r₁ ^ 2 - (kk * rk) ^ 2 * σ ^ 2)) / (rk ^ 2 * B ^ 2 * U ^ 2 * σ ^ 2);
    -2 * (kk ^ 4 * rk * s * σ * ω - kk ^ 4 * rk * s * ω + kk ^ 4 * rk * σ * ω -
      kk ^ 4 * rk * ω - kk ^ 2 * rk * σ * ω + kk ^ 2 * rk * ω + kk * m * σ - rk * s * σ * ω +
      rk * s * ω - 2 * rk * σ * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1)) =
    QpIm + 2 * Qre * Qim + P1Re * Qim + P0Im := by
  intro B U r₁ Qre Qim QpIm P1Re P0Im
  have hBm : kk ^ 2 - 1 ≠ 0 := fun h ↦ hB (by linear_combination -h)
  have hUm : σ - 1 ≠ 0 := fun h ↦ hU (by linear_combination -h)
  dsimp only [B, U, r₁, Qre, Qim, QpIm, P1Re, P0Im]
  field_simp [hrk0, hB, hBm, hU, hUm, hσ0]; ring

/-- Equivalence (`L1498–L1506, L1518`) between `teukolskyRadialComplexOp` and
`IsCompactCheSolOn (cfCompactCheCoeffs M a s m ω Alm)` via `r(σ) = (r_h - r_c)/σ + r_c`. -/
theorem cfCompactChe_iff_teukolskyRadialComplexOp {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) {S : Set ℂ} (hS : IsOpen S) {Z R RBar : ℂ → ℂ}
    (hZ : ∀ σ ∈ S \ {0, 1},
      let r : ℂ := (outerHorizonRadius M a - innerHorizonRadius M a) / σ +
        innerHorizonRadius M a
      Z r ≠ 0 ∧ HasDerivAt Z ((cfMuBarInf / r + cfMuBarH M a s m ω /
        (r - outerHorizonRadius M a) + cfMuBarC M a s m ω /
        (r - innerHorizonRadius M a) + cfNuBar ω) * Z r) r)
    (hEq : ∀ σ ∈ S \ {0, 1},
      let r : ℂ := (outerHorizonRadius M a - innerHorizonRadius M a) / σ +
        innerHorizonRadius M a
      R r = Z r * RBar σ) :
    (∀ r ∈ ((fun σ : ℂ ↦
        (outerHorizonRadius M a - innerHorizonRadius M a : ℂ) / σ +
          innerHorizonRadius M a) '' (S \ {0, 1})),
        DifferentiableAt ℂ R r ∧ DifferentiableAt ℂ (deriv R) r ∧
          teukolskyRadialComplexOp M a s m ω Alm R r = 0) ↔
      IsCompactCheSolOn (cfCompactCheCoeffs M a s m ω Alm) RBar S := by
  let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
  let κ := kerrSpinRatio M a
  obtain ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, h2M, hrc_eq, _, hohC, _, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  let yScale : ℂ := (rh : ℂ) - (rc : ℂ); let yShift : ℂ := (rc : ℂ)
  have hy : yScale ≠ 0 := by
    dsimp only [yScale]; rw [hrc_eq]
    rw [show (rh : ℂ) - rh * κ ^ 2 = rh * (1 - κ ^ 2) by ring]
    exact mul_ne_zero hrh0 h1κ
  let S₀ : Set ℂ := S \ {0, 1}
  have hS₀_open : IsOpen S₀ := hS.sdiff (Set.toFinite _).isClosed
  have h0_not : (0 : ℂ) ∉ S₀ := fun h ↦ h.2 (by simp)
  let q : ℂ → ℂ := fun r ↦ cfMuBarInf / r + cfMuBarH M a s m ω / (r - rh) +
    cfMuBarC M a s m ω / (r - rc) + cfNuBar ω
  let q' : ℂ → ℂ := fun r ↦ -cfMuBarInf / r ^ 2 - cfMuBarH M a s m ω / (r - rh) ^ 2 -
    cfMuBarC M a s m ω / (r - rc) ^ 2
  have ha2C : (a : ℂ) ^ 2 = (κ * rh) ^ 2 := by rw [ha_eq]
  have haC : (a : ℂ) = κ * rh := ha_eq
  have hM_eq : (M : ℂ) = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
  have hyScale_eq : yScale = rh * (1 - κ ^ 2) := by dsimp [yScale]; rw [hrc_eq]; ring
  have hκm1 : (kerrSpinRatio M a : ℂ) ^ 2 - 1 ≠ 0 := fun h ↦ h1κ (by linear_combination -h)
  have hden (σ : ℂ) (hσ : σ ∈ S₀) : σ ≠ 0 ∧ σ - 1 ≠ 0 ∧ 1 - σ ≠ 0 := by
    have hσ0 : σ ≠ 0 := fun h ↦ hσ.2 (by simp [h])
    have hσ1 : σ ≠ 1 := fun h ↦ hσ.2 (by simp [h])
    exact ⟨hσ0, sub_ne_zero.mpr hσ1, fun h ↦ hσ1 (by linear_combination -h)⟩
  have hr_expand (σ : ℂ) (hσ0 : σ ≠ 0) : yScale / σ + yShift =
      (rh : ℂ) * (1 - κ ^ 2 * (1 - σ)) / σ := by
    dsimp only [yScale, yShift]; rw [hrc_eq]; field_simp [hσ0]; ring
  have hΔ_eq (σ : ℂ) (hσ0 : σ ≠ 0) :
      (yScale / σ + yShift) ^ 2 - 2 * (M : ℂ) * (yScale / σ + yShift) + (a : ℂ) ^ 2 =
        (rh : ℂ) ^ 2 * (1 - κ ^ 2) ^ 2 * (1 - σ) / σ ^ 2 := by
    rw [hr_expand σ hσ0, ha2C, hM_eq]; field_simp [hσ0]; ring
  have hS_Δ : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 ≠ 0 := fun σ hσ ↦ by
    obtain ⟨hσ0, _, h1σ⟩ := hden σ hσ
    dsimp only; rw [hΔ_eq σ hσ0]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hrh0) (pow_ne_zero 2 h1κ)) h1σ)
      (pow_ne_zero 2 hσ0)
  have hZ' : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      Z r ≠ 0 ∧ HasDerivAt Z (q r * Z r) r ∧ HasDerivAt q (q' r) r := fun σ hσ ↦ by
    obtain ⟨hσ0, _, h1σ⟩ := hden σ hσ
    obtain ⟨hZn, hZd⟩ := hZ σ hσ
    have hrrh : yScale / σ + yShift - rh ≠ 0 := by
      rw [show yScale / σ + yShift - rh = yScale * (1 - σ) / σ by
        dsimp only [yScale, yShift]; field_simp [hσ0]; ring]
      exact div_ne_zero (mul_ne_zero hy h1σ) hσ0
    have hrrc : yScale / σ + yShift - rc ≠ 0 := by
      rw [show yScale / σ + yShift - rc = yScale / σ by dsimp only [yShift]; ring]
      exact div_ne_zero hy hσ0
    refine ⟨hZn, hZd, ?_⟩
    have hd_inv (c : ℂ) (hc : yScale / σ + yShift - c ≠ 0) :
        HasDerivAt (fun x : ℂ ↦ 1 / (x - c)) (-1 / (yScale / σ + yShift - c) ^ 2)
          (yScale / σ + yShift) :=
      ((hasDerivAt_const (yScale / σ + yShift) (1 : ℂ)).div
        ((hasDerivAt_id' _).sub_const c) hc).congr_deriv (by field_simp [hc]; ring)
    have hq0 : HasDerivAt (fun x : ℂ ↦ cfMuBarInf / x)
        (-cfMuBarInf / (yScale / σ + yShift) ^ 2) (yScale / σ + yShift) := by
      simp only [cfMuBarInf_eq, zero_div, neg_zero]
      exact hasDerivAt_const _ _
    have hqh : HasDerivAt (fun x : ℂ ↦ cfMuBarH M a s m ω / (x - rh))
        (-cfMuBarH M a s m ω / (yScale / σ + yShift - rh) ^ 2) (yScale / σ + yShift) :=
      ((hd_inv (rh : ℂ) hrrh).const_mul (cfMuBarH M a s m ω)).congr_deriv
        (by field_simp [hrrh]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
    have hqc : HasDerivAt (fun x : ℂ ↦ cfMuBarC M a s m ω / (x - rc))
        (-cfMuBarC M a s m ω / (yScale / σ + yShift - rc) ^ 2) (yScale / σ + yShift) :=
      ((hd_inv (rc : ℂ) hrrc).const_mul (cfMuBarC M a s m ω)).congr_deriv
        (by field_simp [hrrc]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
    exact (((hq0.fun_add hqh).fun_add hqc).add_const (cfNuBar ω)).congr_deriv
      (by dsimp only [q']; ring)
  let hp := cfCompactCheCoeffs M a s m ω Alm
  have hc1 : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      let Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
      (hp.A₀ / (σ - hp.σ₀) + hp.A₁ / (σ - hp.σ₁) + hp.E₁ / (σ - hp.σ₂) +
          hp.E₂ / (σ - hp.σ₂) ^ 2) = 2 / σ - (yScale / σ ^ 2) * (2 * q r + P₁) := fun σ hσ ↦ by
    obtain ⟨hσ0, hσ1, h1σ⟩ := hden σ hσ
    dsimp only [hp, cfCompactCheCoeffs, q, cfMuBarInf, cfMuBarH, cfMuBarC, cfNuBar]
    rw [rfMuBarH_apply]
    simp only [sub_zero, zero_div, zero_add]
    rw [hΔ_eq σ hσ0, hr_expand σ hσ0, hyScale_eq, hM_eq, hrc_eq, hohC, hkhC]
    dsimp only [rh, κ] at hrh0 h1κ hκ2 hσ1 ⊢
    rw [show (outerHorizonRadius M a : ℂ) *
          (1 - (kerrSpinRatio M a : ℂ) ^ 2 * (1 - σ)) / σ -
          outerHorizonRadius M a =
        outerHorizonRadius M a * (1 - (kerrSpinRatio M a : ℂ) ^ 2) * (1 - σ) / σ by
        field_simp [hσ0]; ring,
      show (outerHorizonRadius M a : ℂ) *
          (1 - (kerrSpinRatio M a : ℂ) ^ 2 * (1 - σ)) / σ -
          outerHorizonRadius M a * (kerrSpinRatio M a : ℂ) ^ 2 =
        outerHorizonRadius M a * (1 - (kerrSpinRatio M a : ℂ) ^ 2) / σ by
        field_simp [hσ0]; ring,
      show (-1 + (kerrSpinRatio M a : ℂ) ^ 2) = -(1 - (kerrSpinRatio M a : ℂ) ^ 2) by ring]
    field_simp [hrh0, h1κ, hκ2, hσ0, hσ1, h1σ]; ring
  have hc0 : ∀ σ ∈ S₀, let r := yScale / σ + yShift
      let Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
      let P₀ := (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        ((ω * (r ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) / Δ
      (hp.C₀ / (σ - hp.σ₀) + hp.B₀ / (σ - hp.σ₀) ^ 2 + hp.C₁ / (σ - hp.σ₁) +
          hp.B₁ / (σ - hp.σ₁) ^ 2 + hp.D₁ / (σ - hp.σ₂) + hp.D₂ / (σ - hp.σ₂) ^ 2 +
          hp.D₃ / (σ - hp.σ₂) ^ 3 + hp.D₄ / (σ - hp.σ₂) ^ 4) =
        (yScale ^ 2 / σ ^ 4) * (q' r + q r ^ 2 + P₁ * q r + P₀) := fun σ hσ ↦ by
    obtain ⟨hσ0, hσ1, h1σ⟩ := hden σ hσ
    set rk : ℂ := (outerHorizonRadius M a : ℂ)
    set kk : ℂ := (kerrSpinRatio M a : ℂ)
    set B : ℂ := 1 - kk ^ 2; set U : ℂ := 1 - σ
    have hrk_def : rk = (outerHorizonRadius M a : ℂ) := rfl
    have hkk_def : kk = (kerrSpinRatio M a : ℂ) := rfl
    have hB_def : B = 1 - kk ^ 2 := rfl
    have hU_def : U = 1 - σ := rfl
    have hB : B ≠ 0 := h1κ; have hU : U ≠ 0 := h1σ; have hrk0 : rk ≠ 0 := hrh0
    have hκ2' : 1 + kk ^ 2 ≠ 0 := hκ2
    have hBm : kk ^ 2 - 1 ≠ 0 := hκm1
    have hUm : σ - 1 ≠ 0 := hσ1
    have hμH : cfMuBarH M a s m ω =
        (-s * B - Complex.I * rk * (1 + kk ^ 2) * ω + Complex.I * m * kk) / B := by
      dsimp only [cfMuBarH]; rw [rfMuBarH_apply, hohC, hkhC]
      field_simp [hrk0, hκ2', hB]; ring
    have hμC : cfMuBarC M a s m ω =
        ((-1 - s) * B + Complex.I * rk * (1 + kk ^ 2) * (2 - kk ^ 2) * ω -
          Complex.I * m * kk) / B := by
      dsimp only [cfMuBarC]; rw [hμH, hM_eq]
      field_simp [hB]; ring
    let r₁ : ℂ := rk * (1 - kk ^ 2 * (1 - σ))
    have hr_r1 : yScale / σ + yShift = r₁ / σ := hr_expand σ hσ0
    have hΔ_r1 : (r₁ / σ) ^ 2 - 2 * (M : ℂ) * (r₁ / σ) + (a : ℂ) ^ 2 =
        rk ^ 2 * B ^ 2 * U / σ ^ 2 := by rw [← hr_r1, hΔ_eq σ hσ0]
    let Qre : ℂ := -(s * σ - 2 * s + σ - 1) / (σ * (σ - 1))
    let Qim : ℂ := (kk ^ 4 * rk * σ ^ 2 * ω - 2 * kk ^ 4 * rk * σ * ω + kk ^ 4 * rk * ω -
      kk ^ 2 * rk * σ ^ 2 * ω + 2 * kk ^ 2 * rk * σ * ω - 2 * kk ^ 2 * rk * ω + kk * m * σ ^ 2 -
      2 * rk * σ ^ 2 * ω + rk * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1))
    have hQ : (yScale / σ ^ 2) * q (yScale / σ + yShift) = Qre + Complex.I * Qim := by
      dsimp only [q, cfMuBarInf, cfNuBar, Qre, Qim]; rw [hr_r1, hμH, hμC, hyScale_eq]
      rw [show r₁ / σ - rh = rk * B * U / σ by
          dsimp [r₁]; rw [hB_def, hU_def]; field_simp [hσ0]; ring,
        show r₁ / σ - rc = rk * B / σ by
          rw [hrc_eq]; dsimp [r₁]; rw [hB_def]; field_simp [hσ0]; ring,
        hB_def, hU_def]
      field_simp [hrk0, hB_def ▸ hB, hBm, hU_def ▸ hU, hUm, hσ0]; ring
    have hQ2 : ((yScale / σ ^ 2) * q (yScale / σ + yShift)) ^ 2 =
        (Qre ^ 2 - Qim ^ 2) + Complex.I * (2 * Qre * Qim) := by
      rw [hQ]; linear_combination (Qim ^ 2) * Complex.I_sq
    let P1Re : ℂ := (s + 1) * (σ - 2) / (σ * (σ - 1))
    have hP1 : (yScale / σ ^ 2) * (2 * ((s : ℂ) + 1) * ((yScale / σ + yShift) - M) /
        ((yScale / σ + yShift) ^ 2 - 2 * (M : ℂ) * (yScale / σ + yShift) + (a : ℂ) ^ 2)) =
        P1Re := by
      rw [hr_r1, hΔ_r1, hyScale_eq, hM_eq]; dsimp only [P1Re, r₁]
      rw [hB_def, hU_def]
      field_simp [hrk0, hB_def ▸ hB, hU_def ▸ hU, hUm, hσ0]; ring
    let QpRe : ℂ := (s * σ ^ 2 - 2 * s * σ + 2 * s + σ ^ 2 - 2 * σ + 1) / (σ ^ 2 * (σ - 1) ^ 2)
    let QpIm : ℂ := -(kk ^ 4 * rk * σ ^ 2 * ω - 2 * kk ^ 4 * rk * σ * ω + kk ^ 4 * rk * ω -
      kk ^ 2 * rk * σ ^ 2 * ω + 2 * kk ^ 2 * rk * σ * ω + kk * m * σ ^ 2 - 2 * kk * m * σ -
      2 * rk * σ ^ 2 * ω + 4 * rk * σ * ω - rk * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1) ^ 2)
    have hQp : (yScale ^ 2 / σ ^ 4) * q' (yScale / σ + yShift) = QpRe + Complex.I * QpIm := by
      dsimp only [q', cfMuBarInf, QpRe, QpIm]; rw [hr_r1, hμH, hμC, hyScale_eq]
      rw [show r₁ / σ - rh = rk * B * U / σ by
          dsimp [r₁]; rw [hB_def, hU_def]; field_simp [hσ0]; ring,
        show r₁ / σ - rc = rk * B / σ by
          rw [hrc_eq]; dsimp [r₁]; rw [hB_def]; field_simp [hσ0]; ring,
        hB_def, hU_def]
      field_simp [hrk0, hB_def ▸ hB, hBm, hU_def ▸ hU, hUm, hσ0]; ring
    let P0Re : ℂ := (-(kk * rk) ^ 2 * ω ^ 2 - Alm) / (σ ^ 2 * U) +
      ((ω * (r₁ ^ 2 + (kk * rk) ^ 2 * σ ^ 2)) ^ 2 -
        2 * rk * (1 + kk ^ 2) * (kk * rk) * m * ω * r₁ * σ ^ 3 + (kk * rk) ^ 2 * m ^ 2 * σ ^ 4) /
        (rk ^ 2 * B ^ 2 * U ^ 2 * σ ^ 4)
    let P0Im : ℂ := 2 * s * ω * r₁ / (σ ^ 3 * U) + 2 * s * (kk * rk * m *
      (r₁ * σ - rk * (1 + kk ^ 2) / 2 * σ ^ 2) - rk * (1 + kk ^ 2) / 2 * ω *
      (r₁ ^ 2 - (kk * rk) ^ 2 * σ ^ 2)) / (rk ^ 2 * B ^ 2 * U ^ 2 * σ ^ 2)
    have hP0 : (yScale ^ 2 / σ ^ 4) * ((2 * Complex.I * s * ω * (yScale / σ + yShift) -
        (a : ℂ) ^ 2 * ω ^ 2 - Alm + ((ω * ((yScale / σ + yShift) ^ 2 + (a : ℂ) ^ 2)) ^ 2 -
          4 * (M : ℂ) * a * m * ω * (yScale / σ + yShift) + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * ((yScale / σ + yShift) - M) -
            M * ω * ((yScale / σ + yShift) ^ 2 - a ^ 2))) /
          ((yScale / σ + yShift) ^ 2 - 2 * (M : ℂ) * (yScale / σ + yShift) + (a : ℂ) ^ 2)) /
          ((yScale / σ + yShift) ^ 2 - 2 * (M : ℂ) * (yScale / σ + yShift) + (a : ℂ) ^ 2)) =
        P0Re + Complex.I * P0Im := by
      rw [hr_r1, hΔ_r1, hyScale_eq, ha2C, haC, hM_eq]
      dsimp only [P0Re, P0Im]; rw [hB_def, hU_def]
      field_simp [hrk0, hB_def ▸ hB, hU_def ▸ hU, hσ0]; ring
    have hL : (hp.C₀ / (σ - hp.σ₀) + hp.B₀ / (σ - hp.σ₀) ^ 2 + hp.C₁ / (σ - hp.σ₁) +
        hp.B₁ / (σ - hp.σ₁) ^ 2 + hp.D₁ / (σ - hp.σ₂) + hp.D₂ / (σ - hp.σ₂) ^ 2 +
        hp.D₃ / (σ - hp.σ₂) ^ 3 + hp.D₄ / (σ - hp.σ₂) ^ 4) =
        ((Alm * kk ^ 2 - Alm + 4 * kk ^ 4 * rk ^ 2 * σ * ω ^ 2 - 3 * kk ^ 4 * rk ^ 2 * ω ^ 2 -
          4 * kk ^ 3 * m * rk * σ * ω + 2 * kk ^ 3 * m * rk * ω + 8 * kk ^ 2 * rk ^ 2 * σ * ω ^ 2 -
          kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s * σ + kk ^ 2 * σ - 4 * kk * m * rk * σ * ω -
          2 * kk * m * rk * ω + 4 * rk ^ 2 * σ * ω ^ 2 + 4 * rk ^ 2 * ω ^ 2 - s * σ - σ) /
          (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1))) +
        Complex.I * (-2 * (kk ^ 4 * rk * s * σ * ω - kk ^ 4 * rk * s * ω + kk ^ 4 * rk * σ * ω -
          kk ^ 4 * rk * ω - kk ^ 2 * rk * σ * ω + kk ^ 2 * rk * ω + kk * m * σ - rk * s * σ * ω +
          rk * s * ω - 2 * rk * σ * ω) / (σ ^ 2 * (kk ^ 2 - 1) * (σ - 1))) := by
      dsimp only [hp, cfCompactCheCoeffs]; simp only [sub_zero, zero_div, zero_add, add_zero]
      rw [hohC, hkhC, ← hrk_def, ← hkk_def, hB_def]
      rw [show (-1 + kk ^ 2) = kk ^ 2 - 1 by ring, show (1 - kk ^ 2) = -(kk ^ 2 - 1) by ring]
      field_simp [hrk0, hκ2', hBm, hUm, hσ0]
      ring_nf
    let Δσ := (yScale / σ + yShift) ^ 2 - 2 * (M : ℂ) * (yScale / σ + yShift) + (a : ℂ) ^ 2
    let P₁σ := 2 * ((s : ℂ) + 1) * ((yScale / σ + yShift) - M) / Δσ
    let P₀σ := (2 * Complex.I * s * ω * (yScale / σ + yShift) - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
      ((ω * ((yScale / σ + yShift) ^ 2 + (a : ℂ) ^ 2)) ^ 2 -
        4 * (M : ℂ) * a * m * ω * (yScale / σ + yShift) + (a : ℂ) ^ 2 * m ^ 2 +
        2 * Complex.I * s * ((a : ℂ) * m * ((yScale / σ + yShift) - M) -
          M * ω * ((yScale / σ + yShift) ^ 2 - a ^ 2))) / Δσ) / Δσ
    have hRhs : yScale ^ 2 / σ ^ 4 *
        (q' (yScale / σ + yShift) + q (yScale / σ + yShift) ^ 2 + P₁σ * q (yScale / σ + yShift) +
          P₀σ) = (QpRe + Qre ^ 2 - Qim ^ 2 + P1Re * Qre + P0Re) +
          Complex.I * (QpIm + 2 * Qre * Qim + P1Re * Qim + P0Im) := by
      have h1 : yScale ^ 2 / σ ^ 4 *
          (q' (yScale / σ + yShift) + q (yScale / σ + yShift) ^ 2 +
            P₁σ * q (yScale / σ + yShift) + P₀σ) =
          (yScale ^ 2 / σ ^ 4 * q' (yScale / σ + yShift)) +
            ((yScale / σ ^ 2) * q (yScale / σ + yShift)) ^ 2 +
            ((yScale / σ ^ 2) * P₁σ) * ((yScale / σ ^ 2) * q (yScale / σ + yShift)) +
            (yScale ^ 2 / σ ^ 4) * P₀σ := by ring
      rw [h1, hQp, hQ2, hP1, hP0, hQ]; ring
    change _ = yScale ^ 2 / σ ^ 4 *
      (q' (yScale / σ + yShift) + q (yScale / σ + yShift) ^ 2 +
        P₁σ * q (yScale / σ + yShift) + P₀σ)
    rw [hL, hRhs]
    exact congrArg₂ (· + Complex.I * ·)
      (cf_hc0_re_poly rk kk s m ω Alm σ hrk0 (hB_def ▸ hB) (hU_def ▸ hU) hσ0)
      (cf_hc0_im_poly rk kk s m ω σ hrk0 (hB_def ▸ hB) (hU_def ▸ hU) hσ0)
  have hS_set : S \ {(cfCompactCheCoeffs M a s m ω Alm).σ₀,
      (cfCompactCheCoeffs M a s m ω Alm).σ₁, (cfCompactCheCoeffs M a s m ω Alm).σ₂} = S₀ := by
    simp only [cfCompactCheCoeffs_σ₀, cfCompactCheCoeffs_σ₁, cfCompactCheCoeffs_σ₂, S₀]
    ext x; simp [or_comm]
  rw [isCompactCheSolOn_iff, hS_set]
  exact mobius_log_ode_equiv (M := M) (a := a) (s := s) (m := m) (ω := ω) (Alm := Alm)
    hy hS₀_open h0_not hS_Δ hZ' hEq hc1 hc0

/-- Exact radial power-product decomposition in Cauchy fixing (`eq:Z_Hyp`, `eq:Z_coeff_Cauchy`,
`L1518`) for `0 < σ < 1`, with `μ̄_∞ = 0`, `μ̄_h = rfMuBarH`, `μ̄_c = -μ̄_h - 1 + 2iMω - 2s`. -/
theorem cfZBar_eq_pow_prod {M a lam s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hlam : 0 < lam) (ω : ℂ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let r := cfR M a σ
    let c : ℂ := (((rh - rc) / lam : ℝ) : ℂ) *
      Complex.exp (-2 * Complex.I * M * ω * Real.log (rh - rc) - Complex.I * ω * rc)
    c ≠ 0 ∧ cfZBar M a lam s m ω σ = c * (r : ℂ) ^ cfMuBarInf *
      ((r : ℂ) - rh) ^ cfMuBarH M a s m ω * ((r : ℂ) - rc) ^ cfMuBarC M a s m ω *
      Complex.exp (cfNuBar ω * r) := by
  intro rh rc r c
  obtain ⟨hrh, _, h1κ, hκ2, _, _, hrc_eq, _, _, _, hkh⟩ := cf_real_rates hM ha ha0
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hr_eq : r = (rh - rc) / σ + rc := cfR_apply M a σ
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hr_gt : rh < r := by
    dsimp only [rh, rc] at hr_eq hlt ⊢; rw [hr_eq]
    have h1 : rh - rc < (rh - rc) / σ := lt_div_iff₀ hσ0 |>.mpr (by nlinarith)
    linarith
  have hrh_sub : 0 < r - rh := sub_pos.mpr hr_gt
  have hrc_sub : 0 < r - rc := sub_pos.mpr (hlt.trans hr_gt)
  have hrc_diff : 0 < rh - rc := sub_pos.mpr hlt
  have hΔ_pos := kerrHorizonPoly_pos_of_gt_outerHorizonRadius
    ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) hr_gt
  have hΔ_eq : kerrHorizonPoly M a r = (r - rh) * (r - rc) :=
    kerrHorizonPoly_eq_mul_roots ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) r
  have hlog_σ : Real.log σ = Real.log (rh - rc) - Real.log (r - rc) := by
    have hσ_eq : σ = (rh - rc) / (r - rc) := by
      rw [hr_eq, add_sub_cancel_right, div_div_eq_mul_div, mul_div_cancel_left₀ _ hrc_diff.ne']
    rw [hσ_eq, Real.log_div hrc_diff.ne' hrc_sub.ne']
  have hlog_1σ : Real.log (1 - σ) = Real.log (r - rh) - Real.log (r - rc) := by
    have h1σ_eq : 1 - σ = (r - rh) / (r - rc) := by
      rw [hr_eq, add_sub_cancel_right]; field_simp [hσ0.ne', hrc_diff.ne']; ring
    rw [h1σ_eq, Real.log_div hrh_sub.ne' hrc_sub.ne']
  have hpowΔ : ((kerrHorizonPoly M a r : ℝ) : ℂ) ^ (-s : ℂ) =
      Complex.exp ((-s : ℂ) * Real.log (r - rh) + (-s : ℂ) * Real.log (r - rc)) := by
    rw [cpow_cexp_log hΔ_pos, hΔ_eq, Real.log_mul hrh_sub.ne' hrc_sub.ne']; push_cast; ring_nf
  have hΩ_eq : ((hypOmegaConf σ lam : ℝ) : ℂ) =
      (((rh - rc) / lam : ℝ) : ℂ) * Complex.exp (-1 * (Real.log (r - rc) : ℂ)) := by
    rw [hypOmegaConf_apply, show σ / lam = ((rh - rc) / lam) * Real.exp (-Real.log (r - rc)) by
      rw [Real.exp_neg, Real.exp_log hrc_sub, hr_eq, add_sub_cancel_right]
      field_simp [hrc_diff.ne', hσ0.ne', hlam.ne']]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]
  have hr_sub_rc : ((outerHorizonRadius M a : ℂ) - innerHorizonRadius M a) /
      (σ : ℂ) = (r : ℂ) - rc := by
    exact_mod_cast (show (rh - rc) / σ = r - rc by rw [hr_eq]; ring)
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hrc_diff.ne' hlam.ne'))
    (Complex.exp_ne_zero _), ?_⟩
  dsimp only [c]; rw [cfZBar_apply, hpowΔ, hΩ_eq]
  simp_rw [← Complex.ofReal_sub]
  rw [cfMuBarInf_eq, Complex.cpow_zero, mul_one, cpow_cexp_log hrh_sub, cpow_cexp_log hrc_sub]
  simp only [mul_assoc, ← Complex.exp_add]; congr 2
  simp only [cfHeight_apply, hypXH_apply, hypRhoZero_apply, cfChiBar_apply, cfMuBarH_apply,
    rfMuBarH_apply, cfMuBarC_apply, cfNuBar_apply, hlog_σ, hlog_1σ]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hkhC : (outerSurfaceGravity M a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [hkh]; positivity)
  have hsub_div : ((outerHorizonRadius M a : ℂ) / (lam : ℂ) -
      innerHorizonRadius M a / (lam : ℂ)) / (σ : ℂ) = ((r : ℂ) - rc) / lam := by
    dsimp only [rc] at hr_sub_rc ⊢; rw [← hr_sub_rc]; ring
  push_cast; dsimp only [rh, rc] at hsub_div ⊢
  rw [hsub_div]; field_simp [hlamC, hkhC]; ring

/-- Bridge from `IsCompactCheSolOn (cfCompactCheCoeffs ...)` to `teukolskyRadialOp = 0`
on `Ioi r_h` via `R(r) = Z̄_cf(cfSigmaOfR r) * R̄(cfSigmaOfR r)` (`L1470, L1500, L1518`). -/
theorem tauCeti_teukolskyRadialOp_eq_zero_of_cfCompactChe {M a s m ω : ℝ} (hM : 0 < M)
    (ha : |a| < M) (ha0 : a ≠ 0) {lam : ℝ} (hlam : 0 < lam) (Alm : ℂ)
    {R : ℝ → ℂ} {RBar : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hIS : ∀ r : ℝ, outerHorizonRadius M a < r → ((cfSigmaOfR M a r : ℝ) : ℂ) ∈ S)
    (hEq : ∀ r : ℝ, outerHorizonRadius M a < r →
      R r = cfZBar M a lam s m (ω : ℂ) (cfSigmaOfR M a r) *
        RBar ((cfSigmaOfR M a r : ℝ) : ℂ))
    (hChe : IsCompactCheSolOn (cfCompactCheCoeffs M a s m (ω : ℂ) Alm) RBar S) :
    ∀ r : ℝ, outerHorizonRadius M a < r →
      teukolskyRadialOp M a s m ω (Alm + ((a ^ 2 * ω ^ 2 - 2 * a * m * ω : ℝ) : ℂ))
        R r = 0 := by
  let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := kerr_complex_rates_setup hM ha ha0
  have hrh := outerHorizonRadius_pos hM a
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hy : (rh : ℂ) - rc ≠ 0 := by exact_mod_cast (sub_pos.mpr hlt).ne'
  let S_ext : Set ℂ := S ∩ {σ : ℂ | σ ≠ 0 ∧ rh < ((rh - rc : ℂ) / σ + rc).re}
  have hS_ext : IsOpen S_ext := by
    refine hS.inter (isOpen_iff_mem_nhds.mpr fun σ hσ ↦ ?_)
    have hcont : ContinuousAt (fun x : ℂ ↦ ((rh - rc : ℂ) / x + rc).re) σ :=
      Complex.continuous_re.continuousAt.comp
        ((continuousAt_const.div continuousAt_id hσ.1).add continuousAt_const)
    exact Filter.inter_mem (isOpen_ne.mem_nhds hσ.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hσ.2))
  have hS_ext_avoid : ∀ σ ∈ S_ext, σ ∉ ({0, 1} : Set ℂ) := by
    intro σ hσ hmem; rcases hmem with rfl | rfl
    · exact hσ.2.1 rfl
    · have hlt_re := hσ.2.2; simp at hlt_re
  let c : ℂ := (((rh - rc) / lam : ℝ) : ℂ) *
    Complex.exp (-2 * Complex.I * M * (ω : ℂ) * Real.log (rh - rc) - Complex.I * (ω : ℂ) * rc)
  have hc_ne : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_pos.mpr hlt).ne' hlam.ne'))
    (Complex.exp_ne_zero _)
  let Z : ℂ → ℂ := fun r ↦ c * r ^ cfMuBarInf *
    (r - rh) ^ cfMuBarH M a s m (ω : ℂ) * (r - rc) ^ cfMuBarC M a s m (ω : ℂ) *
    Complex.exp (cfNuBar (ω : ℂ) * r)
  let RC : ℂ → ℂ := fun r ↦ Z r * RBar (((rh - rc : ℂ)) / (r - rc))
  have hZ : ∀ σ ∈ S_ext \ {0, 1},
      let r : ℂ := (rh - rc : ℂ) / σ + rc
      Z r ≠ 0 ∧ HasDerivAt Z ((cfMuBarInf / r + cfMuBarH M a s m (ω : ℂ) / (r - rh) +
        cfMuBarC M a s m (ω : ℂ) / (r - rc) + cfNuBar (ω : ℂ)) * Z r) r := fun σ hσ ↦
    hasDerivAt_power_prod_factor c cfMuBarInf (cfMuBarH M a s m (ω : ℂ))
      (cfMuBarC M a s m (ω : ℂ)) (cfNuBar (ω : ℂ)) hrh hlt hc_ne _ hσ.1.2.2
  have hEqC : ∀ σ ∈ S_ext \ {0, 1},
      let r : ℂ := (rh - rc : ℂ) / σ + rc
      RC r = Z r * RBar σ := fun σ hσ ↦ by
    dsimp only [RC]; rw [show (rh - rc : ℂ) / (((rh - rc : ℂ) / σ + rc) - rc) = σ by
      rw [add_sub_cancel_right]; field_simp [hy, hσ.1.2.1]]
  have hChe' : IsCompactCheSolOn (cfCompactCheCoeffs M a s m (ω : ℂ) Alm) RBar S_ext := by
    rw [isCompactCheSolOn_iff, show S_ext \ {(cfCompactCheCoeffs M a s m (ω : ℂ) Alm).σ₀,
        (cfCompactCheCoeffs M a s m (ω : ℂ) Alm).σ₁,
        (cfCompactCheCoeffs M a s m (ω : ℂ) Alm).σ₂} = S_ext \ {0, 1} by
        simp only [cfCompactCheCoeffs_σ₀, cfCompactCheCoeffs_σ₁, cfCompactCheCoeffs_σ₂]
        ext x; simp [or_comm]]
    rw [isCompactCheSolOn_iff, show S \ {(cfCompactCheCoeffs M a s m (ω : ℂ) Alm).σ₀,
        (cfCompactCheCoeffs M a s m (ω : ℂ) Alm).σ₁,
        (cfCompactCheCoeffs M a s m (ω : ℂ) Alm).σ₂} = S \ {0, 1} by
        simp only [cfCompactCheCoeffs_σ₀, cfCompactCheCoeffs_σ₁, cfCompactCheCoeffs_σ₂]
        ext x; simp [or_comm]] at hChe
    exact (ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mpr fun σ hσ ↦
      (ODE.isSecondOrderLinearODESolOn_iff _ _ _ _ _).mp hChe σ ⟨hσ.1.1, hσ.2⟩
  have hC := (cfCompactChe_iff_teukolskyRadialComplexOp hM ha ha0 (ω : ℂ) Alm hS_ext hZ hEqC).mpr
    hChe'
  let U : Set ℂ := (fun σ : ℂ ↦ (rh - rc : ℂ) / σ + rc) '' (S_ext \ {0, 1})
  have hU_open : IsOpen U := by
    have hEqU : U = {r : ℂ | rh < r.re} ∩ ((fun r : ℂ ↦ (rh - rc : ℂ) / (r - rc)) ⁻¹' S) := by
      ext r; constructor
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨hσ.1.2.2, ?_⟩
        have hinv : (rh - rc : ℂ) / ((rh - rc : ℂ) / σ + rc - rc) = σ := by
          rw [add_sub_cancel_right]; field_simp [hy, hσ.1.2.1]
        simpa only [mem_preimage, hinv] using hσ.1.1
      · rintro ⟨hr_re, hr_S⟩
        have hlt_re : rh < r.re := hr_re
        have hrc_ne : r - rc ≠ 0 := fun h ↦ by
          have h1 : r.re = rc := by rw [sub_eq_zero.mp h, Complex.ofReal_re]
          linarith
        have hσ0 : (rh - rc : ℂ) / (r - rc) ≠ 0 := div_ne_zero hy hrc_ne
        have hdiv : (rh - rc : ℂ) / ((rh - rc : ℂ) / (r - rc)) + rc = r := by
          field_simp [hy, hrc_ne]; ring
        have hmem : (rh - rc : ℂ) / (r - rc) ∈ S_ext := ⟨hr_S, hσ0, by rwa [hdiv]⟩
        exact ⟨(rh - rc : ℂ) / (r - rc), ⟨hmem, hS_ext_avoid _ hmem⟩, hdiv⟩
    rw [hEqU]
    refine isOpen_iff_mem_nhds.mpr fun r hr ↦ ?_
    have hlt_re : rh < r.re := hr.1
    have hrc_ne : r - rc ≠ 0 := fun h ↦ by
      have h1 : r.re = rc := by rw [sub_eq_zero.mp h, Complex.ofReal_re]
      linarith
    have hcont : ContinuousAt (fun x : ℂ ↦ (rh - rc : ℂ) / (x - rc)) r :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) hrc_ne
    exact Filter.inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlt_re)
      (hcont.preimage_mem_nhds (hS.mem_nhds hr.2))
  have hIU : ∀ r ∈ Ioi rh, (r : ℂ) ∈ U := fun r hr ↦ by
    have hrc_ne : (r : ℂ) - rc ≠ 0 := by exact_mod_cast (sub_pos.mpr (hlt.trans hr)).ne'
    have hσ0 : (rh - rc : ℂ) / ((r : ℂ) - rc) ≠ 0 := div_ne_zero hy hrc_ne
    have hdiv : (rh - rc : ℂ) / ((rh - rc : ℂ) / ((r : ℂ) - rc)) + rc = (r : ℂ) := by
      field_simp [hy, hrc_ne]; ring
    have hmem : (rh - rc : ℂ) / ((r : ℂ) - rc) ∈ S_ext :=
      ⟨by simpa only [cfSigmaOfR_apply, Complex.ofReal_div, Complex.ofReal_sub] using hIS r hr,
        hσ0, by rwa [hdiv]⟩
    exact ⟨(rh - rc : ℂ) / ((r : ℂ) - rc), ⟨hmem, hS_ext_avoid _ hmem⟩, hdiv⟩
  have hEqR : ∀ r ∈ Ioi rh, R r = RC (r : ℂ) := fun r hr ↦ by
    have hσ0 : 0 < cfSigmaOfR M a r := by
      rw [cfSigmaOfR_apply]; exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (hlt.trans hr))
    have hσ1 : cfSigmaOfR M a r < 1 := by
      have hr' : rh < r := hr
      rw [cfSigmaOfR_apply, div_lt_one (sub_pos.mpr (hlt.trans hr))]
      dsimp only [rh, rc] at hr' ⊢; linarith
    have hcf : cfR M a (cfSigmaOfR M a r) = r :=
      (cf_gauge_identities hM ha ha0 hlam.ne').2.2.2.2.1 r (hlt.trans hr).ne'
    obtain ⟨_, hZpow⟩ := cfZBar_eq_pow_prod (s := s) (m := m) hM ha ha0 hlam (ω : ℂ) hσ0 hσ1
    rw [hcf] at hZpow
    dsimp only [RC, Z, c, rh, rc]
    rw [hEq r hr, hZpow]; simp only [cfSigmaOfR_apply, Complex.ofReal_div, Complex.ofReal_sub,
      mul_assoc]
  intro r hr
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  exact real_to_complex_radial_zero Alm hU_open hIU hEqR isOpen_Ioi hC r hr
    (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'

/-- Cauchy-fixing shifted characteristic exponents (`L1522`): `cfMuBarInf + cfMuBarH + cfMuBarC =
rfMuBarInf + rfMuBarH + rfMuBarC`, so all black-hole exterior exponents match `eq:Hyp+CharcExp`. -/
theorem cf_charExps_eq {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) (ω : ℂ) :
    blRhoHf M a s m ω - cfMuBarH M a s m ω = 0 ∧
      blRhoHp M a m ω - cfMuBarH M a s m ω =
        s + Complex.I * (ω - m * horizonAngularVelocity M a) /
          outerSurfaceGravity M a ∧
      blEtaExp M s ω true + cfMuBarInf + cfMuBarH M a s m ω + cfMuBarC M a s m ω = 0 ∧
      blEtaExp M s ω false + cfMuBarInf + cfMuBarH M a s m ω + cfMuBarC M a s m ω =
        -2 * s + 4 * Complex.I * M * ω ∧
      blSigmaExp ω true - cfNuBar ω = 0 ∧
      blSigmaExp ω false - cfNuBar ω = -2 * Complex.I * ω := by
  have hrf := rf_charExps_eq (s := s) (m := m) hM ha ha0 ω
  refine ⟨by simpa [cfMuBarH_apply] using hrf.1, by simpa [cfMuBarH_apply] using hrf.2.1,
    ?_, ?_, by simp [cfNuBar_apply], by simpa [cfNuBar_apply] using hrf.2.2.2.2.2⟩
  · simp [blEtaExp_true, cfMuBarInf_eq, cfMuBarC_apply]; ring
  · simp [blEtaExp_false, cfMuBarInf_eq, cfMuBarC_apply]; ring

/-- Failure of `SatisfiesInfRegularity` (`eq:cond_Allternative_Heun`, `L1507`) in Cauchy fixing:
condition 1 reduces to `1 + s + i(m Ω_h - ω)/κ_h - 4 i M ω = 0` and condition 4 reduces to
`C₁ = 0`, so whenever either is nonzero `cfCompactCheCoeffs` violates `SatisfiesInfRegularity`. -/
theorem cf_not_infRegular {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (ω Alm : ℂ) :
    let p := cfCompactCheCoeffs M a s m ω Alm
    (p.A₀ + p.A₁ + p.E₁ - 2 =
        1 + (s : ℂ) + Complex.I * (m * horizonAngularVelocity M a - ω) /
          outerSurfaceGravity M a - 4 * Complex.I * M * ω) ∧
      (2 * p.B₀ * p.σ₀ + 2 * p.B₁ * p.σ₁ + p.C₀ * p.σ₀ ^ 2 + p.C₁ * p.σ₁ ^ 2 +
        p.σ₂ ^ 2 * p.D₁ + 2 * p.σ₂ * p.D₂ + p.D₃ = p.C₁) ∧
      ((1 + (s : ℂ) + Complex.I * (m * horizonAngularVelocity M a - ω) /
          outerSurfaceGravity M a - 4 * Complex.I * M * ω ≠ 0 ∨ p.C₁ ≠ 0) →
        ¬ SatisfiesInfRegularity p ∧
        ∀ q : GenericCheCoeffs, q.y₀ ≠ 0 → q.y₁ ≠ 0 → compactOfGeneric q ≠ p) := by
  intro p
  have h2M : (2 * (M : ℂ)) =
      (outerHorizonRadius M a : ℂ) * (1 + kerrSpinRatio M a ^ 2) := by
    exact_mod_cast (cf_real_rates hM ha ha0).2.2.2.2.2.1
  have hc1 : p.A₀ + p.A₁ + p.E₁ - 2 =
      1 + (s : ℂ) + Complex.I * (m * horizonAngularVelocity M a - ω) /
        outerSurfaceGravity M a - 4 * Complex.I * M * ω := by
    dsimp only [p, cfCompactCheCoeffs]
    rw [mul_assoc Complex.I (outerHorizonRadius M a : ℂ) _, ← h2M]; ring
  have hc4 : 2 * p.B₀ * p.σ₀ + 2 * p.B₁ * p.σ₁ + p.C₀ * p.σ₀ ^ 2 + p.C₁ * p.σ₁ ^ 2 +
      p.σ₂ ^ 2 * p.D₁ + 2 * p.σ₂ * p.D₂ + p.D₃ = p.C₁ := by
    dsimp only [p, cfCompactCheCoeffs]; ring
  refine ⟨hc1, hc4, fun hne ↦ ?_⟩
  have hnot : ¬ SatisfiesInfRegularity p := fun hreg ↦ by
    rcases hne with h1 | h4
    · rw [hreg.1, sub_self] at hc1; exact h1 hc1.symm
    · rw [hreg.2.2.2] at hc4; exact h4 hc4.symm
  exact ⟨hnot, fun q hy₀ hy₁ heq ↦ hnot (heq ▸ compactOfGeneric_satisfiesInfRegularity q hy₀ hy₁)⟩

/-- Intended-domain non-vacuity witness for Cauchy-fixing hyperboloidal compactification on
`(M=5, a=3, s=-2, m=2, ω=1/3, A_{lm}=5, λ=1, σ=1/2, θ=π/4)`. -/
theorem cf_nonvacuity_witness :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let m : ℝ := 2
    let ω : ℂ := 1 / 3; let Alm : ℂ := 5; let lam : ℝ := 1; let σ : ℝ := 1 / 2
    let θ : ℝ := Real.pi / 4
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧ 0 < lam ∧ 0 < σ ∧ σ < 1 ∧
      cfSigmaSing M a < 0 ∧ cfR M a (cfSigmaSing M a) = 0 ∧
      ¬ SatisfiesInfRegularity (cfCompactCheCoeffs M a s m ω Alm) ∧
      (blRhoHf M a s m ω - cfMuBarH M a s m ω = 0 ∧ blSigmaExp ω true - cfNuBar ω = 0) ∧
      (∃ c ≠ 0, cfZBar M a lam s m ω σ = c * (cfR M a σ : ℂ) ^ cfMuBarInf *
        ((cfR M a σ : ℂ) - outerHorizonRadius M a) ^ cfMuBarH M a s m ω *
        ((cfR M a σ : ℂ) - innerHorizonRadius M a) ^ cfMuBarC M a s m ω *
        Complex.exp (cfNuBar ω * cfR M a σ)) ∧
      (cfLMinus M a lam 0 θ 1 = 0 ∧ cfLPlus M a lam 1 1 = 0 ∧
        Tendsto (fun t ↦ |cfLPlus M a lam t 1|) atTop atTop) := by
  intro M a s m ω Alm lam σ θ
  obtain ⟨hM, ha, ha0, hrh, _, hκ, hoh, _, hkh, _⟩ := kerrGeometry_nonvacuity_witness
  have hlam : 0 < lam := by norm_num
  have hσ0 : 0 < σ := by norm_num
  have hσ1 : σ < 1 := by norm_num
  have hgid := cf_gauge_identities hM ha ha0 hlam.ne'
  have hC1 : (cfCompactCheCoeffs M a s m ω Alm).C₁ ≠ 0 := by
    intro h
    simp only [cfCompactCheCoeffs] at h
    have hrhC : (outerHorizonRadius 5 3 : ℂ) = 9 := by rw [hrh]; push_cast; rfl
    have hκC : (kerrSpinRatio 5 3 : ℂ) = 1 / 3 := by rw [hκ]; push_cast; rfl
    have hohC : (horizonAngularVelocity 5 3 : ℂ) = 1 / 30 := by rw [hoh]; push_cast; rfl
    have hkhC : (outerSurfaceGravity 5 3 : ℂ) = 2 / 45 := by rw [hkh]; push_cast; rfl
    dsimp only [M, a, s, m, ω, Alm] at h
    rw [hrhC, hκC, hohC, hkhC] at h
    have hd1 : (-1 + (1 / 3 : ℂ) ^ 2) ≠ 0 := by norm_num
    have hd2 : (2 / 45 : ℂ) ≠ 0 := by norm_num
    field_simp [hd1, hd2] at h
    have hre := congrArg Complex.re h
    simp at hre
    norm_num at hre
  have hnot := (cf_not_infRegular hM ha ha0 ω Alm).2.2 (Or.inr hC1)
  obtain ⟨hc, hZ⟩ := cfZBar_eq_pow_prod (s := s) (m := m) hM ha ha0 hlam ω hσ0 hσ1
  have hce := cf_charExps_eq (s := s) (m := m) hM ha ha0 ω
  have htet := cf_tetrad_pushforward_and_generators (lam := lam) (θ := θ) hM ha ha0 hlam
  exact ⟨hM, ha, ha0, hlam, hσ0, hσ1, hgid.2.1.2.2, hgid.2.2.2.1, hnot.1,
    ⟨hce.1, hce.2.2.2.2.1⟩, ⟨_, hc, hZ⟩, ⟨htet.2.1.1, htet.2.2.1.1, htet.2.2.2⟩⟩

end Papers.arxiv_2411_19740


