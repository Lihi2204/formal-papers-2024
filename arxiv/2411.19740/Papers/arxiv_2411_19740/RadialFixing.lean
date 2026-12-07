module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v3), https://arxiv.org/abs/2411.19740v3, DOI:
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
# Radial-Fixing Hyperboloidal Minimal Gauge (`ρ₁ = 0`)

Formalization of Section 5.1.1 (`HypHeunC.tex` `L1342–L1460`, Figure 3 left panel) of Minucci
and Panosso Macedo (2024, `arXiv:2411.19740v3`):
- Radial-fixing gauge (`ρ₁ = 0`): conformal tetrad pushforward, horizon/null-infinity null
  generators (`σ = 0, 1, κ^{-2}`), exact repaired compact CHE coefficients, failure of
  `SatisfiesInfRegularity`, non-canonicality of the `z`-coordinate ODE (`L1402–L1404`), radial
  factor `Z̄_rf` (`L1413–L1418`), shifted characteristic exponents (`L1428–L1449`), and radial
  Teukolsky ODE equivalence.
- Note on `CompactCheCoeffs` indexing: `L1381–L1396` prints `0`-based indices `E_0, E_1` and
  `D_0..D_3`, corresponding to `1`-based `E_1, E_2` and `D_1..D_4` in `eq:CHE_compact`
  (`L456–L457`).

## Formalization Notes
* `L1380–L1390` (radial-fixing compact CHE coefficients): `A₀, A₁` print flipped signs on
  `i(m Ω_{h,c} - ω)/κ_{h,c}`, and `C₀, C₁` also fail the compactified radial Teukolsky ODE:
  disproved by `l1380_1390_printed_rf_coeffs_counterexample` and repaired in `rfCompactCheCoeffs`.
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

private lemma witness_hyp_setup :
    0 < (5 : ℝ) ∧ |(3 : ℝ)| < 5 ∧ (3 : ℝ) ≠ 0 ∧ outerHorizonRadius 5 3 = 9 ∧
      innerHorizonRadius 5 3 = 1 ∧ kerrSpinRatio 5 3 = 1 / 3 ∧
      horizonAngularVelocity 5 3 = 1 / 30 ∧ innerAngularVelocity 5 3 = 3 / 10 ∧
      outerSurfaceGravity 5 3 = 2 / 45 ∧ innerSurfaceGravity 5 3 = -2 / 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩ := kerrGeometry_nonvacuity_witness
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩


/-! ### 3. Radial Fixing Gauge (`ρ₁ = 0`, Sec. 5.1.1, `L1342–L1452`) -/

/-- Radial coordinate in the radial-fixing gauge `r(σ) = r_h / σ` (`L1351`). -/
noncomputable def rfR (M a σ : ℝ) : ℝ := outerHorizonRadius M a / σ
/-- Outgoing conformal null vector `ℓ̄_+^μ` in radial fixing (`L1356`). -/
noncomputable def rfLPlus (M a lam σ : ℝ) : Fin 4 → ℝ :=
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  ![2 * rh ^ 2 / lam ^ 2 * (1 + κ ^ 2) * (1 + κ ^ 2 * (1 - σ)),
    -rh / lam * (1 - σ) * (1 - κ ^ 2 * σ), 0, 2 * rh * κ / lam]
/-- Ingoing conformal null vector `ℓ̄_-^μ` in radial fixing (`L1359`). -/
noncomputable def rfLMinus (M a lam σ θ : ℝ) : Fin 4 → ℝ :=
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  let fac := lam ^ 2 / (rh ^ 2 * (1 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2))
  ![fac * (1 + σ + κ ^ 2 * σ), fac * (lam * σ ^ 2 / (2 * rh)), 0, 0]
/-- Radial-fixing exponent `μ̄_∞ = -1 + 4 i M ω` (`eq:Z_coeff_Radial`, `L1418`). -/
noncomputable def rfMuBarInf (M : ℝ) (ω : ℂ) : ℂ := -1 + 4 * Complex.I * M * ω
/-- Radial-fixing event-horizon exponent `μ̄_h` (`L1418`). -/
noncomputable def rfMuBarH (M a s m : ℝ) (ω : ℂ) : ℂ :=
  -s - Complex.I * (ω - m * horizonAngularVelocity M a) /
    (2 * outerSurfaceGravity M a)
/-- Radial-fixing Cauchy-horizon exponent `μ̄_c` (`L1418`). -/
noncomputable def rfMuBarC (M a s m : ℝ) (ω : ℂ) : ℂ :=
  -s - Complex.I * (ω - m * innerAngularVelocity M a) / (2 * innerSurfaceGravity M a)
/-- Radial-fixing exponential parameter `ν̄ = i ω` (`L1418`). -/
noncomputable def rfNuBar (ω : ℂ) : ℂ := Complex.I * ω
/-- Radial-fixing radial mapping factor `Z̄_rf(σ) = hypZBar 0 M a lam s m ω σ` (`L1282`). -/
noncomputable def rfZBar (M a lam s m : ℝ) (ω : ℂ) (σ : ℝ) : ℂ := hypZBar 0 M a lam s m ω σ
/-- Coordinate map `z(σ) = (1 - κ^2 σ) / ((1 - κ^2) σ)` (`L1402`). -/
noncomputable def rfZOfSigma (κ σ : ℝ) : ℝ := (1 - κ ^ 2 * σ) / ((1 - κ ^ 2) * σ)
/-- Inverse coordinate map `σ(z) = 1 / (z + κ^2 (1 - z))` (`L1402`). -/
noncomputable def rfSigmaOfZ (κ z : ℝ) : ℝ := 1 / (z + κ ^ 2 * (1 - z))

/-- Repaired exact compact CHE coefficients in radial fixing (`L1380–L1396`, `eq:CHE_compact`
indexing: `σ₀ = 1, σ₁ = κ^{-2}, σ₂ = 0`, `B₀ = B₁ = D₃ = D₄ = 0`). -/
noncomputable def rfCompactCheCoeffs (M a s m : ℝ) (ω Alm : ℂ) : CompactCheCoeffs :=
  let rh : ℂ := outerHorizonRadius M a; let κ : ℂ := kerrSpinRatio M a
  let Omh : ℂ := horizonAngularVelocity M a; let Omc : ℂ := innerAngularVelocity M a
  let kh : ℂ := outerSurfaceGravity M a; let kc : ℂ := innerSurfaceGravity M a
  { σ₀ := 1, σ₁ := κ ^ (-2 : ℤ), σ₂ := 0
    A₀ := 1 - s + Complex.I * (m * Omh - ω) / kh
    A₁ := 1 - s + Complex.I * (m * Omc - ω) / kc
    B₀ := 0, B₁ := 0
    C₀ := Complex.I * (Complex.I * Alm - 4 * Complex.I * κ ^ 4 * rh ^ 2 * ω ^ 2 +
      2 * κ ^ 4 * rh * s * ω - 2 * κ ^ 4 * rh * ω + 4 * Complex.I * κ ^ 3 * m * rh * ω -
      11 * Complex.I * κ ^ 2 * rh ^ 2 * ω ^ 2 + 2 * κ ^ 2 * rh * s * ω + Complex.I * κ ^ 2 * s -
      Complex.I * κ ^ 2 + 6 * Complex.I * κ * m * rh * ω - 2 * κ * m -
      8 * Complex.I * rh ^ 2 * ω ^ 2 + 4 * rh * ω + Complex.I * s + Complex.I) / (κ ^ 2 - 1)
    C₁ := -Complex.I * κ ^ 2 * (Complex.I * Alm * κ ^ 2 - 8 * Complex.I * κ ^ 6 * rh ^ 2 * ω ^ 2 -
      11 * Complex.I * κ ^ 4 * rh ^ 2 * ω ^ 2 + 4 * κ ^ 4 * rh * ω +
      6 * Complex.I * κ ^ 3 * m * rh * ω - 4 * Complex.I * κ ^ 2 * rh ^ 2 * ω ^ 2 +
      2 * κ ^ 2 * rh * s * ω + Complex.I * κ ^ 2 * s + Complex.I * κ ^ 2 +
      4 * Complex.I * κ * m * rh * ω - 2 * κ * m + 2 * rh * s * ω - 2 * rh * ω +
      Complex.I * s - Complex.I) / (κ ^ 2 - 1)
    E₁ := 2 * (1 + s - Complex.I * rh * (1 + κ ^ 2) * ω)
    E₂ := -2 * Complex.I * rh * ω
    D₁ := -1 - 2 * Complex.I * m * κ - κ ^ 2 - Alm * (1 + κ ^ 2) + 4 * Complex.I * rh * ω +
      rh * ω * (2 * Complex.I * κ ^ 2 * (3 + 2 * κ ^ 2) - 6 * m * (κ + κ ^ 3) +
        rh * (1 + κ ^ 2) * (8 + 11 * κ ^ 2 + 8 * κ ^ 4) * ω) - s - κ ^ 2 * s
    D₂ := -Alm + rh * ω * (-2 * m * κ + rh * (4 + 7 * κ ^ 2 + 4 * κ ^ 4) * ω -
      2 * Complex.I * (1 + κ ^ 2) * s)
    D₃ := 0, D₄ := 0 }

@[simp, grind =] theorem rfR_apply (M a σ : ℝ) :
    rfR M a σ = outerHorizonRadius M a / σ := by unfold rfR; rfl
@[simp, grind =] theorem rfLPlus_apply (M a lam σ : ℝ) (i : Fin 4) :
    rfLPlus M a lam σ i = (let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
      ![2 * rh ^ 2 / lam ^ 2 * (1 + κ ^ 2) * (1 + κ ^ 2 * (1 - σ)),
        -rh / lam * (1 - σ) * (1 - κ ^ 2 * σ), 0, 2 * rh * κ / lam] i) := by
  unfold rfLPlus; rfl
@[simp, grind =] theorem rfLMinus_apply (M a lam σ θ : ℝ) (i : Fin 4) :
    rfLMinus M a lam σ θ i = (let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
      let fac := lam ^ 2 / (rh ^ 2 * (1 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2))
      ![fac * (1 + σ + κ ^ 2 * σ), fac * (lam * σ ^ 2 / (2 * rh)), 0, 0] i) := by
  unfold rfLMinus; rfl
@[simp, grind =] theorem rfMuBarInf_apply (M : ℝ) (ω : ℂ) :
    rfMuBarInf M ω = -1 + 4 * Complex.I * M * ω := by unfold rfMuBarInf; rfl
@[simp, grind =] theorem rfMuBarH_apply (M a s m : ℝ) (ω : ℂ) :
    rfMuBarH M a s m ω = -s - Complex.I * (ω - m * horizonAngularVelocity M a) /
      (2 * outerSurfaceGravity M a) := by unfold rfMuBarH; rfl
@[simp, grind =] theorem rfMuBarC_apply (M a s m : ℝ) (ω : ℂ) :
    rfMuBarC M a s m ω = -s - Complex.I * (ω - m * innerAngularVelocity M a) /
      (2 * innerSurfaceGravity M a) := by unfold rfMuBarC; rfl
@[simp, grind =] theorem rfNuBar_apply (ω : ℂ) : rfNuBar ω = Complex.I * ω := by
  unfold rfNuBar; rfl
@[simp, grind =] theorem rfZBar_apply (M a lam s m : ℝ) (ω : ℂ) (σ : ℝ) :
    rfZBar M a lam s m ω σ = hypZBar 0 M a lam s m ω σ := by unfold rfZBar; rfl
@[simp, grind =] theorem rfZOfSigma_apply (κ σ : ℝ) :
    rfZOfSigma κ σ = (1 - κ ^ 2 * σ) / ((1 - κ ^ 2) * σ) := by unfold rfZOfSigma; rfl
@[simp, grind =] theorem rfSigmaOfZ_apply (κ z : ℝ) :
    rfSigmaOfZ κ z = 1 / (z + κ ^ 2 * (1 - z)) := by unfold rfSigmaOfZ; rfl

@[simp, grind =] theorem rfCompactCheCoeffs_σ₀ (M a s m : ℝ) (ω Alm : ℂ) :
    (rfCompactCheCoeffs M a s m ω Alm).σ₀ = 1 := by unfold rfCompactCheCoeffs; rfl
@[simp, grind =] theorem rfCompactCheCoeffs_σ₁ (M a s m : ℝ) (ω Alm : ℂ) :
    (rfCompactCheCoeffs M a s m ω Alm).σ₁ = (kerrSpinRatio M a : ℂ) ^ (-2 : ℤ) := by
  unfold rfCompactCheCoeffs; rfl
@[simp, grind =] theorem rfCompactCheCoeffs_σ₂ (M a s m : ℝ) (ω Alm : ℂ) :
    (rfCompactCheCoeffs M a s m ω Alm).σ₂ = 0 := by unfold rfCompactCheCoeffs; rfl

/-- Radial-fixing coordinate reduction: `hypR 0 = rfR`, `hypSigmaC 0 = κ^{-2}`, and `r(σ) ≠ 0`,
`r(σ) → 0` as `σ → ∞` (`L1345–L1353`). -/
theorem rf_gauge_identities {M a lam : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hlam : lam ≠ 0) :
    (∀ σ, hypR 0 M a lam σ = rfR M a σ) ∧
      hypSigmaC 0 M a lam = kerrSpinRatio M a ^ (-2 : ℤ) ∧
      (∀ σ ≠ 0, rfR M a σ ≠ 0) ∧ Tendsto (rfR M a) atTop (𝓝 0) := by
  obtain ⟨hrh, hκ, _, _, _, _, _, _, _, _, _⟩ := kerr_real_rates hM ha ha0
  refine ⟨fun σ ↦ ?_, ?_, fun σ hσ ↦ ?_, ?_⟩
  · rcases eq_or_ne σ 0 with rfl | hσ; · simp [hypR_apply, rfR_apply]
    · rw [hypR_apply, hypRho_apply, hypRhoZero_apply, rfR_apply]; field_simp [hlam]; ring
  · rw [hypSigmaC_apply]; simp [zpow_neg]
  · rw [rfR_apply]; exact div_ne_zero hrh.ne' hσ
  · rw [show rfR M a = fun x ↦ outerHorizonRadius M a / x from funext (rfR_apply M a)]
    exact (tendsto_const_nhds (x := outerHorizonRadius M a)).div_atTop tendsto_id

/-- Conformal tetrad pushforward + boost (`L1257, L1262`) equals `rfLPlus`/`rfLMinus`
(`L1356–L1359`) on `0 < σ < 1`, and horizon/null-infinity generator verification
(`σ = 0, 1, κ^{-2}`, `L1363–L1376`). -/
theorem rf_tetrad_pushforward_and_generators {M a lam θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hlam : 0 < lam) :
    (∀ σ : ℝ, 0 < σ → σ < 1 →
      let r := rfR M a σ; let Ω := hypOmegaConf σ lam; let ζ := hypBoostZeta M a σ lam r
      let dH_dr := -σ ^ 2 / outerHorizonRadius M a * deriv (hypHeightMinGauge 0 M a lam) σ
      let dχ_dr := -σ ^ 2 / outerHorizonRadius M a * deriv (hypChiBar 0 M a lam) σ
      let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
        ![1 / lam, dH_dr, 0, 0], ![0, -σ ^ 2 / outerHorizonRadius M a, 0, 0],
        ![0, 0, 1, 0], ![0, dχ_dr, 0, 1]]
      (ζ / Ω) • (J *ᵥ kinnersleyLPlus M a r) = rfLPlus M a lam σ ∧
        (ζ * Ω)⁻¹ • (J *ᵥ kinnersleyLMinus M a r θ) = rfLMinus M a lam σ θ) ∧
    (rfLMinus M a lam 0 θ 1 = 0 ∧ rfLMinus M a lam 0 θ 0 ≠ 0 ∧ rfLPlus M a lam 0 1 ≠ 0) ∧
    (rfLPlus M a lam 1 1 = 0 ∧ rfLPlus M a lam 1 0 ≠ 0 ∧ rfLMinus M a lam 1 θ 1 ≠ 0) ∧
    (rfLPlus M a lam (kerrSpinRatio M a ^ (-2 : ℤ)) 1 = 0 ∧
      rfLPlus M a lam (kerrSpinRatio M a ^ (-2 : ℤ)) 0 ≠ 0 ∧
      rfLMinus M a lam (kerrSpinRatio M a ^ (-2 : ℤ)) θ 1 ≠ 0) := by
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  obtain ⟨hrh, hκ, h1κ, hκ2, ha_eq, h2M, hrc_eq, hoc, hoh, hkc, hkh⟩ :=
    kerr_real_rates hM ha ha0
  have hsc : hypSigmaC 0 M a lam = κ ^ (-2 : ℤ) := (rf_gauge_identities hM ha ha0 hlam.ne').2.1
  have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  refine ⟨fun σ hσ0 hσ1 ↦ ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · let r := rfR M a σ
    have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
    have h1κσ : 0 < 1 - κ ^ 2 * σ := by nlinarith [h1κ]
    have hd_inf : HasDerivAt (hypXInfty 0 M a lam)
        (-(rh / lam) / σ ^ 2 - 2 * M / lam / σ) σ := by
      rw [show hypXInfty 0 M a lam = fun t ↦ (rh / lam) / t - (2 * M / lam) * Real.log t from
        funext fun t ↦ by rw [hypXInfty_apply, hypRhoZero_apply]; dsimp only [rh]; ring]
      exact (((hasDerivAt_const σ (rh / lam)).div (hasDerivAt_id' σ) hσ0.ne').congr_deriv
        (by ring)).sub ((Real.hasDerivAt_log hσ0.ne').const_mul _)
    have hd_h : HasDerivAt (hypXH M a lam) (-1 / (2 * lam * outerSurfaceGravity M a) /
        (1 - σ)) σ := by
      rw [show hypXH M a lam = fun t ↦ 1 / (2 * lam * outerSurfaceGravity M a) *
        Real.log (1 - t) from funext fun t ↦ by simp [hypXH_apply]]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) σ :=
        ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).congr_deriv (by ring)
      exact ((hsub.log h1σ.ne').const_mul _).congr_deriv (by ring)
    have hd_c : HasDerivAt (hypXC 0 M a lam) (-κ ^ 2 / (2 * lam * innerSurfaceGravity M a) /
        (1 - κ ^ 2 * σ)) σ := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - κ ^ 2 * t) (-κ ^ 2) σ :=
        ((hasDerivAt_const σ (1 : ℝ)).fun_sub ((hasDerivAt_id' σ).const_mul (κ ^ 2))).congr_deriv
          (by ring)
      have heq : hypXC 0 M a lam = fun t ↦ 1 / (2 * lam * innerSurfaceGravity M a) *
          Real.log (1 - κ ^ 2 * t) := funext fun t ↦ by
        rw [hypXC_apply, hsc, zpow_neg, zpow_two, div_inv_eq_mul]; ring_nf
      rw [heq]; exact ((hsub.log h1κσ.ne').const_mul _).congr_deriv (by ring)
    have hd_H : deriv (hypHeightMinGauge 0 M a lam) σ =
        -(-(rh / lam) / σ ^ 2 - 2 * M / lam / σ) +
          -1 / (2 * lam * outerSurfaceGravity M a) / (1 - σ) +
          -κ ^ 2 / (2 * lam * innerSurfaceGravity M a) / (1 - κ ^ 2 * σ) := by
      rw [show hypHeightMinGauge 0 M a lam = fun t ↦ -hypXInfty 0 M a lam t +
        hypXH M a lam t + hypXC 0 M a lam t from funext (hypHeightMinGauge_apply 0 M a lam)]
      exact ((hd_inf.neg.add hd_h).add hd_c).deriv
    have hd_chi : deriv (hypChiBar 0 M a lam) σ =
        -(horizonAngularVelocity M a / (2 * outerSurfaceGravity M a) / (1 - σ) +
          κ ^ 2 * innerAngularVelocity M a / (2 * innerSurfaceGravity M a) / (1 - κ ^ 2 * σ)) := by
      have hsub1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - σ)) σ :=
        (((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).congr_deriv (by ring)).log
          h1σ.ne'
      have hsub2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - κ ^ 2 * t)) (-κ ^ 2 / (1 - κ ^ 2 * σ)) σ :=
        ((((hasDerivAt_const σ (1 : ℝ)).fun_sub ((hasDerivAt_id' σ).const_mul (κ ^ 2))).congr_deriv
          (by ring)).log h1κσ.ne')
      have heq : hypChiBar 0 M a lam = fun t ↦ horizonAngularVelocity M a /
          (2 * outerSurfaceGravity M a) * Real.log (1 - t) + innerAngularVelocity M a /
          (2 * innerSurfaceGravity M a) * Real.log (1 - κ ^ 2 * t) := funext fun t ↦ by
        rw [hypChiBar_apply, hsc, zpow_neg, zpow_two, div_inv_eq_mul]; ring_nf
      rw [heq]; exact ((hsub1.const_mul _).add (hsub2.const_mul _)).deriv.trans (by ring)
    have hr_gt : rh < r := by
      dsimp only [r, rh]; rw [rfR_apply, lt_div_iff₀ hσ0]; exact mul_lt_of_lt_one_right hrh hσ1
    have hΔ_eq : kerrHorizonPoly M a r = rh ^ 2 * (1 - σ) * (1 - κ ^ 2 * σ) / σ ^ 2 := by
      rw [kerrHorizonPoly_eq_mul_roots ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) r,
        hrc_eq]; dsimp only [r, rh, κ]; rw [rfR_apply]; field_simp [hσ0.ne']
    have hΔ_ne : kerrHorizonPoly M a r ≠ 0 := by rw [hΔ_eq]; positivity
    have hSig_eq : kerrRadialSigma a r θ =
        rh ^ 2 * (1 + κ ^ 2 * σ ^ 2 * Real.cos θ ^ 2) / σ ^ 2 := by
      rw [kerrRadialSigma_apply, show a ^ 2 = (κ * rh) ^ 2 by rw [ha_eq]]
      dsimp only [r, rh, κ]; rw [rfR_apply]; field_simp [hσ0.ne']
    have ha_sq : a ^ 2 = κ ^ 2 * rh ^ 2 := by rw [ha_eq]; ring
    have h1κσ' : 1 - kerrSpinRatio M a ^ 2 * σ ≠ 0 := by simpa [κ] using h1κσ.ne'
    have h1κσ'' : 1 - σ * kerrSpinRatio M a ^ 2 ≠ 0 := by simpa [κ, mul_comm] using h1κσ.ne'
    have hSig_den' : 1 + kerrSpinRatio M a ^ 2 * σ ^ 2 * Real.cos θ ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩ <;> refine fin4_ext ?_ ?_ ?_ ?_ <;>
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, kinnersleyLPlus_0, kinnersleyLPlus_1,
        kinnersleyLPlus_2, kinnersleyLPlus_3, kinnersleyLMinus_0, kinnersleyLMinus_1,
        kinnersleyLMinus_2, kinnersleyLMinus_3, rfLPlus_apply, rfLMinus_apply, hypBoostZeta_apply,
        hypOmegaConf_apply, add_zero, zero_mul, zero_add]
    · rw [hd_H, hΔ_eq, h2M, ha_sq, hkh, hkc]; dsimp only [r, rh, κ]; rw [rfR_apply]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', hκ, h1κ.ne', hκ2.ne', h1σ.ne', h1κσ', h1κσ'']; ring
    · rw [hΔ_eq]; dsimp only [rh, κ]; field_simp [hlam.ne', hσ0.ne', hrh.ne']
    · ring
    · rw [show a / kerrHorizonPoly M a r = (κ * rh) / kerrHorizonPoly M a r by
        rw [← ha_eq], hd_chi, hoh, hoc, hkh, hkc, hΔ_eq]
      dsimp only [rh, κ] at h1κ hκ2 ⊢
      field_simp [hlam.ne', hσ0.ne', hrh.ne', hκ, h1κ.ne', hκ2.ne', h1σ.ne', h1κσ', h1κσ'']; ring
    · rw [hd_H, hΔ_eq, hSig_eq, h2M, ha_sq, hkh, hkc]; dsimp only [r, rh, κ]; rw [rfR_apply]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', hκ, h1κ.ne', hκ2.ne', h1σ.ne', h1κσ', h1κσ'',
        hSig_den']; ring
    · rw [hΔ_eq, hSig_eq]; dsimp only [rh, κ]
      field_simp [hlam.ne', hσ0.ne', hrh.ne', h1σ.ne', h1κσ', h1κσ'', hSig_den']
    · ring
    · rw [show a / (2 * kerrRadialSigma a r θ) = (κ * rh) / (2 * kerrRadialSigma a r θ) by
        rw [← ha_eq], hd_chi, hoh, hoc, hkh, hkc, hΔ_eq, hSig_eq]
      dsimp only [rh, κ] at h1κ hκ2 ⊢
      field_simp [hlam.ne', hσ0.ne', hrh.ne', hκ, h1κ.ne', hκ2.ne', h1σ.ne', h1κσ', h1κσ'',
        hSig_den']; ring
  · simp [rfLMinus_apply]
  · simp only [rfLMinus_apply, vec4_0]; positivity
  · simp only [rfLPlus_apply, vec4_1]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hrh.ne') hlam.ne') (by norm_num))
      (by norm_num)
  · simp [rfLPlus_apply]
  · simp only [rfLPlus_apply, vec4_0]; positivity
  · simp only [rfLMinus_apply, vec4_1]; positivity
  · simp only [rfLPlus_apply, vec4_1, zpow_neg, zpow_two]
    rw [← sq, mul_inv_cancel₀ (pow_ne_zero 2 hκ), sub_self, mul_zero]
  · simp only [rfLPlus_apply, vec4_0, zpow_neg, zpow_two]
    have hpos : 0 < 1 + kerrSpinRatio M a ^ 2 * (1 - (kerrSpinRatio M a *
        kerrSpinRatio M a)⁻¹) := by
      rw [show 1 + kerrSpinRatio M a ^ 2 * (1 - (kerrSpinRatio M a * kerrSpinRatio M a)⁻¹) = κ ^ 2
        by dsimp only [κ]; field_simp [hκ]; ring]
      exact hκ2_pos
    exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hpos.ne'
  · simp only [rfLMinus_apply, vec4_1, zpow_neg, zpow_two]; positivity

/-- Exact radial power-product decomposition
`Z̄_rf(σ) = c * r^{μ̄_∞} (r - r_h)^{μ̄_h} (r - r_c)^{μ̄_c} e^{ν̄ r}`
(`eq:Z_Hyp`, `eq:Z_coeff_Radial`, `L1413–L1418`) and derivative for `0 < σ < 1`. -/
theorem rfZBar_eq_pow_prod {M a lam s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hlam : 0 < lam) (ω : ℂ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let r := rfR M a σ
    let c : ℂ := ((rh / lam : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * M * ω * Real.log rh)
    c ≠ 0 ∧ rfZBar M a lam s m ω σ = c * (r : ℂ) ^ rfMuBarInf M ω *
      ((r : ℂ) - rh) ^ rfMuBarH M a s m ω * ((r : ℂ) - rc) ^ rfMuBarC M a s m ω *
      Complex.exp (rfNuBar ω * r) := by
  intro rh rc r c
  obtain ⟨hrh, hκ, h1κ, hκ2, _, h2M, hrc_eq, hoc, hoh, hkc, hkh⟩ := kerr_real_rates hM ha ha0
  have hsc : hypSigmaC 0 M a lam = kerrSpinRatio M a ^ (-2 : ℤ) :=
    (rf_gauge_identities hM ha ha0 hlam.ne').2.1
  have hr_eq : r = rh / σ := rfR_apply M a σ
  have hr_gt : rh < r := by
    dsimp only [rh] at hr_eq ⊢; rw [hr_eq, lt_div_iff₀ hσ0]; exact mul_lt_of_lt_one_right hrh hσ1
  have hr_pos : 0 < r := hrh.trans hr_gt
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hrh_sub : 0 < r - rh := sub_pos.mpr hr_gt
  have hrc_sub : 0 < r - rc := sub_pos.mpr (hlt.trans hr_gt)
  have hΔ_pos := kerrHorizonPoly_pos_of_gt_outerHorizonRadius
    ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) hr_gt
  have hr_div : hypR 0 M a lam σ = r := (rf_gauge_identities hM ha ha0 hlam.ne').1 σ
  have hΔ_eq : kerrHorizonPoly M a r = (r - rh) * (r - rc) :=
    kerrHorizonPoly_eq_mul_roots ((sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le) r
  obtain ⟨hsum_κ, hsum_Ω⟩ := kerr_sum_rates_complex hM ha ha0
  have hlog_σ : Real.log σ = Real.log rh - Real.log r := by
    dsimp only [rh] at hr_eq ⊢
    rw [show σ = outerHorizonRadius M a / r by rw [hr_eq]; field_simp [hrh.ne', hσ0.ne'],
      Real.log_div hrh.ne' hr_pos.ne']
  have hlog_1σ : Real.log (1 - σ) = Real.log (r - rh) - Real.log r := by
    dsimp only [rh] at hr_eq ⊢
    rw [show 1 - σ = (r - outerHorizonRadius M a) / r by
      rw [hr_eq]; field_simp [hrh.ne', hσ0.ne'], Real.log_div hrh_sub.ne' hr_pos.ne']
  have hlog_1κσ : Real.log (1 - σ / hypSigmaC 0 M a lam) = Real.log (r - rc) - Real.log r := by
    dsimp only [rh, rc] at hr_eq ⊢
    rw [hsc, zpow_neg, zpow_two, ← sq, div_inv_eq_mul,
      show 1 - σ * kerrSpinRatio M a ^ 2 = (r - innerHorizonRadius M a) / r by
        rw [hr_eq, hrc_eq]; field_simp [hrh.ne', hσ0.ne'],
      Real.log_div hrc_sub.ne' hr_pos.ne']
  have hpowΔ : ((kerrHorizonPoly M a r : ℝ) : ℂ) ^ (-s : ℂ) =
      Complex.exp ((-s : ℂ) * Real.log (r - rh) + (-s : ℂ) * Real.log (r - rc)) := by
    rw [cpow_cexp_log hΔ_pos, hΔ_eq, Real.log_mul hrh_sub.ne' hrc_sub.ne']; push_cast; ring_nf
  have hΩ_eq : ((hypOmegaConf σ lam : ℝ) : ℂ) =
      ((rh / lam : ℝ) : ℂ) * Complex.exp (-1 * (Real.log r : ℂ)) := by
    rw [hypOmegaConf_apply, show σ / lam = (rh / lam) * Real.exp (-Real.log r) by
      dsimp only [rh] at hr_eq ⊢
      rw [Real.exp_neg, Real.exp_log hr_pos, hr_eq]; field_simp [hrh.ne', hσ0.ne']]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hrh.ne' hlam.ne'))
    (Complex.exp_ne_zero _), ?_⟩
  dsimp only [c]; rw [rfZBar_apply, hypZBar_apply, hr_div, hpowΔ, hΩ_eq]
  simp_rw [← Complex.ofReal_sub]
  rw [cpow_cexp_log hr_pos, cpow_cexp_log hrh_sub, cpow_cexp_log hrc_sub]
  simp only [mul_assoc, ← Complex.exp_add]; congr 2
  simp only [hypHeightMinGauge_apply, hypXInfty_apply, hypXH_apply, hypXC_apply, hypChiBar_apply,
    hypRhoZero_apply, sub_zero, rfMuBarInf_apply, rfMuBarH_apply, rfMuBarC_apply,
    rfNuBar_apply, hlog_σ, hlog_1σ, hlog_1κσ]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hkhC : (outerSurfaceGravity M a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [hkh]; positivity)
  have hkcC : (innerSurfaceGravity M a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [hkc]; exact div_ne_zero (neg_ne_zero.mpr h1κ.ne') (by positivity))
  have hr_cexp : (outerHorizonRadius M a : ℂ) / (σ : ℂ) = r := by
    exact_mod_cast hr_eq.symm
  have hsk : (outerSurfaceGravity M a : ℂ) + innerSurfaceGravity M a =
      4 * M * outerSurfaceGravity M a * innerSurfaceGravity M a := by
    field_simp [hkhC, hkcC] at hsum_κ; linear_combination hsum_κ
  have hsO : (horizonAngularVelocity M a : ℂ) * innerSurfaceGravity M a +
      innerAngularVelocity M a * outerSurfaceGravity M a = 0 := by
    field_simp [hkhC, hkcC] at hsum_Ω; linear_combination hsum_Ω
  push_cast; dsimp only [rh, rc] at hsk hsO ⊢
  field_simp [hlamC, hkhC, hkcC]
  rw [show (outerHorizonRadius M a : ℂ) / (σ : ℂ) = r from hr_cexp]
  linear_combination (Complex.I * ω * Real.log r) * hsk -
    (Complex.I * m * Real.log r) * hsO

/-- Radial-fixing shifted characteristic exponents (`eq:Hyp+CharcExp`, `L1428–L1449`):
`ϱ̄_{H_f} = 0`, `η̄_{∞^+} = 0`, `ς̄_{∞^+} = 0`, and past/ingoing exponents. -/
theorem rf_charExps_eq {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) (ω : ℂ) :
    blRhoHf M a s m ω - rfMuBarH M a s m ω = 0 ∧
      blRhoHp M a m ω - rfMuBarH M a s m ω =
        s + Complex.I * (ω - m * horizonAngularVelocity M a) /
          outerSurfaceGravity M a ∧
      blEtaExp M s ω true + rfMuBarInf M ω + rfMuBarH M a s m ω + rfMuBarC M a s m ω = 0 ∧
      blEtaExp M s ω false + rfMuBarInf M ω + rfMuBarH M a s m ω + rfMuBarC M a s m ω =
        -2 * s + 4 * Complex.I * M * ω ∧
      blSigmaExp ω true - rfNuBar ω = 0 ∧
      blSigmaExp ω false - rfNuBar ω = -2 * Complex.I * ω := by
  obtain ⟨hsum_κ, hsum_Ω⟩ := kerr_sum_rates_complex hM ha ha0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [blRhoHf_apply, rfMuBarH_apply]; ring
  · simp [blRhoHp_apply, rfMuBarH_apply]; ring
  · simp only [blEtaExp_true, rfMuBarInf_apply, rfMuBarH_apply, rfMuBarC_apply]
    linear_combination -(Complex.I * ω) * hsum_κ + (Complex.I * m) * hsum_Ω
  · simp only [blEtaExp_false, rfMuBarInf_apply, rfMuBarH_apply, rfMuBarC_apply]
    linear_combination -(Complex.I * ω) * hsum_κ + (Complex.I * m) * hsum_Ω
  · simp [blSigmaExp_true, rfNuBar_apply]
  · simp [blSigmaExp_false, rfNuBar_apply]; ring

/-- Failure of `SatisfiesInfRegularity` (`eq:cond_Allternative_Heun`, `L1398`) in radial fixing:
condition 1 reduces to `4 i M ω = 1`, so for `4 i M ω ≠ 1` (in particular for all real `ω`)
`rfCompactCheCoeffs` violates `SatisfiesInfRegularity` and cannot equal `compactOfGeneric p`. -/
theorem rf_not_infRegular {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (ω Alm : ℂ) (hω : 4 * Complex.I * M * ω ≠ 1) :
    ¬ SatisfiesInfRegularity (rfCompactCheCoeffs M a s m ω Alm) ∧
      ∀ p : GenericCheCoeffs, p.y₀ ≠ 0 → p.y₁ ≠ 0 →
        compactOfGeneric p ≠ rfCompactCheCoeffs M a s m ω Alm := by
  have h2M := (kerr_real_rates hM ha ha0).2.2.2.2.2.1
  obtain ⟨hsum_κ, hsum_Ω⟩ := kerr_sum_rates_complex hM ha ha0
  have h2Mc : (2 * (M : ℂ)) =
      (outerHorizonRadius M a : ℂ) * (1 + kerrSpinRatio M a ^ 2) := by exact_mod_cast h2M
  have h1 : (rfCompactCheCoeffs M a s m ω Alm).A₀ + (rfCompactCheCoeffs M a s m ω Alm).A₁ +
      (rfCompactCheCoeffs M a s m ω Alm).E₁ - 2 = 2 * (1 - 4 * Complex.I * M * ω) := by
    simp only [rfCompactCheCoeffs]
    rw [mul_assoc Complex.I (outerHorizonRadius M a : ℂ) _, ← h2Mc]
    linear_combination (2 * Complex.I * m) * hsum_Ω - (2 * Complex.I * ω) * hsum_κ
  have hnot : ¬ SatisfiesInfRegularity (rfCompactCheCoeffs M a s m ω Alm) := fun hreg ↦ by
    have hsum := hreg.1; rw [hsum, sub_self] at h1
    exact hω (by linear_combination -(1 / 2 : ℂ) * h1.symm)
  exact ⟨hnot, fun p hy₀ hy₁ heq ↦ hnot (heq ▸ compactOfGeneric_satisfiesInfRegularity p hy₀ hy₁)⟩

/-- Coordinate inversion `rfZOfSigma ↔ rfSigmaOfZ`, `heunZOfR = rfZOfSigma`, and non-canonicality
of the `z`-ODE (`L1402–L1404`): when `rfMuBarInf M ω ≠ 0`, the first-order damping coefficient
has a simple pole at `z₀ = -κ^2 / (1 - κ^2)` (`σ = ∞`, `r = 0`) and cannot match any
`CanonicalCheCoeffs` on `{2, 3, 4, 5}`. -/
theorem rf_z_coord_noncanonical {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (ω : ℂ) :
    let κ := kerrSpinRatio M a
    (∀ σ ≠ 0, rfSigmaOfZ κ (rfZOfSigma κ σ) = σ) ∧
      (∀ z, z + κ ^ 2 * (1 - z) ≠ 0 → rfZOfSigma κ (rfSigmaOfZ κ z) = z) ∧
      (∀ σ ≠ 0, heunZOfR M a (rfR M a σ) = rfZOfSigma κ σ) ∧
      (∀ c : CanonicalCheCoeffs, rfMuBarInf M ω ≠ 0 → ∃ z ∈ ({2, 3, 4, 5} : Set ℂ),
        (table1CanonicalCoeffs .ppp M a s m ω 0).gamma / z +
            (table1CanonicalCoeffs .ppp M a s m ω 0).delta / (z - 1) +
            (table1CanonicalCoeffs .ppp M a s m ω 0).epsilon +
            2 * rfMuBarInf M ω / (z + (κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2)) ≠
          c.gamma / z + c.delta / (z - 1) + c.epsilon) := by
  intro κ; obtain ⟨hrh, hκ, h1κ, _, _, _, hrc_eq, _, _, _, _⟩ := kerr_real_rates hM ha ha0
  have h1κ' : 1 - κ ^ 2 ≠ 0 := h1κ.ne'
  refine ⟨fun σ hσ ↦ ?_, fun z hz ↦ ?_, fun σ hσ ↦ ?_, fun c hμ ↦ ?_⟩
  · have hden : rfZOfSigma κ σ + κ ^ 2 * (1 - rfZOfSigma κ σ) = 1 / σ := by
      rw [rfZOfSigma_apply]; field_simp [h1κ', hσ]; ring
    rw [rfSigmaOfZ_apply, hden, one_div_one_div]
  · rw [rfZOfSigma_apply, rfSigmaOfZ_apply,
      show 1 - κ ^ 2 * (1 / (z + κ ^ 2 * (1 - z))) =
        (z * (1 - κ ^ 2)) / (z + κ ^ 2 * (1 - z)) by field_simp [hz]; ring,
      show (1 - κ ^ 2) * (1 / (z + κ ^ 2 * (1 - z))) =
        (1 - κ ^ 2) / (z + κ ^ 2 * (1 - z)) by ring]
    field_simp [h1κ', hz]
  · rw [heunZOfR_apply, rfR_apply, rfZOfSigma_apply, hrc_eq]
    dsimp only [κ]; field_simp [hrh.ne', h1κ.ne', hσ]
  · set p1 := table1CanonicalCoeffs .ppp M a s m ω 0
    set z₀ : ℂ := -((κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2))
    have h1κC : (1 - (κ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1κ.ne'
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    have hz_ne0 (z : ℂ) (hz : z ∈ ({2, 3, 4, 5} : Set ℂ)) :
        z ≠ 0 ∧ z - 1 ≠ 0 ∧ z - z₀ ≠ 0 := by
      have hz0_lt0 : z₀.re ≤ 0 := by
        dsimp [z₀]; norm_cast; rw [neg_nonpos]; exact div_nonneg (sq_nonneg _) h1κ.le
      rcases hz with rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩ <;>
        · have hre := congrArg Complex.re h; simp at hre; linarith
    by_contra hAll; push Not at hAll
    have heval (z : ℂ) (hz : z ∈ ({2, 3, 4, 5} : Set ℂ)) :
        (p1.epsilon - c.epsilon) * z * (z - 1) * (z - z₀) +
          ((p1.gamma - c.gamma) * (z - 1) + (p1.delta - c.delta) * z) * (z - z₀) +
          2 * rfMuBarInf M ω * z * (z - 1) = 0 := by
      have h := hAll z hz; obtain ⟨hz0, hz1, hzz0⟩ := hz_ne0 z hz
      rw [show z + (κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2) = z - z₀ by dsimp [z₀]; ring] at h
      calc _ = ((p1.gamma / z + p1.delta / (z - 1) + p1.epsilon + 2 * rfMuBarInf M ω / (z - z₀)) -
            (c.gamma / z + c.delta / (z - 1) + c.epsilon)) * (z * (z - 1) * (z - z₀)) := by
            field_simp [hz0, hz1, hzz0]; ring
        _ = 0 := by rw [h, sub_self, zero_mul]
    have h2 := heval 2 (by simp); have h3 := heval 3 (by simp)
    have h4 := heval 4 (by simp); have h5 := heval 5 (by simp)
    have hμ0 : (2 * rfMuBarInf M ω) * z₀ * (z₀ - 1) = 0 := by
      linear_combination (-(1/6 : ℂ)) * (z₀ - 3) * (z₀ - 4) * (z₀ - 5) * h2 +
        (1/2 : ℂ) * (z₀ - 2) * (z₀ - 4) * (z₀ - 5) * h3 -
        (1/2 : ℂ) * (z₀ - 2) * (z₀ - 3) * (z₀ - 5) * h4 +
        (1/6 : ℂ) * (z₀ - 2) * (z₀ - 3) * (z₀ - 4) * h5
    have hz0_ne : z₀ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hκC) h1κC)
    have hz0_sub1 : z₀ - 1 ≠ 0 := by
      rw [show z₀ - 1 = -1 / (1 - (κ : ℂ) ^ 2) by dsimp [z₀]; field_simp [h1κC]; ring]
      exact div_ne_zero (by norm_num) h1κC
    exact hμ (by rcases mul_eq_zero.mp ((mul_eq_zero.mp hμ0).resolve_right hz0_sub1) with h | h
                 · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
                 · exact absurd h hz0_ne)

private lemma rf_hc0_re_poly (rk kk s m ω Alm σ : ℂ) (hrk0 : rk ≠ 0)
    (hB : 1 - kk ^ 2 ≠ 0) (hU : 1 - σ ≠ 0) (hD : 1 - kk ^ 2 * σ ≠ 0) (hσ0 : σ ≠ 0) :
    let B := 1 - kk ^ 2; let U := 1 - σ; let D := 1 - kk ^ 2 * σ
    let Qre := -1 / σ - s * (U + D) / (σ * U * D)
    let Qim := 2 * rk * (1 + kk ^ 2) * ω / σ + rk * ω / σ ^ 2 +
      (m * kk * σ - rk * (1 + kk ^ 2) * ω) / (σ * U * D)
    let QpRe := 1 / σ ^ 2 + s / (σ ^ 2 * U ^ 2) + s / (σ ^ 2 * D ^ 2)
    let P1Re := (s + 1) * (2 - (1 + kk ^ 2) * σ) / (σ * U * D)
    let P0Re := (-((kk * rk) ^ 2 * ω ^ 2 + Alm) * (rk ^ 2 * σ ^ 2 * U * D) +
      ((ω * (rk ^ 2 + (kk * rk) ^ 2 * σ ^ 2)) ^ 2 -
        2 * rk ^ 3 * (1 + kk ^ 2) * kk * m * ω * σ ^ 3 + (kk * rk) ^ 2 * m ^ 2 * σ ^ 4)) /
      (rk ^ 2 * σ ^ 4 * U ^ 2 * D ^ 2)
    (-Alm + 4 * kk ^ 4 * rk ^ 2 * ω ^ 2 - 4 * kk ^ 3 * m * rk * ω +
        11 * kk ^ 2 * rk ^ 2 * ω ^ 2 - kk ^ 2 * s + kk ^ 2 - 6 * kk * m * rk * ω +
        8 * rk ^ 2 * ω ^ 2 - s - 1) / (B * U) +
      kk ^ 4 * (Alm * kk ^ 2 - 8 * kk ^ 6 * rk ^ 2 * ω ^ 2 -
        11 * kk ^ 4 * rk ^ 2 * ω ^ 2 + 6 * kk ^ 3 * m * rk * ω -
        4 * kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s + kk ^ 2 + 4 * kk * m * rk * ω + s - 1) /
        (B * D) +
      (-1 - kk ^ 2 - Alm * (1 + kk ^ 2) + rk * ω * (-6 * m * (kk + kk ^ 3) +
        rk * (1 + kk ^ 2) * (8 + 11 * kk ^ 2 + 8 * kk ^ 4) * ω) - s - kk ^ 2 * s) / σ +
      (-Alm + rk * ω * (-2 * m * kk + rk * (4 + 7 * kk ^ 2 + 4 * kk ^ 4) * ω)) / σ ^ 2 =
    QpRe + Qre ^ 2 - Qim ^ 2 + P1Re * Qre + P0Re := by
  intro B U D Qre Qim QpRe P1Re P0Re
  dsimp only [B, U, D, Qre, Qim, QpRe, P1Re, P0Re]
  field_simp [hrk0, hB, hU, hD, hσ0]; ring

private lemma rf_hc0_im_poly (rk kk s m ω σ : ℂ) (hrk0 : rk ≠ 0)
    (hB : 1 - kk ^ 2 ≠ 0) (hU : 1 - σ ≠ 0) (hD : 1 - kk ^ 2 * σ ≠ 0) (hσ0 : σ ≠ 0) :
    let B := 1 - kk ^ 2; let U := 1 - σ; let D := 1 - kk ^ 2 * σ
    let Qre := -1 / σ - s * (U + D) / (σ * U * D)
    let Qim := 2 * rk * (1 + kk ^ 2) * ω / σ + rk * ω / σ ^ 2 +
      (m * kk * σ - rk * (1 + kk ^ 2) * ω) / (σ * U * D)
    let QpIm := -2 * rk * (1 + kk ^ 2) * ω / σ ^ 2 +
      (rk * (1 + kk ^ 2) * ω - m * kk) / (B * σ ^ 2 * U ^ 2) +
      (-rk * kk ^ 2 * (1 + kk ^ 2) * ω + m * kk) / (B * σ ^ 2 * D ^ 2)
    let P1Re := (s + 1) * (2 - (1 + kk ^ 2) * σ) / (σ * U * D)
    let P0Im := (2 * s * ω * rk ^ 3 * σ * U * D +
      2 * s * (kk * rk * m * (rk * σ - rk * (1 + kk ^ 2) / 2 * σ ^ 2) * σ ^ 2 -
        rk * (1 + kk ^ 2) / 2 * ω * (rk ^ 2 - (kk * rk) ^ 2 * σ ^ 2) * σ ^ 2)) /
      (rk ^ 2 * σ ^ 4 * U ^ 2 * D ^ 2)
    (2 * kk ^ 4 * rk * s * ω - 2 * kk ^ 4 * rk * ω +
        2 * kk ^ 2 * rk * s * ω - 2 * kk * m + 4 * rk * ω) / (B * U) +
      -kk ^ 4 * (4 * kk ^ 4 * rk * ω + 2 * kk ^ 2 * rk * s * ω - 2 * kk * m +
        2 * rk * s * ω - 2 * rk * ω) / (B * D) +
      (-2 * m * kk + 4 * rk * ω + rk * ω * (2 * kk ^ 2 * (3 + 2 * kk ^ 2))) / σ +
      (-2 * rk * ω * (1 + kk ^ 2) * s) / σ ^ 2 =
    QpIm + 2 * Qre * Qim + P1Re * Qim + P0Im := by
  intro B U D Qre Qim QpIm P1Re P0Im
  dsimp only [B, U, D, Qre, Qim, QpIm, P1Re, P0Im]
  field_simp [hrk0, hB, hU, hD, hσ0]; ring

/-- Exact equivalence (`L1378–L1397`): dividing `teukolskyRadialComplexOp` by `Δ σ^4 / r_h^2`
after factoring out a nowhere-zero `Z` with `rf` logarithmic derivative (`L1418`) is equivalent
on `S \ {1, κ^{-2}, 0}` to `IsCompactCheSolOn (rfCompactCheCoeffs M a s m ω Alm) RBar S`. -/
theorem rfCompactChe_iff_teukolskyRadialComplexOp {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) {S : Set ℂ} (hS : IsOpen S) {Z R RBar : ℂ → ℂ}
    (hZ : ∀ σ ∈ S \ {1, (kerrSpinRatio M a : ℂ) ^ (-2 : ℤ), 0},
      let r : ℂ := outerHorizonRadius M a / σ
      Z r ≠ 0 ∧ HasDerivAt Z ((rfMuBarInf M ω / r + rfMuBarH M a s m ω /
        (r - outerHorizonRadius M a) + rfMuBarC M a s m ω /
        (r - innerHorizonRadius M a) + rfNuBar ω) * Z r) r)
    (hEq : ∀ σ ∈ S \ {1, (kerrSpinRatio M a : ℂ) ^ (-2 : ℤ), 0},
      R (outerHorizonRadius M a / σ) = Z (outerHorizonRadius M a / σ) * RBar σ) :
    (∀ r ∈ ((fun σ : ℂ ↦ (outerHorizonRadius M a : ℂ) / σ) ''
        (S \ {1, (kerrSpinRatio M a : ℂ) ^ (-2 : ℤ), 0})),
        DifferentiableAt ℂ R r ∧ DifferentiableAt ℂ (deriv R) r ∧
          teukolskyRadialComplexOp M a s m ω Alm R r = 0) ↔
      IsCompactCheSolOn (rfCompactCheCoeffs M a s m ω Alm) RBar S := by
  let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
  obtain ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, h2M, hrc_eq, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  let S₀ : Set ℂ := S \ {1, (κ : ℂ) ^ (-2 : ℤ), 0}
  have hS₀_open : IsOpen S₀ := hS.sdiff (Set.toFinite _).isClosed
  have h0_not : (0 : ℂ) ∉ S₀ := fun h ↦ h.2 (by simp)
  let q : ℂ → ℂ := fun r ↦ rfMuBarInf M ω / r + rfMuBarH M a s m ω / (r - rh) +
    rfMuBarC M a s m ω / (r - innerHorizonRadius M a) + rfNuBar ω
  let q' : ℂ → ℂ := fun r ↦ -rfMuBarInf M ω / r ^ 2 - rfMuBarH M a s m ω / (r - rh) ^ 2 -
    rfMuBarC M a s m ω / (r - innerHorizonRadius M a) ^ 2
  have ha2C : (a : ℂ) ^ 2 = (κ * rh) ^ 2 := by rw [ha_eq]
  have haC : (a : ℂ) = κ * rh := ha_eq
  have hM_eq : (M : ℂ) = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
  have hκm1 : (kerrSpinRatio M a : ℂ) ^ 2 - 1 ≠ 0 := fun h ↦ h1κ (by linear_combination -h)
  have h1κ' : 1 - (kerrSpinRatio M a : ℂ) ^ 2 ≠ 0 := by simpa [κ] using h1κ
  have hκ2' : 1 + (kerrSpinRatio M a : ℂ) ^ 2 ≠ 0 := by simpa [κ] using hκ2
  have hzk : (κ : ℂ) ^ (-2 : ℤ) = ((κ : ℂ) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hden_of (σ : ℂ) (hσ : σ ∈ S₀) :
      σ ≠ 0 ∧ σ - 1 ≠ 0 ∧ 1 - σ ≠ 0 ∧ 1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ ≠ 0 ∧
      1 - σ * (kerrSpinRatio M a : ℂ) ^ 2 ≠ 0 ∧
      σ * (kerrSpinRatio M a : ℂ) ^ 2 - 1 ≠ 0 ∧ -1 + σ * (kerrSpinRatio M a : ℂ) ^ 2 ≠ 0 := by
    have hσ0 : σ ≠ 0 := fun h ↦ hσ.2 (by simp [h])
    have hσ1 : σ ≠ 1 := fun h ↦ hσ.2 (by simp [h])
    have hσκ : σ ≠ ((κ : ℂ) ^ 2)⁻¹ := by rw [← hzk]; exact fun h ↦ hσ.2 (by simp [h])
    have h1κσ : 1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ ≠ 0 := fun h ↦ hσκ (by
      exact eq_inv_of_mul_eq_one_left (by dsimp only [κ]; linear_combination -h))
    exact ⟨hσ0, sub_ne_zero.mpr hσ1, fun h ↦ hσ1 (by linear_combination -h), h1κσ,
      fun h ↦ h1κσ (by linear_combination h), fun h ↦ h1κσ (by linear_combination -h),
      fun h ↦ h1κσ (by linear_combination -h)⟩
  have hS_Δ : ∀ σ ∈ S₀, let r := (rh : ℂ) / σ + 0
      r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 ≠ 0 := fun σ hσ ↦ by
    obtain ⟨hσ0, _, h1σ, h1κσ, _, _, _⟩ := hden_of σ hσ
    dsimp only; rw [add_zero, ha2C, hM_eq, show ((rh : ℂ) / σ) ^ 2 - 2 * (rh * (1 + κ ^ 2) / 2) *
      ((rh : ℂ) / σ) + (κ * rh) ^ 2 = (rh : ℂ) ^ 2 * (1 - σ) * (1 - κ ^ 2 * σ) / σ ^ 2 by
      field_simp [hσ0]; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hrh0) h1σ) h1κσ)
      (pow_ne_zero 2 hσ0)
  have hZ' : ∀ σ ∈ S₀, let r := (rh : ℂ) / σ + 0
      Z r ≠ 0 ∧ HasDerivAt Z (q r * Z r) r ∧ HasDerivAt q (q' r) r := fun σ hσ ↦ by
    obtain ⟨hσ0, _, h1σ, h1κσ, _, _, _⟩ := hden_of σ hσ
    obtain ⟨hZn, hZd⟩ := hZ σ hσ
    have hr0 : (rh : ℂ) / σ ≠ 0 := div_ne_zero hrh0 hσ0
    have hrrh : (rh : ℂ) / σ - rh ≠ 0 := by
      rw [show (rh : ℂ) / σ - rh = rh * (1 - σ) / σ by field_simp [hσ0]]
      exact div_ne_zero (mul_ne_zero hrh0 h1σ) hσ0
    have hrrc : (rh : ℂ) / σ - innerHorizonRadius M a ≠ 0 := by
      rw [hrc_eq, show (rh : ℂ) / σ - rh * κ ^ 2 = rh * (1 - κ ^ 2 * σ) / σ by field_simp [hσ0]]
      exact div_ne_zero (mul_ne_zero hrh0 (by simpa [κ] using h1κσ)) hσ0
    refine ⟨by simpa only [add_zero] using hZn, by simpa only [add_zero] using hZd, ?_⟩
    rw [add_zero]
    have hd_inv (c : ℂ) (hc : (rh : ℂ) / σ - c ≠ 0) :
        HasDerivAt (fun x : ℂ ↦ 1 / (x - c)) (-1 / ((rh : ℂ) / σ - c) ^ 2) ((rh : ℂ) / σ) :=
      ((hasDerivAt_const ((rh : ℂ) / σ) (1 : ℂ)).div
        ((hasDerivAt_id' _).sub_const c) hc).congr_deriv (by field_simp [hc]; ring)
    have hq0 : HasDerivAt (fun x : ℂ ↦ rfMuBarInf M ω / x)
        (-rfMuBarInf M ω / ((rh : ℂ) / σ) ^ 2) ((rh : ℂ) / σ) :=
      ((hasDerivAt_const ((rh : ℂ) / σ) (rfMuBarInf M ω)).div (hasDerivAt_id' _) hr0).congr_deriv
        (by field_simp [hr0]; ring)
    have hqh : HasDerivAt (fun x : ℂ ↦ rfMuBarH M a s m ω / (x - rh))
        (-rfMuBarH M a s m ω / ((rh : ℂ) / σ - rh) ^ 2) ((rh : ℂ) / σ) :=
      ((hd_inv (rh : ℂ) hrrh).const_mul (rfMuBarH M a s m ω)).congr_deriv
        (by field_simp [hrrh]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
    have hqc : HasDerivAt (fun x : ℂ ↦ rfMuBarC M a s m ω / (x - innerHorizonRadius M a))
        (-rfMuBarC M a s m ω / ((rh : ℂ) / σ - innerHorizonRadius M a) ^ 2)
        ((rh : ℂ) / σ) :=
      ((hd_inv (innerHorizonRadius M a : ℂ) hrrc).const_mul
        (rfMuBarC M a s m ω)).congr_deriv (by field_simp [hrrc]) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
    exact (((hq0.fun_add hqh).fun_add hqc).add_const (rfNuBar ω)).congr_deriv
      (by dsimp only [q']; ring)
  let hp := rfCompactCheCoeffs M a s m ω Alm
  have hsub_inv (σ : ℂ) :
      σ - ((kerrSpinRatio M a : ℂ) ^ 2)⁻¹ =
        -(1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ) / (kerrSpinRatio M a : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hκ0), sub_mul, inv_mul_cancel₀ (pow_ne_zero 2 hκ0)]; ring
  have hc1 : ∀ σ ∈ S₀, let r := (rh : ℂ) / σ + 0
      let Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
      (hp.A₀ / (σ - hp.σ₀) + hp.A₁ / (σ - hp.σ₁) + hp.E₁ / (σ - hp.σ₂) +
          hp.E₂ / (σ - hp.σ₂) ^ 2) = 2 / σ - ((rh : ℂ) / σ ^ 2) * (2 * q r + P₁) := fun σ hσ ↦ by
    obtain ⟨hσ0, hσ1, h1σ, h1κσ, _, _, _⟩ := hden_of σ hσ
    dsimp only [hp, rfCompactCheCoeffs, q, rfMuBarInf, rfMuBarH, rfMuBarC, rfNuBar]
    simp only [sub_zero, add_zero]
    rw [show (kerrSpinRatio M a : ℂ) ^ (-2 : ℤ) = ((kerrSpinRatio M a : ℂ) ^ 2)⁻¹ from hzk,
      ha2C, hM_eq, hrc_eq, hohC, hocC, hkhC, hkcC]
    dsimp only [rh, κ]
    set D : ℂ := 1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ
    have hD : D ≠ 0 := h1κσ
    rw [show (outerHorizonRadius M a : ℂ) / σ - outerHorizonRadius M a =
        outerHorizonRadius M a * (1 - σ) / σ by field_simp [hσ0],
      show (outerHorizonRadius M a : ℂ) / σ -
          outerHorizonRadius M a * (kerrSpinRatio M a : ℂ) ^ 2 =
        outerHorizonRadius M a * D / σ by dsimp [D]; field_simp [hσ0],
      show ((outerHorizonRadius M a : ℂ) / σ) ^ 2 - 2 *
          (outerHorizonRadius M a * (1 + (kerrSpinRatio M a : ℂ) ^ 2) / 2) *
          (outerHorizonRadius M a / σ) +
          ((kerrSpinRatio M a : ℂ) * outerHorizonRadius M a) ^ 2 =
        (outerHorizonRadius M a : ℂ) ^ 2 * (1 - σ) * D / σ ^ 2 by
        dsimp [D]; field_simp [hσ0]; ring,
      hsub_inv σ, show 1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ = D from rfl]
    field_simp [hrh0, hκ0, h1κ', hκm1, hκ2', hσ0, hσ1, h1σ, hD]; ring
  have hc0 : ∀ σ ∈ S₀, let r := (rh : ℂ) / σ + 0
      let Δ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let P₁ := 2 * ((s : ℂ) + 1) * (r - M) / Δ
      let P₀ := (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        ((ω * (r ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) / Δ
      (hp.C₀ / (σ - hp.σ₀) + hp.B₀ / (σ - hp.σ₀) ^ 2 + hp.C₁ / (σ - hp.σ₁) +
          hp.B₁ / (σ - hp.σ₁) ^ 2 + hp.D₁ / (σ - hp.σ₂) + hp.D₂ / (σ - hp.σ₂) ^ 2 +
          hp.D₃ / (σ - hp.σ₂) ^ 3 + hp.D₄ / (σ - hp.σ₂) ^ 4) =
        ((rh : ℂ) ^ 2 / σ ^ 4) * (q' r + q r ^ 2 + P₁ * q r + P₀) := fun σ hσ ↦ by
    obtain ⟨hσ0, hσ1, h1σ, h1κσ, _, _, _⟩ := hden_of σ hσ
    set B : ℂ := 1 - (kerrSpinRatio M a : ℂ) ^ 2
    have hB : B ≠ 0 := h1κ'
    have hμH : rfMuBarH M a s m ω =
        (-s * B - Complex.I * rh * (1 + (kerrSpinRatio M a : ℂ) ^ 2) * ω +
          Complex.I * m * kerrSpinRatio M a) / B := by
      dsimp only [rfMuBarH]; rw [hohC, hkhC]; dsimp only [rh]
      field_simp [hrh0, hκ2', hB]; ring
    have hμC : rfMuBarC M a s m ω =
        (-s * B + Complex.I * rh * (kerrSpinRatio M a : ℂ) ^ 2 *
          (1 + (kerrSpinRatio M a : ℂ) ^ 2) * ω - Complex.I * m * kerrSpinRatio M a) / B := by
      dsimp only [rfMuBarC]; rw [hocC, hkcC]; dsimp only [rh]
      field_simp [hrh0, hκ0, hκ2', hB]; ring
    set U : ℂ := 1 - σ
    have hU : U ≠ 0 := h1σ
    set D : ℂ := 1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ
    have hD : D ≠ 0 := h1κσ
    set rk : ℂ := (outerHorizonRadius M a : ℂ)
    set kk : ℂ := (kerrSpinRatio M a : ℂ)
    have hB_def : B = 1 - kk ^ 2 := rfl
    have hU_def : U = 1 - σ := rfl
    have hD_def : D = 1 - kk ^ 2 * σ := rfl
    have hrk0 : rk ≠ 0 := hrh0
    have hkk0 : kk ≠ 0 := hκ0
    let Qre : ℂ := -1 / σ - (s : ℂ) * (U + D) / (σ * U * D)
    let Qim : ℂ := 2 * rk * (1 + kk ^ 2) * ω / σ + rk * ω / σ ^ 2 +
      (m * kk * σ - rk * (1 + kk ^ 2) * ω) / (σ * U * D)
    have hQ : (rk / σ ^ 2) * q ((rk : ℂ) / σ + 0) = Qre + Complex.I * Qim := by
      dsimp only [q, rfMuBarInf, rfNuBar, Qre, Qim]
      rw [hμH, hμC, add_zero, hM_eq, hrc_eq]; dsimp only [rh, κ]
      rw [show rk / σ - rk = rk * U / σ by dsimp only [U]; field_simp [hσ0],
        show rk / σ - rk * (kerrSpinRatio M a : ℂ) ^ 2 = rk * D / σ by
          dsimp only [D, kk]; field_simp [hσ0],
        hB_def, hU_def, hD_def]
      field_simp [hrk0, hB_def ▸ hB, hσ0, hU_def ▸ hU, hD_def ▸ hD]; ring
    have hQ2 : ((rk / σ ^ 2) * q ((rk : ℂ) / σ + 0)) ^ 2 =
        (Qre ^ 2 - Qim ^ 2) + Complex.I * (2 * Qre * Qim) := by
      rw [hQ]; linear_combination (Qim ^ 2) * Complex.I_sq
    have hP1 : (rk / σ ^ 2) *
        (2 * ((s : ℂ) + 1) * (((rk : ℂ) / σ + 0) - M) /
          ((((rk : ℂ) / σ + 0) ^ 2 - 2 * (M : ℂ) * ((rk : ℂ) / σ + 0) + (a : ℂ) ^ 2))) =
        ((s : ℂ) + 1) * (2 - (1 + kk ^ 2) * σ) / (σ * U * D) := by
      rw [add_zero, ha2C, hM_eq]
      rw [show (rk / σ) ^ 2 - 2 * (rk * (1 + kk ^ 2) / 2) * (rk / σ) + (kk * rk) ^ 2 =
        rk ^ 2 * U * D / σ ^ 2 by dsimp only [U, D]; field_simp [hσ0]; ring]
      field_simp [hrk0, hσ0, hU, hD]
    let QpRe : ℂ := 1 / σ ^ 2 + (s : ℂ) / (σ ^ 2 * U ^ 2) + (s : ℂ) / (σ ^ 2 * D ^ 2)
    let QpIm : ℂ := -2 * rk * (1 + kk ^ 2) * ω / σ ^ 2 +
      (rk * (1 + kk ^ 2) * ω - m * kk) / (B * σ ^ 2 * U ^ 2) +
      (-rk * kk ^ 2 * (1 + kk ^ 2) * ω + m * kk) / (B * σ ^ 2 * D ^ 2)
    have hQp : (rk ^ 2 / σ ^ 4) * q' ((rk : ℂ) / σ + 0) = QpRe + Complex.I * QpIm := by
      dsimp only [q', rfMuBarInf, QpRe, QpIm]
      rw [hμH, hμC, add_zero, hM_eq, hrc_eq]; dsimp only [rh, κ]
      rw [show rk / σ - rk = rk * U / σ by dsimp only [U]; field_simp [hσ0],
        show rk / σ - rk * (kerrSpinRatio M a : ℂ) ^ 2 = rk * D / σ by
          dsimp only [D, kk]; field_simp [hσ0]]
      field_simp [hrk0, hB, hσ0, hU, hD]; ring
    let P1Re := ((s : ℂ) + 1) * (2 - (1 + kk ^ 2) * σ) / (σ * U * D)
    let P0Re : ℂ := (-((kk * rk) ^ 2 * ω ^ 2 + Alm) * (rk ^ 2 * σ ^ 2 * U * D) +
      ((ω * (rk ^ 2 + (kk * rk) ^ 2 * σ ^ 2)) ^ 2 -
        2 * rk ^ 3 * (1 + kk ^ 2) * kk * m * ω * σ ^ 3 + (kk * rk) ^ 2 * m ^ 2 * σ ^ 4)) /
      (rk ^ 2 * σ ^ 4 * U ^ 2 * D ^ 2)
    let P0Im : ℂ := (2 * s * ω * rk ^ 3 * σ * U * D +
      2 * s * (kk * rk * m * (rk * σ - rk * (1 + kk ^ 2) / 2 * σ ^ 2) * σ ^ 2 -
        rk * (1 + kk ^ 2) / 2 * ω * (rk ^ 2 - (kk * rk) ^ 2 * σ ^ 2) * σ ^ 2)) /
      (rk ^ 2 * σ ^ 4 * U ^ 2 * D ^ 2)
    have hP0 : (rk ^ 2 / σ ^ 4) * ((2 * Complex.I * s * ω * ((rk : ℂ) / σ + 0) -
        (a : ℂ) ^ 2 * ω ^ 2 - Alm + ((ω * (((rk : ℂ) / σ + 0) ^ 2 + (a : ℂ) ^ 2)) ^ 2 -
          4 * (M : ℂ) * a * m * ω * ((rk : ℂ) / σ + 0) + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * (((rk : ℂ) / σ + 0) - M) -
            M * ω * (((rk : ℂ) / σ + 0) ^ 2 - a ^ 2))) /
          (((rk : ℂ) / σ + 0) ^ 2 - 2 * (M : ℂ) * ((rk : ℂ) / σ + 0) + (a : ℂ) ^ 2)) /
          (((rk : ℂ) / σ + 0) ^ 2 - 2 * (M : ℂ) * ((rk : ℂ) / σ + 0) + (a : ℂ) ^ 2)) =
        P0Re + Complex.I * P0Im := by
      rw [add_zero, ha2C, haC, hM_eq]; dsimp only [rh, κ, P0Re, P0Im]
      rw [show (rk / σ) ^ 2 - 2 * (rk * (1 + kk ^ 2) / 2) * (rk / σ) + (kk * rk) ^ 2 =
        rk ^ 2 * U * D / σ ^ 2 by dsimp only [U, D]; field_simp [hσ0]; ring]
      field_simp [hrk0, hσ0, hU, hD]; ring
    have hC0 : hp.C₀ / (σ - hp.σ₀) =
        ((-Alm + 4 * kk ^ 4 * rk ^ 2 * ω ^ 2 - 4 * kk ^ 3 * m * rk * ω +
          11 * kk ^ 2 * rk ^ 2 * ω ^ 2 - kk ^ 2 * s + kk ^ 2 - 6 * kk * m * rk * ω +
          8 * rk ^ 2 * ω ^ 2 - s - 1) / (B * U) +
        Complex.I * (2 * kk ^ 4 * rk * s * ω - 2 * kk ^ 4 * rk * ω +
          2 * kk ^ 2 * rk * s * ω - 2 * kk * m + 4 * rk * ω) / (B * U)) := by
      dsimp only [hp, rfCompactCheCoeffs]
      rw [show σ - 1 = -U by dsimp only [U]; ring,
        show (kerrSpinRatio M a : ℂ) ^ 2 - 1 = -B by dsimp only [B]; ring]
      field_simp [hB, hU]
      linear_combination (Alm - 4 * kk ^ 4 * rk ^ 2 * ω ^ 2 + 4 * kk ^ 3 * m * rk * ω -
        11 * kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s - kk ^ 2 + 6 * kk * m * rk * ω -
        8 * rk ^ 2 * ω ^ 2 + s + 1) * Complex.I_sq
    have hC1 : hp.C₁ / (σ - hp.σ₁) =
        (kk ^ 4 * (Alm * kk ^ 2 - 8 * kk ^ 6 * rk ^ 2 * ω ^ 2 -
          11 * kk ^ 4 * rk ^ 2 * ω ^ 2 + 6 * kk ^ 3 * m * rk * ω -
          4 * kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s + kk ^ 2 + 4 * kk * m * rk * ω + s - 1) /
          (B * D) +
        Complex.I * (-kk ^ 4 * (4 * kk ^ 4 * rk * ω + 2 * kk ^ 2 * rk * s * ω - 2 * kk * m +
          2 * rk * s * ω - 2 * rk * ω)) / (B * D)) := by
      dsimp only [hp, rfCompactCheCoeffs]
      rw [show (kerrSpinRatio M a : ℂ) ^ (-2 : ℤ) = ((kerrSpinRatio M a : ℂ) ^ 2)⁻¹ from hzk,
        hsub_inv σ, show 1 - (kerrSpinRatio M a : ℂ) ^ 2 * σ = D from rfl,
        show (kerrSpinRatio M a : ℂ) ^ 2 - 1 = -B by dsimp only [B]; ring]
      field_simp [hB, hD, hkk0]
      linear_combination -(kk ^ 2 * (Alm * kk ^ 2 - 8 * kk ^ 6 * rk ^ 2 * ω ^ 2 -
        11 * kk ^ 4 * rk ^ 2 * ω ^ 2 + 6 * kk ^ 3 * m * rk * ω -
        4 * kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s + kk ^ 2 + 4 * kk * m * rk * ω + s - 1)) *
        Complex.I_sq
    have hL : (hp.C₀ / (σ - hp.σ₀) + hp.B₀ / (σ - hp.σ₀) ^ 2 + hp.C₁ / (σ - hp.σ₁) +
        hp.B₁ / (σ - hp.σ₁) ^ 2 + hp.D₁ / (σ - hp.σ₂) + hp.D₂ / (σ - hp.σ₂) ^ 2 +
        hp.D₃ / (σ - hp.σ₂) ^ 3 + hp.D₄ / (σ - hp.σ₂) ^ 4) =
        (((-Alm + 4 * kk ^ 4 * rk ^ 2 * ω ^ 2 - 4 * kk ^ 3 * m * rk * ω +
          11 * kk ^ 2 * rk ^ 2 * ω ^ 2 - kk ^ 2 * s + kk ^ 2 - 6 * kk * m * rk * ω +
          8 * rk ^ 2 * ω ^ 2 - s - 1) / (B * U) +
          kk ^ 4 * (Alm * kk ^ 2 - 8 * kk ^ 6 * rk ^ 2 * ω ^ 2 -
            11 * kk ^ 4 * rk ^ 2 * ω ^ 2 + 6 * kk ^ 3 * m * rk * ω -
            4 * kk ^ 2 * rk ^ 2 * ω ^ 2 + kk ^ 2 * s + kk ^ 2 + 4 * kk * m * rk * ω + s - 1) /
            (B * D) +
          (-1 - kk ^ 2 - Alm * (1 + kk ^ 2) + rk * ω * (-6 * m * (kk + kk ^ 3) +
            rk * (1 + kk ^ 2) * (8 + 11 * kk ^ 2 + 8 * kk ^ 4) * ω) - s - kk ^ 2 * s) / σ +
          (-Alm + rk * ω * (-2 * m * kk + rk * (4 + 7 * kk ^ 2 + 4 * kk ^ 4) * ω)) / σ ^ 2) +
        Complex.I * ((2 * kk ^ 4 * rk * s * ω - 2 * kk ^ 4 * rk * ω +
          2 * kk ^ 2 * rk * s * ω - 2 * kk * m + 4 * rk * ω) / (B * U) +
          -kk ^ 4 * (4 * kk ^ 4 * rk * ω + 2 * kk ^ 2 * rk * s * ω - 2 * kk * m +
            2 * rk * s * ω - 2 * rk * ω) / (B * D) +
          (-2 * m * kk + 4 * rk * ω + rk * ω * (2 * kk ^ 2 * (3 + 2 * kk ^ 2))) / σ +
          (-2 * rk * ω * (1 + kk ^ 2) * s) / σ ^ 2)) := by
      rw [hC0, hC1]
      dsimp only [hp, rfCompactCheCoeffs]
      simp only [sub_zero, zero_div, add_zero]
      ring
    let Δσ := (rk / σ + 0) ^ 2 - 2 * (M : ℂ) * (rk / σ + 0) + (a : ℂ) ^ 2
    let P₁σ := 2 * ((s : ℂ) + 1) * ((rk / σ + 0) - M) / Δσ
    let P₀σ := (2 * Complex.I * s * ω * (rk / σ + 0) - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
      ((ω * ((rk / σ + 0) ^ 2 + (a : ℂ) ^ 2)) ^ 2 - 4 * (M : ℂ) * a * m * ω * (rk / σ + 0) +
        (a : ℂ) ^ 2 * m ^ 2 + 2 * Complex.I * s * ((a : ℂ) * m * ((rk / σ + 0) - M) -
          M * ω * ((rk / σ + 0) ^ 2 - a ^ 2))) / Δσ) / Δσ
    have hRhs : rk ^ 2 / σ ^ 4 *
        (q' (rk / σ + 0) + q (rk / σ + 0) ^ 2 + P₁σ * q (rk / σ + 0) + P₀σ) =
        (QpRe + Qre ^ 2 - Qim ^ 2 + P1Re * Qre + P0Re) +
          Complex.I * (QpIm + 2 * Qre * Qim + P1Re * Qim + P0Im) := by
      have h1 : rk ^ 2 / σ ^ 4 *
          (q' (rk / σ + 0) + q (rk / σ + 0) ^ 2 + P₁σ * q (rk / σ + 0) + P₀σ) =
        (rk ^ 2 / σ ^ 4 * q' (rk / σ + 0)) + ((rk / σ ^ 2) * q (rk / σ + 0)) ^ 2 +
          ((rk / σ ^ 2) * P₁σ) * ((rk / σ ^ 2) * q (rk / σ + 0)) + (rk ^ 2 / σ ^ 4) * P₀σ := by
        ring
      rw [h1, hQp, hQ2, hP1, hP0, hQ]; dsimp only [P1Re]; ring
    change _ = rk ^ 2 / σ ^ 4 *
      (q' (rk / σ + 0) + q (rk / σ + 0) ^ 2 + P₁σ * q (rk / σ + 0) + P₀σ)
    rw [hL, hRhs]
    exact congrArg₂ (· + Complex.I * ·)
      (rf_hc0_re_poly rk kk s m ω Alm σ hrk0 (hB_def ▸ hB) (hU_def ▸ hU) (hD_def ▸ hD) hσ0)
      (rf_hc0_im_poly rk kk s m ω σ hrk0 (hB_def ▸ hB) (hU_def ▸ hU) (hD_def ▸ hD) hσ0)
  rw [isCompactCheSolOn_iff, show S \ {(rfCompactCheCoeffs M a s m ω Alm).σ₀,
    (rfCompactCheCoeffs M a s m ω Alm).σ₁, (rfCompactCheCoeffs M a s m ω Alm).σ₂} = S₀ from rfl]
  have heq_main := mobius_log_ode_equiv (M := M) (a := a) (s := s) (m := m) (ω := ω) (Alm := Alm)
    hrh0 hS₀_open h0_not hS_Δ hZ' (fun σ hσ ↦ by simpa only [add_zero] using hEq σ hσ) hc1 hc0
  have hdom : (fun σ : ℂ ↦ (rh : ℂ) / σ + 0) '' S₀ = (fun σ : ℂ ↦ (rh : ℂ) / σ) '' S₀ := by
    congr 1; ext x; exact add_zero _
  rw [← hdom]; exact heq_main

/-- Bridge from `IsCompactCheSolOn (rfCompactCheCoeffs ...)` to `teukolskyRadialOp = 0`
on `Ioi r_h` via `R(r) = Z̄_rf(r_h / r) * R̄(r_h / r)` (`L1281, L1378`). -/
theorem tauCeti_teukolskyRadialOp_eq_zero_of_rfCompactChe {M a s m ω : ℝ} (hM : 0 < M)
    (ha : |a| < M) (ha0 : a ≠ 0) {lam : ℝ} (hlam : 0 < lam) (Alm : ℂ)
    {R : ℝ → ℂ} {RBar : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hIS : ∀ r : ℝ, outerHorizonRadius M a < r →
      ((outerHorizonRadius M a / r : ℝ) : ℂ) ∈ S)
    (hEq : ∀ r : ℝ, outerHorizonRadius M a < r →
      R r = rfZBar M a lam s m (ω : ℂ) (outerHorizonRadius M a / r) *
        RBar ((outerHorizonRadius M a / r : ℝ) : ℂ))
    (hChe : IsCompactCheSolOn (rfCompactCheCoeffs M a s m (ω : ℂ) Alm) RBar S) :
    ∀ r : ℝ, outerHorizonRadius M a < r →
      teukolskyRadialOp M a s m ω (Alm + ((a ^ 2 * ω ^ 2 - 2 * a * m * ω : ℝ) : ℂ))
        R r = 0 := by
  let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
  let κ := kerrSpinRatio M a
  obtain ⟨hrh0, _, _, _, _, _, hrc_eq, _, _, _, _⟩ := kerr_complex_rates_setup hM ha ha0
  have hrh := outerHorizonRadius_pos hM a
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  let S_ext : Set ℂ := S ∩ {σ : ℂ | σ ≠ 0 ∧ rh < ((rh : ℂ) / σ).re}
  have hS_ext : IsOpen S_ext := by
    refine hS.inter (isOpen_iff_mem_nhds.mpr fun σ hσ ↦ ?_)
    have hcont : ContinuousAt (fun x : ℂ ↦ ((rh : ℂ) / x).re) σ :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.div continuousAt_id hσ.1)
    exact Filter.inter_mem (isOpen_ne.mem_nhds hσ.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hσ.2))
  have hS_ext_avoid : ∀ σ ∈ S_ext, σ ∉ ({1, (κ : ℂ) ^ (-2 : ℤ), 0} : Set ℂ) := by
    intro σ hσ hmem
    rcases hmem with rfl | rfl | rfl
    · have := hσ.2.2; simp at this
    · have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero ha0 hrh.ne')
      have hdiv : (rh : ℂ) / (κ : ℂ) ^ (-2 : ℤ) = rc := by
        dsimp only [rh, rc, κ]; rw [hrc_eq, zpow_neg, zpow_two, ← sq, div_inv_eq_mul]
      have hlt_re := hσ.2.2; rw [hdiv, Complex.ofReal_re] at hlt_re; exact absurd hlt_re hlt.not_gt
    · exact hσ.2.1 rfl
  let c : ℂ := ((rh / lam : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * M * (ω : ℂ) * Real.log rh)
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hrh.ne' hlam.ne'))
    (Complex.exp_ne_zero _)
  let Z : ℂ → ℂ := fun r ↦ c * r ^ rfMuBarInf M (ω : ℂ) *
    (r - rh) ^ rfMuBarH M a s m (ω : ℂ) * (r - rc) ^ rfMuBarC M a s m (ω : ℂ) *
    Complex.exp (rfNuBar (ω : ℂ) * r)
  let RC : ℂ → ℂ := fun r ↦ Z r * RBar ((rh : ℂ) / r)
  have hZ : ∀ σ ∈ S_ext \ {1, (κ : ℂ) ^ (-2 : ℤ), 0},
      let r : ℂ := (rh : ℂ) / σ
      Z r ≠ 0 ∧ HasDerivAt Z ((rfMuBarInf M (ω : ℂ) / r +
        rfMuBarH M a s m (ω : ℂ) / (r - rh) + rfMuBarC M a s m (ω : ℂ) / (r - rc) +
        rfNuBar (ω : ℂ)) * Z r) r := fun σ hσ ↦
    hasDerivAt_power_prod_factor c (rfMuBarInf M (ω : ℂ)) (rfMuBarH M a s m (ω : ℂ))
      (rfMuBarC M a s m (ω : ℂ)) (rfNuBar (ω : ℂ)) hrh hlt hc_ne _ hσ.1.2.2
  have hEqC : ∀ σ ∈ S_ext \ {1, (κ : ℂ) ^ (-2 : ℤ), 0},
      RC ((rh : ℂ) / σ) = Z ((rh : ℂ) / σ) * RBar σ := fun σ hσ ↦ by
    dsimp only [RC, rh]; rw [show (outerHorizonRadius M a : ℂ) /
      ((outerHorizonRadius M a : ℂ) / σ) = σ by field_simp [hrh0, hσ.1.2.1]]
  have hChe' : IsCompactCheSolOn (rfCompactCheCoeffs M a s m (ω : ℂ) Alm) RBar S_ext :=
    (isCompactCheSolOn_iff _ _ _).mpr fun σ hσ ↦
      (isCompactCheSolOn_iff _ _ _).mp hChe σ ⟨hσ.1.1, hσ.2⟩
  have hC := (rfCompactChe_iff_teukolskyRadialComplexOp hM ha ha0 (ω : ℂ) Alm hS_ext hZ hEqC).mpr
    hChe'
  let U : Set ℂ := (fun σ : ℂ ↦ (rh : ℂ) / σ) '' (S_ext \ {1, (κ : ℂ) ^ (-2 : ℤ), 0})
  have hU_open : IsOpen U := by
    have hEqU : U = {r : ℂ | rh < r.re} ∩ ((fun r : ℂ ↦ (rh : ℂ) / r) ⁻¹' S) := by
      ext r; constructor
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨hσ.1.2.2, ?_⟩
        have hinv : (rh : ℂ) / ((rh : ℂ) / σ) = σ := by dsimp only [rh]; field_simp [hrh0, hσ.1.2.1]
        simpa only [mem_preimage, hinv] using hσ.1.1
      · rintro ⟨hr_re, hr_S⟩
        have hlt_re : rh < r.re := hr_re
        have hr0 : r ≠ 0 := fun h ↦ by
          rw [h, Complex.zero_re] at hlt_re; exact absurd hlt_re hrh.not_gt
        have hσ0 : (rh : ℂ) / r ≠ 0 := div_ne_zero hrh0 hr0
        have hdiv : (rh : ℂ) / ((rh : ℂ) / r) = r := by dsimp only [rh]; field_simp [hrh0, hr0]
        have hmem : (rh : ℂ) / r ∈ S_ext := ⟨hr_S, hσ0, by rwa [hdiv]⟩
        exact ⟨(rh : ℂ) / r, ⟨hmem, hS_ext_avoid _ hmem⟩, hdiv⟩
    rw [hEqU]
    refine isOpen_iff_mem_nhds.mpr fun r hr ↦ ?_
    have hlt_re : rh < r.re := hr.1
    have hr0 : r ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hlt_re; exact absurd hlt_re hrh.not_gt
    have hcont : ContinuousAt (fun x : ℂ ↦ (rh : ℂ) / x) r :=
      continuousAt_const.div continuousAt_id hr0
    exact Filter.inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlt_re)
      (hcont.preimage_mem_nhds (hS.mem_nhds hr.2))
  have hIU : ∀ r ∈ Ioi rh, (r : ℂ) ∈ U := fun r hr ↦ by
    have hr_pos : 0 < r := hrh.trans hr
    have hσ0 : (rh : ℂ) / (r : ℂ) ≠ 0 := div_ne_zero hrh0 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hdiv : (rh : ℂ) / ((rh : ℂ) / (r : ℂ)) = (r : ℂ) := by
      dsimp only [rh]; field_simp [hrh0, Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hr_re : rh < (r : ℂ).re := by simpa using hr
    have hmem : (rh : ℂ) / (r : ℂ) ∈ S_ext :=
      ⟨by simpa only [Complex.ofReal_div] using hIS r hr, hσ0, by rwa [hdiv]⟩
    exact ⟨(rh : ℂ) / (r : ℂ), ⟨hmem, hS_ext_avoid _ hmem⟩, hdiv⟩
  have hEqR : ∀ r ∈ Ioi rh, R r = RC (r : ℂ) := fun r hr ↦ by
    have hr_pos : 0 < r := hrh.trans hr
    have hσ0 : 0 < rh / r := div_pos hrh hr_pos
    have hσ1 : rh / r < 1 := (div_lt_one hr_pos).mpr hr
    have hrf : rfR M a (rh / r) = r := by
      dsimp only [rh]; rw [rfR_apply]; field_simp [hrh.ne', hr_pos.ne']
    obtain ⟨_, hZpow⟩ := rfZBar_eq_pow_prod (s := s) (m := m) hM ha ha0 hlam (ω : ℂ) hσ0 hσ1
    rw [hrf] at hZpow
    dsimp only [RC, Z, c, rh, rc]
    rw [hEq r hr, hZpow]; simp only [Complex.ofReal_div, mul_assoc]
  intro r hr
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  exact real_to_complex_radial_zero Alm hU_open hIU hEqR isOpen_Ioi hC r hr
    (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'

/-- Counterexample refuting the printed `L1380–L1390` radial-fixing `CompactCheCoeffs`
formulas `(A₀, A₁, C₀, C₁)` on `(M=5, a=3, s=-2, m=2, ω=1/3, A_{lm}=5)` at `σ = 1/2`. -/
theorem l1380_1390_printed_rf_coeffs_counterexample :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let m : ℝ := 2
    let ω : ℂ := 1 / 3; let Alm : ℂ := 5; let σ : ℂ := 1 / 2
    let rh : ℂ := outerHorizonRadius M a; let κ : ℂ := kerrSpinRatio M a
    let Omh : ℂ := horizonAngularVelocity M a; let Omc : ℂ := innerAngularVelocity M a
    let kh : ℂ := outerSurfaceGravity M a; let kc : ℂ := innerSurfaceGravity M a
    let pEx := rfCompactCheCoeffs M a s m ω Alm
    let pPr : CompactCheCoeffs :=
      { σ₀ := 1, σ₁ := κ ^ (-2 : ℤ), σ₂ := 0
        A₀ := 1 - s - Complex.I * (m * Omh - ω) / kh
        A₁ := 1 - s - Complex.I * (m * Omc - ω) / kc
        B₀ := 0, B₁ := 0
        C₀ := -κ ^ 2 * (1 + (1 - Complex.I * ω) * s + rh * κ ^ 2 * Omh * Alm) / (2 * rh * kh) +
          Complex.I * rh * κ * Omh * (-1 + 2 * κ ^ 4) * ω / kh +
          rh ^ 2 * κ ^ 3 * Omh * (4 + κ ^ 2 * (11 + 8 * κ ^ 2)) * ω ^ 2 / kh -
          m * κ ^ 2 * Omh * (Complex.I + rh * (2 + 3 * κ ^ 2) * ω) / kh
        C₁ := 1 - Alm / (-1 + κ ^ 2) - 2 * Complex.I * rh * (-2 + κ ^ 4) * ω / (-1 + κ ^ 2) +
          rh ^ 2 * (8 + κ ^ 2 * (11 + 4 * κ ^ 2)) * ω ^ 2 / (-1 + κ ^ 2) -
          m * Omc * (Complex.I + rh * (3 + 2 * κ ^ 2) * ω) / kc +
          s * (1 + Complex.I * κ ^ 2 * ω) / (2 * rh * κ ^ 2 * kc)
        E₁ := pEx.E₁, E₂ := pEx.E₂, D₁ := pEx.D₁, D₂ := pEx.D₂, D₃ := 0, D₄ := 0 }
    let c₁Ex : ℂ := pEx.A₀ / (σ - pEx.σ₀) + pEx.A₁ / (σ - pEx.σ₁) + pEx.E₁ / (σ - pEx.σ₂) +
      pEx.E₂ / (σ - pEx.σ₂) ^ 2
    let c₀Ex : ℂ := pEx.C₀ / (σ - pEx.σ₀) + pEx.C₁ / (σ - pEx.σ₁) + pEx.D₁ / (σ - pEx.σ₂) +
      pEx.D₂ / (σ - pEx.σ₂) ^ 2
    let R₁ : ℂ → ℂ := fun x ↦ (x - σ) - (c₁Ex / 2) * (x - σ) ^ 2
    let R₂ : ℂ → ℂ := fun x ↦ 1 - (c₀Ex / 2) * (x - σ) ^ 2
    (pPr.A₀ ≠ pEx.A₀ ∧ pPr.A₁ ≠ pEx.A₁ ∧ pPr.C₀ ≠ pEx.C₀ ∧ pPr.C₁ ≠ pEx.C₁) ∧
      (deriv (deriv R₁) σ + c₁Ex * deriv R₁ σ + c₀Ex * R₁ σ = 0 ∧
        deriv (deriv R₂) σ + c₁Ex * deriv R₂ σ + c₀Ex * R₂ σ = 0) ∧
      ¬ IsCompactCheSolOn pPr R₁ (Metric.ball σ (1 / 4)) ∧
      ¬ IsCompactCheSolOn pPr R₂ (Metric.ball σ (1 / 4)) := by
  intro M a s m ω Alm σ rh κ Omh Omc kh kc pEx pPr c₁Ex c₀Ex R₁ R₂
  obtain ⟨_, _, _, hrh, _, hκ, hoh, hoc, hkh, hkc⟩ := witness_hyp_setup
  have hrh' : (outerHorizonRadius M a : ℂ) = 9 := by
    dsimp only [M, a]; rw [hrh]; norm_num
  have hκ' : (kerrSpinRatio M a : ℂ) = 1 / 3 := by dsimp only [M, a]; rw [hκ]; norm_num
  have hoh' : (horizonAngularVelocity M a : ℂ) = 1 / 30 := by
    dsimp only [M, a]; rw [hoh]; norm_num
  have hoc' : (innerAngularVelocity M a : ℂ) = 3 / 10 := by dsimp only [M, a]; rw [hoc]; norm_num
  have hkh' : (outerSurfaceGravity M a : ℂ) = 2 / 45 := by
    dsimp only [M, a]; rw [hkh]; norm_num
  have hkc' : (innerSurfaceGravity M a : ℂ) = -2 / 5 := by dsimp only [M, a]; rw [hkc]; norm_num
  have hmem : σ ∈ Metric.ball σ (1 / 4) \ {pPr.σ₀, pPr.σ₁, pPr.σ₂} := by
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, pPr, zpow_neg, zpow_two]
    rw [show κ = 1 / 3 from hκ']
    push Not; refine ⟨by dsimp only [σ]; norm_num, by dsimp only [σ]; norm_num,
      by dsimp only [σ]; norm_num⟩
  have hD1 (c : ℂ) : deriv (fun x : ℂ ↦ (x - σ) - (c / 2) * (x - σ) ^ 2) σ = 1 ∧
      deriv (deriv (fun x : ℂ ↦ (x - σ) - (c / 2) * (x - σ) ^ 2)) σ = -c := by
    have hs (x : ℂ) : HasDerivAt (fun t : ℂ ↦ (t - σ) ^ 2) (2 * (x - σ)) x :=
      (((hasDerivAt_id' x).sub_const σ).pow 2).congr_deriv (by ring)
    have hev : deriv (fun t : ℂ ↦ (t - σ) - (c / 2) * (t - σ) ^ 2) = fun x ↦ 1 - c * (x - σ) :=
      funext fun x ↦ ((((hasDerivAt_id' x).sub_const σ).fun_sub ((hs x).const_mul
        (c / 2))).congr_deriv (by ring)).deriv
    have hd2 : HasDerivAt (fun x : ℂ ↦ 1 - c * (x - σ)) (-c) σ :=
      ((hasDerivAt_const σ (1 : ℂ)).fun_sub (((hasDerivAt_id' σ).sub_const σ).const_mul
        c)).congr_deriv (by ring)
    exact ⟨by rw [hev]; ring, by rw [hev, hd2.deriv]⟩
  have hD2 (c : ℂ) : deriv (fun x : ℂ ↦ 1 - (c / 2) * (x - σ) ^ 2) σ = 0 ∧
      deriv (deriv (fun x : ℂ ↦ 1 - (c / 2) * (x - σ) ^ 2)) σ = -c := by
    have hs (x : ℂ) : HasDerivAt (fun t : ℂ ↦ (t - σ) ^ 2) (2 * (x - σ)) x :=
      (((hasDerivAt_id' x).sub_const σ).pow 2).congr_deriv (by ring)
    have hev : deriv (fun t : ℂ ↦ 1 - (c / 2) * (t - σ) ^ 2) = fun x ↦ -c * (x - σ) :=
      funext fun x ↦ (((hasDerivAt_const x (1 : ℂ)).fun_sub ((hs x).const_mul
        (c / 2))).congr_deriv (by ring)).deriv
    have hd2 : HasDerivAt (fun x : ℂ ↦ -c * (x - σ)) (-c) σ :=
      (((hasDerivAt_id' σ).sub_const σ).const_mul (-c)).congr_deriv (by ring)
    exact ⟨by rw [hev]; ring, by rw [hev, hd2.deriv]⟩
  have hR₁_v : R₁ σ = 0 := by dsimp only [R₁]; ring
  have hR₂_v : R₂ σ = 1 := by dsimp only [R₂]; ring
  have hEx_vals : pEx.A₀ = 3 - 6 * Complex.I ∧ pEx.A₁ = 3 - 2 / 3 * Complex.I ∧
      pEx.C₀ = (-301 - 41 * Complex.I) / 4 ∧ pEx.C₁ = (-59 - 831 * Complex.I) / 324 := by
    dsimp only [pEx, rfCompactCheCoeffs]; rw [hrh', hκ', hoh', hoc', hkh', hkc']
    refine ⟨by dsimp only [s, m, ω, Alm]; push_cast; ring,
      by dsimp only [s, m, ω, Alm]; push_cast; ring,
      by dsimp only [s, m, ω, Alm]; push_cast; ring_nf; rw [Complex.I_sq]; ring,
      by dsimp only [s, m, ω, Alm]; push_cast; ring_nf; rw [Complex.I_sq]; ring⟩
  have hPr_vals : pPr.A₀ = 3 + 6 * Complex.I ∧ pPr.A₁ = 3 + 2 / 3 * Complex.I ∧
      pPr.C₀ = 181 / 648 - 107 / 108 * Complex.I ∧ pPr.C₁ = -281 / 4 - 1277 / 108 * Complex.I := by
    dsimp only [pPr]; rw [show rh = 9 from hrh', show κ = 1 / 3 from hκ',
      show Omh = 1 / 30 from hoh', show Omc = 3 / 10 from hoc',
      show kh = 2 / 45 from hkh', show kc = -2 / 5 from hkc']
    refine ⟨by dsimp only [s, m, ω, Alm]; push_cast; ring,
      by dsimp only [s, m, ω, Alm]; push_cast; ring,
      by dsimp only [s, m, ω, Alm]; push_cast; ring_nf,
      by dsimp only [s, m, ω, Alm]; push_cast; ring_nf⟩
  have hc_vals : c₁Ex = -176 / 17 - 1288 / 51 * Complex.I ∧
      c₀Ex = 67192 / 153 + 1696 / 17 * Complex.I := by
    dsimp only [c₁Ex, c₀Ex]; rw [hEx_vals.1, hEx_vals.2.1, hEx_vals.2.2.1, hEx_vals.2.2.2]
    dsimp only [pEx, rfCompactCheCoeffs]; rw [hrh', hκ']
    dsimp only [σ, s, m, ω, Alm]; push_cast; norm_num [zpow_neg, zpow_two]
    refine ⟨by ring, by ring⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · intro h; rw [hPr_vals.1, hEx_vals.1] at h
    have hi := congrArg Complex.im h; simp at hi; norm_num at hi
  · intro h; rw [hPr_vals.2.1, hEx_vals.2.1] at h
    have hi := congrArg Complex.im h; simp at hi; norm_num at hi
  · intro h; rw [hPr_vals.2.2.1, hEx_vals.2.2.1] at h
    have hr := congrArg Complex.re h; simp at hr; norm_num at hr
  · intro h; rw [hPr_vals.2.2.2, hEx_vals.2.2.2] at h
    have hr := congrArg Complex.re h; simp at hr; norm_num at hr
  · rw [(hD1 c₁Ex).1, (hD1 c₁Ex).2, hR₁_v]; ring
  · rw [(hD2 c₀Ex).1, (hD2 c₀Ex).2, hR₂_v]; ring
  · obtain ⟨_, _, hode⟩ := h1 σ hmem; dsimp only at hode
    rw [(hD1 c₁Ex).1, (hD1 c₁Ex).2, hR₁_v, hc_vals.1] at hode
    have hpr : pPr.A₀ / (σ - pPr.σ₀) + pPr.A₁ / (σ - pPr.σ₁) + pPr.E₁ / (σ - pPr.σ₂) +
        pPr.E₂ / (σ - pPr.σ₂) ^ 2 = -176 / 17 - 840 / 17 * Complex.I := by
      rw [hPr_vals.1, hPr_vals.2.1]; dsimp only [pPr, pEx, rfCompactCheCoeffs]
      rw [show κ = 1 / 3 from hκ', hrh', hκ']
      dsimp only [σ, s, ω]; push_cast; norm_num [zpow_neg, zpow_two]; ring
    rw [hpr] at hode; have hi := congrArg Complex.im hode; simp at hi; norm_num at hi
  · obtain ⟨_, _, hode⟩ := h2 σ hmem; dsimp only at hode
    rw [(hD2 c₀Ex).1, (hD2 c₀Ex).2, hR₂_v, hc_vals.2] at hode
    have hpr : pPr.C₀ / (σ - pPr.σ₀) + pPr.B₀ / (σ - pPr.σ₀) ^ 2 + pPr.C₁ / (σ - pPr.σ₁) +
        pPr.B₁ / (σ - pPr.σ₁) ^ 2 + pPr.D₁ / (σ - pPr.σ₂) + pPr.D₂ / (σ - pPr.σ₂) ^ 2 +
        pPr.D₃ / (σ - pPr.σ₂) ^ 3 + pPr.D₄ / (σ - pPr.σ₂) ^ 4 =
        60455 / 204 + 37792 / 459 * Complex.I := by
      rw [hPr_vals.2.2.1, hPr_vals.2.2.2]; dsimp only [pPr, pEx, rfCompactCheCoeffs]
      rw [show κ = 1 / 3 from hκ', hrh', hκ']
      dsimp only [σ, s, m, ω, Alm]; push_cast; norm_num [zpow_neg, zpow_two]; ring
    rw [hpr] at hode; have hr := congrArg Complex.re hode; simp at hr; norm_num at hr

/-- Intended-domain non-vacuity witness for radial-fixing hyperboloidal compactification on
`(M=5, a=3, s=-2, m=2, ω=1/3, A_{lm}=5, λ=1, σ=1/2, θ=π/4)`: all standing hypotheses hold
jointly and tortoise cancellation, `Z̄_rf` product decomposition, `SatisfiesInfRegularity`
failure, shifted characteristic exponents, and null generators are non-vacuous. -/
theorem rf_nonvacuity_witness :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let m : ℝ := 2
    let ω : ℂ := 1 / 3; let Alm : ℂ := 5; let lam : ℝ := 1; let σ : ℝ := 1 / 2
    let θ : ℝ := Real.pi / 4
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧ 0 < lam ∧ 0 < σ ∧ σ < 1 ∧ 4 * Complex.I * M * ω ≠ 1 ∧
      (kerrPaperTortoise M a (rfR M a σ) / lam = hypXTotal 0 M a lam σ ∧
        kerrAngularPhase M a (rfR M a σ) = hypChiBar 0 M a lam σ) ∧
      ¬ SatisfiesInfRegularity (rfCompactCheCoeffs M a s m ω Alm) ∧
      (blRhoHf M a s m ω - rfMuBarH M a s m ω = 0 ∧ blSigmaExp ω true - rfNuBar ω = 0) ∧
      (∃ c ≠ 0, rfZBar M a lam s m ω σ = c * (rfR M a σ : ℂ) ^ rfMuBarInf M ω *
        ((rfR M a σ : ℂ) - outerHorizonRadius M a) ^ rfMuBarH M a s m ω *
        ((rfR M a σ : ℂ) - innerHorizonRadius M a) ^ rfMuBarC M a s m ω *
        Complex.exp (rfNuBar ω * rfR M a σ)) ∧
      (rfLMinus M a lam 0 θ 1 = 0 ∧ rfLPlus M a lam 1 1 = 0 ∧
        rfLPlus M a lam (kerrSpinRatio M a ^ (-2 : ℤ)) 1 = 0) := by
  intro M a s m ω Alm lam σ θ
  obtain ⟨hM, ha, ha0, hrh, _, hκ, _, _, _, _⟩ := witness_hyp_setup
  have hlam : 0 < lam := by norm_num
  have hσ0 : 0 < σ := by norm_num
  have hσ1 : σ < 1 := by norm_num
  have hω : 4 * Complex.I * (M : ℂ) * ω ≠ 1 := by
    intro h; have hre := congrArg Complex.re h; simp [M, ω] at hre
  have hV : 0 < 1 - lam * (0 : ℝ) / outerHorizonRadius M a := by norm_num
  have hsc : hypSigmaC 0 M a lam = kerrSpinRatio M a ^ (-2 : ℤ) :=
    (rf_gauge_identities hM ha ha0 hlam.ne').2.1
  have hSC : 0 < 1 - σ / hypSigmaC 0 M a lam := by
    rw [hsc, hκ]; norm_num [σ, zpow_neg, zpow_two]
  have hsc_ne : hypSigmaC 0 M a lam ≠ 0 := by rw [hsc, hκ]; norm_num [zpow_neg, zpow_two]
  obtain ⟨htort, hchi⟩ := minimalGauge_tortoise_and_phase_eq hM ha ha0 hlam hσ0 hσ1 hV hSC hsc_ne
  rw [(rf_gauge_identities hM ha ha0 hlam.ne').1 σ] at htort hchi
  obtain ⟨hc, hZ⟩ := rfZBar_eq_pow_prod (s := s) (m := m) hM ha ha0 hlam ω hσ0 hσ1
  have hce := rf_charExps_eq (s := s) (m := m) hM ha ha0 ω
  have htet := rf_tetrad_pushforward_and_generators (lam := lam) (θ := θ) hM ha ha0 hlam
  exact ⟨hM, ha, ha0, hlam, hσ0, hσ1, hω, ⟨htort, hchi⟩,
    (rf_not_infRegular hM ha ha0 ω Alm hω).1, ⟨hce.1, hce.2.2.2.2.1⟩, ⟨_, hc, hZ⟩,
    ⟨htet.2.1.1, htet.2.2.1.1, htet.2.2.2.1⟩⟩

end Papers.arxiv_2411_19740
