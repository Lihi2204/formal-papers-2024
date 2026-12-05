module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Zubelli, Kuldeep Singh, Vinicius
   Albani, Ioannis Kourakis, "Travelling wave solutions of an equation of Harry Dym type arising
   in the Black-Scholes framework", arXiv:2412.19020, https://arxiv.org/abs/2412.19020. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19020.BlackScholesOperator
public import Papers.arxiv_2412_19020.SolitonSolutions
public import Papers.arxiv_2412_19020.ZeroCurvatureFHD

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# End-to-End Soliton, Zero-Curvature, and Black–Scholes Bridge for the FHD Equation

This module integrates Sections 1, 3, and 4 of Zubelli, Singh, Albani, and Kourakis,
*Travelling wave solutions of an equation of Harry Dym type arising in the Black-Scholes
framework* (`arXiv:2412.19020v2`), connecting `BlackScholesOperator`, `ZeroCurvatureFHD`,
`SagdeevPotential`, and `SolitonSolutions` into unified end-to-end headline theorems.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2412.19020».fhdSolitonWave`: the explicit travelling-wave soliton volatility
  field `fhdSolitonWave v₀ Λ x t = fhdSoliton v₀ Λ (x - Λ * t)`, together with positivity, range
  bounds, `C^∞` regularity in space and time, and `x → ±∞` asymptotic localization.
* `Papers.«arxiv-2412.19020».isFinancialHarryDymSol_fhdSolitonWave`,
  `Papers.«arxiv-2412.19020».isFinancialHarryDymDivSol_fhdSolitonWave`, and
  `Papers.«arxiv-2412.19020».isZeroCurvatureAt_fhdSolitonWave`: global classical solution proofs
  for the polynomial and divided Financial Harry Dym PDEs and the soliton-gauge zero-curvature
  equation everywhere on `ℝ × ℝ`.
* `Papers.«arxiv-2412.19020».exists_localizedPositiveSolitonWave_iff`,
  `Papers.«arxiv-2412.19020».exists_localizedPositiveSolitonWave_one_iff`, and
  `Papers.«arxiv-2412.19020».eq_shift_fhdSolitonWave_of_localized`: sharp PDE travelling-wave
  existence window `Λ ∈ (0, v₀ ^ 3)` (and `(0, 1)` for `v₀ = 1`) and uniqueness up to spatial
  translation without pre-assuming profile smoothness.
* `Papers.«arxiv-2412.19020».solitonLocalVol`,
  `Papers.«arxiv-2412.19020».solitonLocalVol_log_forward_eq`, and
  `Papers.«arxiv-2412.19020».blackScholes_fhdSoliton_bridge`: end-to-end equivalence between the
  local-volatility Black–Scholes PDE with soliton volatility and the reduced forward-log-price
  PDE, combined with the Financial Harry Dym PDE and its zero-curvature representation, plus
  non-vacuity instantiation on the forward stock price `P(S, t) = S`.

## Source correspondence

All references below are to `ZSAK2024_v2_arxiv.tex`:

* Section 1 (`BS1`, `BS2`, lines 103–122): `solitonLocalVol`,
  `solitonLocalVol_log_forward_eq`, `blackScholes_fhdSoliton_bridge`.
* Section 3 (`der2`–`der8`, lines 160–222): `isZeroCurvatureAt_fhdSolitonWave`,
  `isFinancialHarryDymDivSol_fhdSolitonWave`.
* Section 4 (`e1`–`e7`, lines 230–299): `fhdSolitonWave`,
  `isFinancialHarryDymSol_fhdSolitonWave`, `exists_localizedPositiveSolitonWave_iff`,
  `exists_localizedPositiveSolitonWave_one_iff`, `eq_shift_fhdSolitonWave_of_localized`.

## Notes

See `Papers.«arxiv-2412.19020».line292_erratum_counterexample` in `SolitonSolutions.lean` for the
monotonicity remark at line 292 (`arXiv:2412.19020v2`).
-/

@[expose] public section

noncomputable section

open Filter Set

open scoped ContDiff Topology

namespace Papers.arxiv_2412_19020

/-! ### Explicit Travelling-Wave Soliton Field -/

/-- Explicit travelling-wave soliton volatility field `v(x, t) = fhdSoliton v₀ Λ (x - Λ * t)`
with asymptotic background `v₀` and wave speed `Λ`. -/
def fhdSolitonWave (v₀ Λ x t : ℝ) : ℝ :=
  fhdSoliton v₀ Λ (x - Λ * t)

/-- Definitional expansion of `fhdSolitonWave`. -/
theorem fhdSolitonWave_def :
    fhdSolitonWave = fun v₀ Λ x t : ℝ ↦ fhdSoliton v₀ Λ (x - Λ * t) :=
  rfl

/-- Pointwise evaluation formula for `fhdSolitonWave`. -/
@[simp, grind =]
theorem fhdSolitonWave_apply (v₀ Λ x t : ℝ) :
    fhdSolitonWave v₀ Λ x t = fhdSoliton v₀ Λ (x - Λ * t) :=
  rfl

/-- Positivity of `fhdSolitonWave v₀ Λ` everywhere on `ℝ × ℝ` for `v₀ > 0` and
`Λ ∈ (0, v₀ ^ 3)`. -/
theorem fhdSolitonWave_pos {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (x t : ℝ) : 0 < fhdSolitonWave v₀ Λ x t :=
  fhdSoliton_pos hv₀ hΛ (x - Λ * t)

/-- Range enclosure `fhdSolitonWave v₀ Λ x t ∈ [Λ / v₀ ^ 2, v₀)` for `v₀ > 0` and
`Λ ∈ (0, v₀ ^ 3)`. -/
theorem fhdSolitonWave_mem_Ico {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (x t : ℝ) : fhdSolitonWave v₀ Λ x t ∈ Set.Ico (Λ / v₀ ^ 2) v₀ :=
  fhdSoliton_mem_Ico hv₀ hΛ (x - Λ * t)

/-- Spatial smoothness (`C^∞`) of `fhdSolitonWave v₀ Λ` at fixed time `t`. -/
theorem fhdSolitonWave_contDiff_space (v₀ Λ t : ℝ) :
    ContDiff ℝ ⊤ (fun y ↦ fhdSolitonWave v₀ Λ y t) :=
  (contDiff_fhdSoliton v₀ Λ).comp (contDiff_id.sub contDiff_const)

/-- Temporal smoothness (`C^∞`) of `fhdSolitonWave v₀ Λ` at fixed log-price `x`. -/
theorem fhdSolitonWave_contDiff_time (v₀ Λ x : ℝ) :
    ContDiff ℝ ⊤ (fun s ↦ fhdSolitonWave v₀ Λ x s) :=
  (contDiff_fhdSoliton v₀ Λ).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- Spatial limit `fhdSolitonWave v₀ Λ x t → v₀` as `x → +∞` at fixed `t` for `v₀ > 0` and
`Λ ∈ (0, v₀ ^ 3)`. -/
theorem fhdSolitonWave_tendsto_atTop {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (t : ℝ) :
    Tendsto (fun x ↦ fhdSolitonWave v₀ Λ x t) atTop (𝓝 v₀) := by
  have hshift : Tendsto (fun x : ℝ ↦ x - Λ * t) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + Λ * t, fun x hx ↦ by linarith⟩
  exact (isLocalizedProfile_fhdSoliton hv₀ hΛ).tendsto_atTop.comp hshift

/-- Spatial limit `fhdSolitonWave v₀ Λ x t → v₀` as `x → -∞` at fixed `t` for `v₀ > 0` and
`Λ ∈ (0, v₀ ^ 3)`. -/
theorem fhdSolitonWave_tendsto_atBot {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (t : ℝ) :
    Tendsto (fun x ↦ fhdSolitonWave v₀ Λ x t) atBot (𝓝 v₀) := by
  have hshift : Tendsto (fun x : ℝ ↦ x - Λ * t) atBot atBot :=
    tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b + Λ * t, fun x hx ↦ by linarith⟩
  exact (isLocalizedProfile_fhdSoliton hv₀ hΛ).tendsto_atBot.comp hshift

/-! ### Global PDE and Zero-Curvature Solutions -/

/-- For `v₀ > 0` and `Λ ∈ (0, v₀ ^ 3)`, `fhdSolitonWave v₀ Λ` is a global classical solution of
the Financial Harry Dym PDE `v_t = v ^ 3 * (v_xxx - v_x)` on `ℝ × ℝ`. -/
theorem isFinancialHarryDymSol_fhdSolitonWave {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    IsFinancialHarryDymSol (fhdSolitonWave v₀ Λ) :=
  (isFinancialHarryDymSol_travellingWave_iff
    ((contDiff_fhdSoliton v₀ Λ).of_le le_top)).mpr (isFhdTravellingWaveODE_fhdSoliton hv₀ hΛ)

/-- For `v₀ > 0` and `Λ ∈ (0, v₀ ^ 3)`, `fhdSolitonWave v₀ Λ` is a global classical solution of
the divided Financial Harry Dym PDE `v_t / v ^ 3 = v_xxx - v_x` on `ℝ × ℝ`. -/
theorem isFinancialHarryDymDivSol_fhdSolitonWave {v₀ Λ : ℝ} (hv₀ : 0 < v₀)
    (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) :
    IsFinancialHarryDymDivSol (fhdSolitonWave v₀ Λ) :=
  (isFinancialHarryDymDivSol_iff_of_ne_zero fun x t ↦
    (fhdSolitonWave_pos hv₀ hΛ x t).ne').mpr (isFinancialHarryDymSol_fhdSolitonWave hv₀ hΛ)

/-- For `v₀ > 0`, `Λ ∈ (0, v₀ ^ 3)`, and any nonzero spectral parameter `lam : 𝕜'` over an
`ℝ`-normed field `𝕜'` with `NeZero (2 : 𝕜')`, `(fhdMatrixM (fhdSolitonWave v₀ Λ) lam,
fhdSolitonGaugeN (fhdSolitonWave v₀ Λ) lam)` satisfies the matrix zero-curvature equation
everywhere on `ℝ × ℝ`. -/
theorem isZeroCurvatureAt_fhdSolitonWave {𝕜' : Type*}
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v₀ Λ : ℝ} (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    {lam : 𝕜'} (hlam : lam ≠ 0) (x t : ℝ) :
    Matrix.IsZeroCurvatureAt (fun y s ↦ fhdMatrixM (fhdSolitonWave v₀ Λ) lam y s)
      (fhdSolitonGaugeN (fhdSolitonWave v₀ Λ) lam) x t :=
  have hpde := isFinancialHarryDymSol_fhdSolitonWave hv₀ hΛ x t
  (isZeroCurvatureAt_fhdSolitonGaugeN_iff hlam (fhdSolitonWave_pos hv₀ hΛ x t).ne'
    hpde.differentiableAt_time hpde.contDiffAt_space).mpr hpde

/-! ### Sharp PDE Existence Window and Uniqueness up to Translation -/

/-- Any travelling-wave solution `v(x, t) = u(x - Λ * t)` of `IsFinancialHarryDymSol`
automatically has a `C³` spatial profile `u`. -/
theorem contDiff_of_isFinancialHarryDymSol_travellingWave {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFinancialHarryDymSol (fun x t ↦ u (x - Λ * t))) :
    ContDiff ℝ 3 u :=
  contDiff_iff_contDiffAt.mpr fun ξ ↦ by
    simpa only [mul_zero, sub_zero] using (hu ξ 0).contDiffAt_space

/-- Sharp PDE wave-speed existence window: for `v₀ > 0`, there exists a non-constant everywhere
positive localized travelling-wave solution `v(x, t) = u(x - Λ * t)` of the Financial Harry Dym
PDE with asymptotic background `v₀` if and only if `Λ ∈ (0, v₀ ^ 3)`. -/
theorem exists_localizedPositiveSolitonWave_iff {v₀ Λ : ℝ} (hv₀ : 0 < v₀) :
    (∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFinancialHarryDymSol (fun x t ↦ u (x - Λ * t)) ∧
      (∀ x t : ℝ, 0 < u (x - Λ * t)) ∧ IsLocalizedProfile v₀ u) ↔
      Λ ∈ Set.Ioo 0 (v₀ ^ 3) := by
  constructor
  · rintro ⟨u, hnc, hpde, hpos_xt, hloc⟩
    have hcd := contDiff_of_isFinancialHarryDymSol_travellingWave hpde
    have hode := (isFinancialHarryDymSol_travellingWave_iff hcd).mp hpde
    have hpos : ∀ ξ : ℝ, 0 < u ξ := fun ξ ↦ by simpa using hpos_xt ξ 0
    exact (exists_localized_pos_soliton_iff hv₀).mp ⟨u, hnc, hode, hpos, hloc⟩
  · intro hΛ
    exact ⟨fhdSoliton v₀ Λ, fhdSoliton_nonconst hv₀ hΛ,
      isFinancialHarryDymSol_fhdSolitonWave hv₀ hΛ, fhdSolitonWave_pos hv₀ hΛ,
      isLocalizedProfile_fhdSoliton hv₀ hΛ⟩

/-- Normalized (`v₀ = 1`) sharp PDE existence window: a non-constant everywhere positive localized
travelling-wave solution of the Financial Harry Dym PDE with asymptotic volatility `1` exists if
and only if `Λ ∈ (0, 1)`. -/
theorem exists_localizedPositiveSolitonWave_one_iff (Λ : ℝ) :
    (∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFinancialHarryDymSol (fun x t ↦ u (x - Λ * t)) ∧
      (∀ x t : ℝ, 0 < u (x - Λ * t)) ∧ IsLocalizedProfile 1 u) ↔
      Λ ∈ Set.Ioo 0 1 := by
  simpa only [one_pow] using exists_localizedPositiveSolitonWave_iff (v₀ := 1) (Λ := Λ) one_pos

/-- Uniqueness up to spatial translation at the PDE level: any non-constant positive localized
travelling-wave solution `u(x - Λ * t)` of `IsFinancialHarryDymSol` with `v₀ > 0` and
`Λ ∈ (0, v₀ ^ 3)` is a spatial translate of `fhdSolitonWave v₀ Λ`. -/
theorem eq_shift_fhdSolitonWave_of_localized {v₀ Λ : ℝ} {u : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3))
    (hu : IsFinancialHarryDymSol (fun x t ↦ u (x - Λ * t)))
    (hpos : ∀ ξ : ℝ, 0 < u ξ) (hloc : IsLocalizedProfile v₀ u)
    (hnonconst : ∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) :
    ∃ ξ₀ : ℝ, ∀ x t : ℝ, u (x - Λ * t) = fhdSolitonWave v₀ Λ (x - ξ₀) t := by
  have hcd := contDiff_of_isFinancialHarryDymSol_travellingWave hu
  have hode := (isFinancialHarryDymSol_travellingWave_iff hcd).mp hu
  obtain ⟨ξ₀, hshift⟩ :=
    eq_shift_fhdSoliton_of_isFhdTravellingWaveODE hv₀ hΛ hode hpos hloc hnonconst
  refine ⟨ξ₀, fun x t ↦ ?_⟩
  rw [fhdSolitonWave_apply, hshift (x - Λ * t), sub_right_comm]

/-! ### End-to-End Black–Scholes and Financial Harry Dym Soliton Bridge -/

/-- Local volatility surface `σ(t, S)` induced by the travelling-wave FHD soliton under the
discounted forward-log-price coordinate `x = Real.log (S / S₀) + r * (T_E - t)`. -/
def solitonLocalVol (v₀ Λ S₀ r T_E t S : ℝ) : ℝ :=
  fhdSolitonWave v₀ Λ (Real.log (S / S₀) + r * (T_E - t)) t

/-- Definitional expansion of `solitonLocalVol`. -/
theorem solitonLocalVol_def :
    solitonLocalVol = fun v₀ Λ S₀ r T_E t S : ℝ ↦
      fhdSolitonWave v₀ Λ (Real.log (S / S₀) + r * (T_E - t)) t :=
  rfl

/-- Pointwise evaluation formula for `solitonLocalVol`. -/
@[simp, grind =]
theorem solitonLocalVol_apply (v₀ Λ S₀ r T_E t S : ℝ) :
    solitonLocalVol v₀ Λ S₀ r T_E t S =
      fhdSolitonWave v₀ Λ (Real.log (S / S₀) + r * (T_E - t)) t :=
  rfl

/-- Coordinate compatibility along the discounted forward-log-price substitution
`S = S₀ * Real.exp (x - r * (T_E - t))` for `S₀ > 0`. -/
theorem solitonLocalVol_log_forward_eq {v₀ Λ S₀ r T_E x t : ℝ} (hS₀ : 0 < S₀) :
    solitonLocalVol v₀ Λ S₀ r T_E t (S₀ * Real.exp (x - r * (T_E - t))) =
      fhdSolitonWave v₀ Λ x t := by
  simp only [solitonLocalVol_apply, mul_div_cancel_left₀ _ hS₀.ne', Real.log_exp, sub_add_cancel]

/-- End-to-end Black–Scholes, Financial Harry Dym, and zero-curvature bridge: for `v₀ > 0`,
`Λ ∈ (0, v₀ ^ 3)`, `S₀ > 0`, any jointly `C²` option price `P` at `(S₀ * exp (x - r * (T_E - t)),
t)` with discounted forward-log-price transform `ψ`, and any nonzero spectral parameter `lam`,
1. `P` solves the local-volatility Black–Scholes PDE with `solitonLocalVol` iff `ψ` solves the
   reduced log-price PDE with `fhdSolitonWave v₀ Λ`;
2. `fhdSolitonWave v₀ Λ` solves the Financial Harry Dym PDE globally on `ℝ × ℝ`;
3. `(fhdMatrixM (fhdSolitonWave v₀ Λ) lam, fhdSolitonGaugeN (fhdSolitonWave v₀ Λ) lam)` satisfies
   the zero-curvature equation globally on `ℝ × ℝ`. -/
theorem blackScholes_fhdSoliton_bridge {𝕜' : Type*}
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NeZero (2 : 𝕜')]
    {v₀ Λ S₀ r T_E x t : ℝ} {P ψ : ℝ → ℝ → ℝ} {lam : 𝕜'}
    (hv₀ : 0 < v₀) (hΛ : Λ ∈ Set.Ioo 0 (v₀ ^ 3)) (hS₀ : 0 < S₀)
    (hP : ContDiffAt ℝ 2 (Function.uncurry P) (S₀ * Real.exp (x - r * (T_E - t)), t))
    (hψ : ∀ y τ,
      ψ y τ = Real.exp (r * (T_E - τ)) * P (S₀ * Real.exp (y - r * (T_E - τ))) τ)
    (hlam : lam ≠ 0) :
    (IsBlackScholesSolAt (solitonLocalVol v₀ Λ S₀ r T_E) r P
        (S₀ * Real.exp (x - r * (T_E - t))) t ↔
      IsReducedLogPriceSolAt (fhdSolitonWave v₀ Λ) ψ x t) ∧
    IsFinancialHarryDymSol (fhdSolitonWave v₀ Λ) ∧
    ∀ y s : ℝ, Matrix.IsZeroCurvatureAt
      (fun u τ ↦ fhdMatrixM (fhdSolitonWave v₀ Λ) lam u τ)
      (fhdSolitonGaugeN (fhdSolitonWave v₀ Λ) lam) y s :=
  ⟨isBlackScholesSolAt_iff_isReducedLogPriceSolAt hS₀ hP hψ
      (solitonLocalVol_log_forward_eq hS₀).symm,
    isFinancialHarryDymSol_fhdSolitonWave hv₀ hΛ,
    isZeroCurvatureAt_fhdSolitonWave hv₀ hΛ hlam⟩

/-- Non-vacuity witness for `blackScholes_fhdSoliton_bridge`: for the linear spot contract
`P(S, t) = S` with discounted forward-log-price transform `ψ(y, τ) = exp y`, all three
conclusions of the bridge hold with both sides of the PDE equivalence satisfied simultaneously at
`v₀ = 1`, `Λ = 1 / 2`, `S₀ = 1`, and `lam = (1 : ℝ)`. -/
theorem blackScholes_fhdSoliton_bridge_spot_witness (r T_E x t : ℝ) :
    IsBlackScholesSolAt (solitonLocalVol 1 (1 / 2) 1 r T_E) r (fun S _ ↦ S)
        (1 * Real.exp (x - r * (T_E - t))) t ∧
      IsReducedLogPriceSolAt (fhdSolitonWave 1 (1 / 2)) (fun y _ ↦ Real.exp y) x t ∧
      IsFinancialHarryDymSol (fhdSolitonWave 1 (1 / 2)) ∧
      ∀ y s : ℝ, Matrix.IsZeroCurvatureAt
        (fun u τ ↦ fhdMatrixM (fhdSolitonWave 1 (1 / 2)) (1 : ℝ) u τ)
        (fhdSolitonGaugeN (fhdSolitonWave 1 (1 / 2)) (1 : ℝ)) y s := by
  have hΛ : (1 / 2 : ℝ) ∈ Set.Ioo 0 ((1 : ℝ) ^ 3) := by norm_num
  have hP : ContDiffAt ℝ 2 (Function.uncurry fun S _ : ℝ ↦ S)
      (1 * Real.exp (x - r * (T_E - t)), t) :=
    contDiff_fst.contDiffAt
  have hψ : ∀ y τ : ℝ,
      Real.exp y = Real.exp (r * (T_E - τ)) * (1 * Real.exp (y - r * (T_E - τ))) :=
    fun y τ ↦ by rw [one_mul, ← Real.exp_add, add_sub_cancel]
  have hbridge :=
    blackScholes_fhdSoliton_bridge (𝕜' := ℝ) one_pos hΛ one_pos hP hψ one_ne_zero
  have hbs : IsBlackScholesSolAt (solitonLocalVol 1 (1 / 2) 1 r T_E) r (fun S _ ↦ S)
      (1 * Real.exp (x - r * (T_E - t))) t := by
    refine ⟨differentiableAt_const _, differentiableAt_id, ?_, ?_⟩
    · simp [deriv_id'']
    · simp [bsSpatialOp_apply, deriv_const', deriv_id'']
  exact ⟨hbs, hbridge.1.mp hbs, hbridge.2.1, hbridge.2.2⟩

end Papers.arxiv_2412_19020
