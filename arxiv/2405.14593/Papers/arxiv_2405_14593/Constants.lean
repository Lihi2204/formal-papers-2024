module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Constants, Dimensionless Parameters, and Resonance Scalings

This module defines the physical constants, Giacaglia / Kaula coefficients, orbital ranges,
dimensionless perturbation parameter `δ = ρ * α ^ 3 * L ^ 4`, prograde `2g + h` resonance
slope `mResonance`, and basic quantitative bounds used throughout the formalization of
`arXiv:2405.14593v1`.

## Main declarations

* `aM`, `eM`, `mu`, `muM`, `J2`, `Rearth`, `aMin`, `aMax`, `aGalileo`: Earth, Moon, and
  satellite physical constants and semi-major axis range.
* `rho0`, `rho1`, `rhoExact`, `rho`: oblateness and lunar perturbation scale factors.
* `U2_00`, `U2_10`, `U2_20`, `d0`, `d1`: Giacaglia coefficients at ecliptic obliquity
  `23.44°` and normalized coupling coefficients.
* `LMin`, `LMax`, `LGalileo`, `alpha`, `delta`, `deltaMax`, `aOfL`: Delaunay action bounds and
  rescaling maps.
* `mResonance`, `C0Paper`, `C0True`, `hatYCol`, `hatGamma0_1`, `hatGamma0_2`: exact resonance
  slope, linear-splitting constants (printed vs corrected), collision action threshold, and
  low-order parametric resonance locations `k = 1, 2`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Sections 2–4 and Appendix A:
  - Physical constants (`\label{def:mu}`, `\label{def:auxiliaryFunctionsOriginal}`,
    `\label{defaminmax}`, `\label{def:Lalfadelta_max}`, `\label{def:rho}`, Table `\ref{tab:U}`).
  - Prograde resonance slope (`\label{def:resonance}`, `\label{def:pendentresonance}`),
    collision threshold (`\label{remark_col}`), and splitting constant (`\label{def:Cm}`).
  - Resonant parameters (`\label{def:Gamma0k}`, Table `\ref{table_sigma}`).

## Notes

- Note that evaluating the physical formula `rho1 / rho0` with the quoted constants
  `eM = 0.0549006`, `J2 = 1.08e-3`, `R = 6378.14`, `mu = 398600.44`, `muM = 4902.87` gives
  `rhoExact ≈ 1.770075e-18`, whereas equation `(4.11)` quotes `1.762157978551987e-18`. Both
  values satisfy identical qualitative bounds; we record `rho` from `(4.11)` and prove the
  enclosure `rho, rhoExact ∈ Set.Icc (1.75e-18) (1.78e-18)`.
- `C0Paper` uses `√(3 - 2 * m - 4 * m ^ 2)` from `(3.2)` / `(3.16)`, whereas the true
  derivative coefficient `C0True` has `√(3 - 2 * m - m ^ 2)`; `C0Paper < C0True` is proved.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

/-! ### Physical Constants of the Earth–Moon–Satellite System -/

/-- Mean semi-major axis of the Moon in kilometers (`a_M = 384400 km`). -/
def aM : ℝ := 384400

/-- Mean eccentricity of the Moon (`e_M = 0.0549006`). -/
def eM : ℝ := 0.0549006

/-- Earth gravitational mass parameter in `km^3 / s^2` (`μ = 398600.44`). -/
def mu : ℝ := 398600.44

/-- Moon gravitational mass parameter in `km^3 / s^2` (`μ_M = 4902.87`). -/
def muM : ℝ := 4902.87

/-- Earth second zonal harmonic coefficient (`J_2 = 1.08 × 10^-3`). -/
def J2 : ℝ := 1.08e-3

/-- Mean equatorial radius of the Earth in kilometers (`R = 6378.14 km`). -/
def Rearth : ℝ := 6378.14

/-- Minimum admissible semi-major axis (`a_min = R = 6378.14 km`, circular collision). -/
def aMin : ℝ := 6378.14

/-- Maximum admissible semi-major axis (`a_max = 30000 km`). -/
def aMax : ℝ := 30000

/-- Nominal Galileo constellation semi-major axis (`a = 29600 km`). -/
def aGalileo : ℝ := 29600

/-- Obliquity of the ecliptic in radians (`ε = 23.44°`). -/
noncomputable def epsObl : ℝ := 23.44 * Real.pi / 180

/-- Earth oblateness scale factor `ρ_0 = μ^4 * J_2 * R^2`. -/
def rho0 : ℝ := mu ^ 4 * J2 * Rearth ^ 2

/-- Lunar secular perturbation scale factor `ρ_1 = μ * μ_M / (1 - e_M^2)^(3/2)`. -/
noncomputable def rho1 : ℝ := mu * muM / (1 - eM ^ 2) ^ ((3 : ℝ) / 2)

/-- Derived ratio `ρ_1 / ρ_0` from the literal Earth–Moon parameters. -/
noncomputable def rhoExact : ℝ := rho1 / rho0

/-- Dimensionless ratio `ρ = ρ_1 / ρ_0` specified in the model constants `(4.11)`. -/
def rho : ℝ := 1.762157978551987e-18

/-- Giacaglia constant `U_2^{0,0}(23.44°)` from `(4.11)` and Table 3. -/
def U2_00 : ℝ := 0.762646

/-- Giacaglia constant `U_2^{1,0}(23.44°)` from `(4.11)` and Table 3. -/
def U2_10 : ℝ := 0.547442

/-- Giacaglia constant `U_2^{2,0}(23.44°)` from Table 3. -/
def U2_20 : ℝ := 0.237353

/-- Kaula coupling constant `c_{m,s}` for `s, m ∈ {0, 1, 2}` (which is independent of `s`). -/
noncomputable def cHat : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 3
  | 2 => -(1 / 12)
  | _ => 0

/-- Giacaglia constant `U_2^{m,0}` indexed by `m ∈ {0, 1, 2}`. -/
def U2m0 : ℕ → ℝ
  | 0 => U2_00
  | 1 => U2_10
  | 2 => U2_20
  | _ => 0

/-- Parity multiplicity factor `ε_n` equal to `1` if `n = 0` and `2` if `n ≠ 0`. -/
def epsMult (n : ℕ) : ℝ := if n = 0 then 1 else 2

/-- Full Kaula/Hansen coupling constant `c_{m,s}`. -/
noncomputable def cCoeff (m s : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (m / 2)) * (epsMult m * epsMult s / 2) *
    ((Nat.factorial (2 - s) : ℝ) / (Nat.factorial (2 + m) : ℝ))

/-- Phase-shift half-integer indicator `y_s` equal to `0` if `s` is even and `1/2` if `s` is odd. -/
noncomputable def ryShift (s : ℕ) : ℝ := if Even s then 0 else 1 / 2

/-- Kaula inclination function `F_{2,s,1}(0)` for coplanar Moon (`i_M = 0`). -/
noncomputable def F2s1Zero (s : ℕ) : ℝ := if s = 0 then -(1 / 2) else 0

/-- Rescaled zeroth-order oblateness/lunar coupling constant `d_0 = 2 * U_2^{0,0} * ρ`. -/
def d0 : ℝ := 2 * U2_00 * rho

/-- Rescaled first-order resonant coupling constant `d_1 = 20 * U_2^{1,0} * ρ`. -/
def d1 : ℝ := 20 * U2_10 * rho

/-! ### Action Bounds, Semi-Major Axis Rescaling, and Dimensionless Perturbation `δ` -/

/-- Minimum circular Delaunay action `L_min = √(μ * a_min)`. -/
noncomputable def LMin : ℝ := Real.sqrt (mu * aMin)

/-- Maximum circular Delaunay action `L_max = √(μ * a_max)`. -/
noncomputable def LMax : ℝ := Real.sqrt (mu * aMax)

/-- Galileo nominal circular Delaunay action `L_Gal = √(μ * a_Gal)`. -/
noncomputable def LGalileo : ℝ := Real.sqrt (mu * aGalileo)

/-- Semi-major axis recovered from the Delaunay action `L`: `a(L) = L^2 / μ`. -/
noncomputable def aOfL (L : ℝ) : ℝ := L ^ 2 / mu

/-- Delaunay action corresponding to semi-major axis `a`: `L(a) = √(μ * a)`. -/
noncomputable def LOfA (a : ℝ) : ℝ := Real.sqrt (mu * a)

/-- Dimensionless semi-major axis ratio `α(L) = a(L) / a_M = L^2 / (μ * a_M)`. -/
noncomputable def alpha (L : ℝ) : ℝ := aOfL L / aM

/-- Maximum dimensionless semi-major axis ratio `α_max = a_max / a_M`. -/
noncomputable def alphaMax : ℝ := aMax / aM

/-- Dimensionless perturbation parameter `δ(L) = ρ * α(L)^3 * L^4 = ρ * L^{10} / (μ * a_M)^3`. -/
noncomputable def delta (L : ℝ) : ℝ := rho * (alpha L) ^ 3 * L ^ 4

/-- Maximum dimensionless perturbation parameter `δ_max = ρ * α_max^3 * L_max^4`. -/
noncomputable def deltaMax : ℝ := rho * alphaMax ^ 3 * LMax ^ 4

/-- Semi-major axis corresponding to a given `δ ≥ 0`: `a = a_M * (δ / (ρ * μ^2 * a_M^2))^(1/5)`. -/
noncomputable def aOfDelta (d : ℝ) : ℝ := (d * aM ^ 3 / (rho * mu ^ 2)) ^ ((1 : ℝ) / 5)

/-- Action `L` corresponding to a given `δ ≥ 0`: `L = √(μ * aOfDelta δ)`. -/
noncomputable def LOfDelta (d : ℝ) : ℝ := LOfA (aOfDelta d)

/-! ### Resonance Slope, Splitting Constants, and Harmonic Resonances -/

/-- Exact prograde `2g + h` resonance slope `m = (-4 + √21) / 5`. -/
noncomputable def mResonance : ℝ := (-4 + Real.sqrt 21) / 5

/-- Literal splitting coefficient `C_0` printed in `(3.2)` / `(3.16)` with `√(3 - 2m - 4m^2)`. -/
noncomputable def C0Paper : ℝ :=
  5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) /
    (3 * (16 + 20 * mResonance))

/-- True derivative splitting coefficient `C_0` with `√(3 - 2m - m^2) = b(m/2)/(m+3)`. -/
noncomputable def C0True : ℝ :=
  5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) /
    (3 * (16 + 20 * mResonance))

/-- Collision threshold normalized action `ŷ_col = (1/2) * √(2R/a_max - R^2/a_max^2)`. -/
noncomputable def hatYCol : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (2 * Rearth / aMax - Rearth ^ 2 / aMax ^ 2)

/-- Unperturbed `k = 1` parametric resonance value `Γ̂_0^{(1)} = (-3 + √24) / 10`. -/
noncomputable def hatGamma0_1 : ℝ := (-12 + Real.sqrt 384) / 40

/-- Unperturbed `k = 2` parametric resonance value `Γ̂_0^{(2)} = (-2 + √29) / 10`. -/
noncomputable def hatGamma0_2 : ℝ := (-8 + Real.sqrt 464) / 40

/-! ### Positivity, Simplification, and Quantitative Enclosures -/

lemma aM_pos : 0 < aM := by norm_num [aM]
lemma mu_pos : 0 < mu := by norm_num [mu]
lemma muM_pos : 0 < muM := by norm_num [muM]
lemma J2_pos : 0 < J2 := by norm_num [J2]
lemma Rearth_pos : 0 < Rearth := by norm_num [Rearth]
lemma aMin_pos : 0 < aMin := by norm_num [aMin]
lemma aMax_pos : 0 < aMax := by norm_num [aMax]
lemma aMin_lt_aMax : aMin < aMax := by norm_num [aMin, aMax]
lemma aGalileo_mem : aGalileo ∈ Set.Icc aMin aMax := by norm_num [aGalileo, aMin, aMax]
lemma rho_pos : 0 < rho := by norm_num [rho]
lemma rho0_pos : 0 < rho0 := by norm_num [rho0, mu, J2, Rearth]
lemma U2_00_pos : 0 < U2_00 := by norm_num [U2_00]
lemma U2_10_pos : 0 < U2_10 := by norm_num [U2_10]
lemma U2_20_pos : 0 < U2_20 := by norm_num [U2_20]
lemma d0_pos : 0 < d0 := by norm_num [d0, U2_00, rho]
lemma d1_pos : 0 < d1 := by norm_num [d1, U2_10, rho]

lemma aM_def : aM = 384400 := rfl
lemma eM_def : eM = 0.0549006 := rfl
lemma mu_def : mu = 398600.44 := rfl
lemma muM_def : muM = 4902.87 := rfl
lemma J2_def : J2 = 1.08e-3 := rfl
lemma Rearth_def : Rearth = 6378.14 := rfl
lemma aMin_def : aMin = 6378.14 := rfl
lemma aMax_def : aMax = 30000 := rfl
lemma aGalileo_def : aGalileo = 29600 := rfl
lemma rho0_def : rho0 = mu ^ 4 * J2 * Rearth ^ 2 := rfl
lemma rho1_def : rho1 = mu * muM / (1 - eM ^ 2) ^ ((3 : ℝ) / 2) := rfl
lemma rhoExact_def : rhoExact = rho1 / rho0 := rfl
lemma rho_def : rho = 1.762157978551987e-18 := rfl
lemma U2_00_def : U2_00 = 0.762646 := rfl
lemma U2_10_def : U2_10 = 0.547442 := rfl
lemma U2_20_def : U2_20 = 0.237353 := rfl
lemma d0_def : d0 = 2 * U2_00 * rho := rfl
lemma d1_def : d1 = 20 * U2_10 * rho := rfl
lemma LMin_def : LMin = Real.sqrt (mu * aMin) := rfl
lemma LMax_def : LMax = Real.sqrt (mu * aMax) := rfl
lemma LGalileo_def : LGalileo = Real.sqrt (mu * aGalileo) := rfl
lemma aOfL_def (L : ℝ) : aOfL L = L ^ 2 / mu := rfl
lemma LOfA_def (a : ℝ) : LOfA a = Real.sqrt (mu * a) := rfl
lemma alpha_def (L : ℝ) : alpha L = aOfL L / aM := rfl
lemma alphaMax_def : alphaMax = aMax / aM := rfl
lemma delta_def (L : ℝ) : delta L = rho * (alpha L) ^ 3 * L ^ 4 := rfl
lemma deltaMax_def : deltaMax = rho * alphaMax ^ 3 * LMax ^ 4 := rfl
lemma aOfDelta_def (d : ℝ) : aOfDelta d = (d * aM ^ 3 / (rho * mu ^ 2)) ^ ((1 : ℝ) / 5) := rfl
lemma LOfDelta_def (d : ℝ) : LOfDelta d = LOfA (aOfDelta d) := rfl
lemma mResonance_def : mResonance = (-4 + Real.sqrt 21) / 5 := rfl
lemma C0Paper_def :
    C0Paper = 5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) /
      (3 * (16 + 20 * mResonance)) := rfl
lemma C0True_def :
    C0True = 5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) /
      (3 * (16 + 20 * mResonance)) := rfl
lemma hatYCol_def :
    hatYCol = (1 / 2 : ℝ) * Real.sqrt (2 * Rearth / aMax - Rearth ^ 2 / aMax ^ 2) := rfl
lemma hatGamma0_1_def : hatGamma0_1 = (-12 + Real.sqrt 384) / 40 := rfl
lemma hatGamma0_2_def : hatGamma0_2 = (-8 + Real.sqrt 464) / 40 := rfl

lemma cHat_zero : cHat 0 = 1 / 2 := rfl
lemma cHat_one : cHat 1 = 1 / 3 := rfl
lemma cHat_two : cHat 2 = -(1 / 12) := rfl
lemma U2m0_zero : U2m0 0 = U2_00 := rfl
lemma U2m0_one : U2m0 1 = U2_10 := rfl
lemma U2m0_two : U2m0 2 = U2_20 := rfl

lemma LMin_pos : 0 < LMin := Real.sqrt_pos.mpr (mul_pos mu_pos aMin_pos)
lemma LMax_pos : 0 < LMax := Real.sqrt_pos.mpr (mul_pos mu_pos aMax_pos)
lemma LGalileo_pos : 0 < LGalileo := Real.sqrt_pos.mpr (by norm_num [mu, aGalileo])
lemma LMin_lt_LMax : LMin < LMax :=
  Real.sqrt_lt_sqrt (mul_pos mu_pos aMin_pos).le (mul_lt_mul_of_pos_left aMin_lt_aMax mu_pos)

lemma LGalileo_mem : LGalileo ∈ Set.Icc LMin LMax := by
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · exact mul_le_mul_of_nonneg_left aGalileo_mem.1 mu_pos.le
  · exact mul_le_mul_of_nonneg_left aGalileo_mem.2 mu_pos.le

lemma aOfL_LOfA {a : ℝ} (ha : 0 ≤ a) : aOfL (LOfA a) = a := by
  dsimp [aOfL, LOfA]
  rw [Real.sq_sqrt (mul_nonneg mu_pos.le ha), mul_div_cancel_left₀ a mu_pos.ne']

lemma LOfA_aOfL {L : ℝ} (hL : 0 ≤ L) : LOfA (aOfL L) = L := by
  dsimp [aOfL, LOfA]
  rw [mul_div_cancel₀ (L ^ 2) mu_pos.ne', Real.sqrt_sq hL]

lemma LMin_eq_LOfA : LMin = LOfA aMin := rfl
lemma LMax_eq_LOfA : LMax = LOfA aMax := rfl
lemma LGalileo_eq_LOfA : LGalileo = LOfA aGalileo := rfl

lemma aOfL_mem_iff {L : ℝ} (hL : 0 < L) :
    aOfL L ∈ Set.Icc aMin aMax ↔ L ∈ Set.Icc LMin LMax := by
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨?_, ?_⟩
    · rw [LMin_eq_LOfA, ← LOfA_aOfL hL.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 mu_pos.le)
    · rw [LMax_eq_LOfA, ← LOfA_aOfL hL.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 mu_pos.le)
  · refine ⟨?_, ?_⟩
    · rw [← aOfL_LOfA aMin_pos.le]
      dsimp [aOfL]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ LMin_pos.le h1 2) mu_pos.le
    · rw [← aOfL_LOfA aMax_pos.le]
      dsimp [aOfL]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hL.le h2 2) mu_pos.le

lemma delta_eq_pow_five (L : ℝ) : delta L = rho * (aOfL L) ^ 5 * mu ^ 2 / aM ^ 3 := by
  have ha : L ^ 2 = mu * aOfL L := by
    dsimp [aOfL]
    rw [mul_div_cancel₀ _ mu_pos.ne']
  have hL4 : L ^ 4 = mu ^ 2 * (aOfL L) ^ 2 := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ = (mu * aOfL L) ^ 2 := by rw [ha]
      _ = mu ^ 2 * (aOfL L) ^ 2 := by ring
  dsimp [delta, alpha]
  rw [hL4]
  ring

lemma delta_eq_pow_ten (L : ℝ) : delta L = rho * L ^ 10 / (mu ^ 3 * aM ^ 3) := by
  dsimp [delta, alpha, aOfL]
  ring

lemma alpha_pos {L : ℝ} (hL : 0 < L) : 0 < alpha L := by
  dsimp [alpha, aOfL]
  have := mu_pos
  have := aM_pos
  positivity

lemma delta_nonneg (L : ℝ) : 0 ≤ delta L := by
  dsimp [delta, alpha, aOfL]
  have := rho_pos
  have := mu_pos
  have := aM_pos
  positivity

lemma delta_pos {L : ℝ} (hL : 0 < L) : 0 < delta L := by
  dsimp [delta, alpha, aOfL]
  have := rho_pos
  have := mu_pos
  have := aM_pos
  positivity

lemma deltaMax_eq : deltaMax = delta LMax := by
  have ha : aMax = aOfL LMax := (aOfL_LOfA aMax_pos.le).symm
  dsimp [deltaMax, alphaMax, delta, alpha]
  rw [ha]

lemma deltaMax_pos : 0 < deltaMax := by rw [deltaMax_eq]; exact delta_pos LMax_pos

lemma delta_strictMonoOn : StrictMonoOn delta (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [delta_eq_pow_ten x, delta_eq_pow_ten y]
  have hpow : x ^ 10 < y ^ 10 := by
    have hp := pow_lt_pow_left₀ hxy hx (by norm_num : 10 ≠ 0)
    exact hp
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow rho_pos)
    (mul_pos (pow_pos mu_pos 3) (pow_pos aM_pos 3))

lemma delta_le_deltaMax {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ LMax) : delta L ≤ deltaMax := by
  rw [deltaMax_eq]
  exact delta_strictMonoOn.monotoneOn hL0 LMax_pos.le hL

lemma delta_pos_and_le_deltaMax {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    0 < delta L ∧ delta L ≤ deltaMax :=
  ⟨delta_pos hL.1, delta_le_deltaMax hL.1.le hL.2⟩

lemma delta_LOfDelta {d : ℝ} (hd : 0 ≤ d) : delta (LOfDelta d) = d := by
  dsimp [LOfDelta]
  have hrho := rho_pos
  have hmu := mu_pos
  have haM := aM_pos
  rw [delta_eq_pow_five, aOfL_LOfA (by dsimp [aOfDelta]; positivity)]
  dsimp [aOfDelta]
  rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]
  norm_num
  have h1 : rho * (d * aM ^ 3 / (rho * mu ^ 2)) * mu ^ 2 / aM ^ 3 = d := by
    field_simp [rho_pos.ne', mu_pos.ne', aM_pos.ne']
  exact h1

lemma LOfDelta_mem {d : ℝ} (hd0 : 0 < d) (hdmax : d ≤ deltaMax) :
    LOfDelta d ∈ Set.Ioc 0 LMax := by
  have ha_pos : 0 < aOfDelta d := by
    dsimp [aOfDelta]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hd0 (pow_pos aM_pos 3))
      (mul_pos rho_pos (pow_pos mu_pos 2))) _
  have hL_pos : 0 < LOfDelta d := Real.sqrt_pos.mpr (mul_pos mu_pos ha_pos)
  refine ⟨hL_pos, ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt := delta_strictMonoOn LMax_pos.le hL_pos.le hgt
  rw [← deltaMax_eq, delta_LOfDelta hd0.le] at hlt
  linarith

lemma deltaMax_bounds : 0.1197 < deltaMax ∧ deltaMax < 0.1198 := by
  rw [deltaMax_eq, delta_eq_pow_five, LMax_eq_LOfA, aOfL_LOfA aMax_pos.le]
  norm_num [rho, aMax, mu, aM]

lemma rhoExact_bounds : 1.75e-18 < rhoExact ∧ rhoExact < 1.78e-18 := by
  have h1 : (0.9954 : ℝ) < (1 - eM ^ 2) ^ ((3 : ℝ) / 2) := by
    have hsq : (0.9954 : ℝ) ^ 2 < (1 - eM ^ 2) ^ 3 := by norm_num [eM]
    have hpow : ((0.9954 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) <
        ((1 - eM ^ 2) ^ 3) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow (by positivity) hsq (by norm_num)
    rw [← Real.rpow_natCast (0.9954 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hpow
    rw [← Real.rpow_natCast (1 - eM ^ 2) 3, ← Real.rpow_mul (by norm_num [eM])] at hpow
    norm_num at hpow ⊢
    exact hpow
  have h2 : (1 - eM ^ 2) ^ ((3 : ℝ) / 2) < 1 := by
    refine Real.rpow_lt_one (by norm_num [eM]) (by norm_num [eM]) (by norm_num)
  have hr_pos : 0 < (1 - eM ^ 2) ^ ((3 : ℝ) / 2) := by positivity
  have hrho0 : 0 < rho0 := by norm_num [rho0, mu, J2, Rearth]
  dsimp [rhoExact, rho1]
  constructor
  · rw [lt_div_iff₀ hrho0, lt_div_iff₀ hr_pos]
    have hmu : (1.75e-18 : ℝ) * rho0 * (1 - eM ^ 2) ^ ((3 : ℝ) / 2) < 1.75e-18 * rho0 * 1 := by
      gcongr
    have hval : (1.75e-18 : ℝ) * rho0 * 1 < mu * muM := by
      norm_num [rho0, mu, muM, J2, Rearth]
    linarith
  · rw [div_lt_iff₀ hrho0, div_lt_iff₀ hr_pos]
    have hmu : 1.78e-18 * rho0 * 0.9954 < 1.78e-18 * rho0 * (1 - eM ^ 2) ^ ((3 : ℝ) / 2) := by
      gcongr
    have hval : mu * muM < 1.78e-18 * rho0 * 0.9954 := by
      norm_num [rho0, mu, muM, J2, Rearth]
    linarith

lemma sqrt21_bounds : 4.582575 < Real.sqrt 21 ∧ Real.sqrt 21 < 4.582576 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma mResonance_sq_eq : 5 * mResonance ^ 2 + 8 * mResonance - 1 = 0 := by
  dsimp [mResonance]
  have hs : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 5 : ℝ) * hs

lemma mResonance_bounds : 0.116515 < mResonance ∧ mResonance < 0.116516 := by
  obtain ⟨h1, h2⟩ := sqrt21_bounds
  dsimp [mResonance]
  constructor <;> linarith

lemma mResonance_pos : 0 < mResonance := by linarith [mResonance_bounds.1]

lemma hatYCol_bounds : 0.308224 < hatYCol ∧ hatYCol < 0.308225 := by
  dsimp [hatYCol]
  have hsq : (2 * 0.308224 : ℝ) ^ 2 < 2 * Rearth / aMax - Rearth ^ 2 / aMax ^ 2 := by
    norm_num [Rearth, aMax]
  have hsq2 : 2 * Rearth / aMax - Rearth ^ 2 / aMax ^ 2 < (2 * 0.308225 : ℝ) ^ 2 := by
    norm_num [Rearth, aMax]
  constructor
  · have h := Real.lt_sqrt_of_sq_lt hsq
    linarith
  · have h := (Real.sqrt_lt' (by norm_num)).mpr hsq2
    linarith

lemma C0Paper_lt_C0True : C0Paper < C0True := by
  have hm_pos : 0 < mResonance := mResonance_pos
  have hm_lt : mResonance < 0.12 := by linarith [mResonance_bounds.2]
  have hrad_lt : 3 - 2 * mResonance - 4 * mResonance ^ 2 <
      3 - 2 * mResonance - mResonance ^ 2 := by nlinarith
  have hrad_nonneg : 0 ≤ 3 - 2 * mResonance - 4 * mResonance ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) <
      Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) :=
    Real.sqrt_lt_sqrt hrad_nonneg hrad_lt
  dsimp [C0Paper, C0True]
  gcongr
  exact mul_pos (by norm_num [U2_10]) (by linarith)

lemma C0True_bounds : 0.2574 < C0True ∧ C0True < 0.2575 := by
  obtain ⟨hm1, hm2⟩ := mResonance_bounds
  have hrad1 : (2.75339 : ℝ) < 3 - 2 * mResonance - mResonance ^ 2 := by nlinarith
  have hrad2 : 3 - 2 * mResonance - mResonance ^ 2 < (2.75340 : ℝ) := by nlinarith
  have hs1 : (1.65933 : ℝ) < Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
  have hs2 : Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) < (1.65934 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at *; linarith)
  dsimp [C0True]
  have hden1 : (18.3303 : ℝ) < 16 + 20 * mResonance := by linarith
  have hden2 : 16 + 20 * mResonance < (18.3304 : ℝ) := by linarith
  have hnum1 : 5 * U2_10 * 3.116515 * 1.65933 <
      5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) := by
    have := U2_10_pos
    gcongr; linarith
  have hnum2 : 5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) <
      5 * U2_10 * 3.116516 * 1.65934 := by
    have := U2_10_pos
    gcongr; linarith
  have hU : U2_10 = 0.547442 := rfl
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

lemma C0Paper_bounds : 0.2554 < C0Paper ∧ C0Paper < 0.2556 := by
  obtain ⟨hm1, hm2⟩ := mResonance_bounds
  have hrad1 : (2.71266 : ℝ) < 3 - 2 * mResonance - 4 * mResonance ^ 2 := by nlinarith
  have hrad2 : 3 - 2 * mResonance - 4 * mResonance ^ 2 < (2.71267 : ℝ) := by nlinarith
  have hs1 : (1.64701 : ℝ) < Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith)
  have hs2 : Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) < (1.64702 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at *; linarith)
  dsimp [C0Paper]
  have hden1 : (18.3303 : ℝ) < 16 + 20 * mResonance := by linarith
  have hden2 : 16 + 20 * mResonance < (18.3304 : ℝ) := by linarith
  have hnum1 : 5 * U2_10 * 3.116515 * 1.64701 <
      5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) := by
    have := U2_10_pos
    gcongr; linarith
  have hnum2 : 5 * U2_10 * (mResonance + 3) * Real.sqrt (3 - 2 * mResonance - 4 * mResonance ^ 2) <
      5 * U2_10 * 3.116516 * 1.64702 := by
    have := U2_10_pos
    gcongr; linarith
  have hU : U2_10 = 0.547442 := rfl
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

lemma hatGamma0_1_eq : 20 * hatGamma0_1 ^ 2 + 12 * hatGamma0_1 - 3 = 0 := by
  dsimp [hatGamma0_1]
  have hs : Real.sqrt 384 ^ 2 = 384 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 80 : ℝ) * hs

lemma hatGamma0_2_eq : 20 * hatGamma0_2 ^ 2 + 8 * hatGamma0_2 - 5 = 0 := by
  dsimp [hatGamma0_2]
  have hs : Real.sqrt 464 ^ 2 = 464 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 80 : ℝ) * hs

lemma hatGamma0_1_bounds : 0.189897 < hatGamma0_1 ∧ hatGamma0_1 < 0.189898 := by
  dsimp [hatGamma0_1]
  have h1 : (19.595917 : ℝ) < Real.sqrt 384 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 384 < (19.595918 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

lemma hatGamma0_2_bounds : 0.338516 < hatGamma0_2 ∧ hatGamma0_2 < 0.338517 := by
  dsimp [hatGamma0_2]
  have h1 : (21.540659 : ℝ) < Real.sqrt 464 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 464 < (21.540660 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Equivalence between `cCoeff m s` (`\eqref{def:auxiliaryFunctionsOriginal}`) and `cHat m`
for `m, s ≤ 2` (`Averaged.tex` L3731). -/
theorem cCoeff_eq_cHat {m s : ℕ} (hm : m ≤ 2) (hs : s ≤ 2) : cCoeff m s = cHat m := by
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hm' with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    simp [cCoeff, cHat, epsMult, Nat.factorial] <;> norm_num

/-- Exact Giacaglia trigonometric function `U_2^{m,0}(\varepsilon)` from Table `\ref{tab:U}`
with `C = \cos(\varepsilon / 2)` and `S = \sin(\varepsilon / 2)`. -/
noncomputable def U2Trig (m : ℕ) (eps : ℝ) : ℝ :=
  let c := Real.cos (eps / 2)
  let s := Real.sin (eps / 2)
  match m with
  | 0 => 1 - 6 * c ^ 2 + 6 * c ^ 4
  | 1 => -3 * c * s⁻¹ * (2 * c ^ 4 - 3 * c ^ 2 + 1)
  | 2 => 6 * c ^ 2 * s⁻¹ ^ 2 * (c ^ 2 - 1) ^ 2
  | _ => 0

lemma U2Trig_zero_eq (eps : ℝ) : U2Trig 0 eps = (3 * Real.cos eps ^ 2 - 1) / 2 := by
  have hcos : Real.cos eps = 2 * Real.cos (eps / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (eps / 2)
    rwa [show (2 : ℝ) * (eps / 2) = eps by ring] at h
  change 1 - 6 * Real.cos (eps / 2) ^ 2 + 6 * Real.cos (eps / 2) ^ 4 =
    (3 * Real.cos eps ^ 2 - 1) / 2
  rw [hcos]; ring

lemma U2Trig_one_eq {eps : ℝ} (hs : Real.sin (eps / 2) ≠ 0) :
    U2Trig 1 eps = (3 / 2 : ℝ) * Real.sin eps * Real.cos eps := by
  have hsq : Real.cos (eps / 2) ^ 2 - 1 = -(Real.sin (eps / 2) ^ 2) := by
    linarith [Real.cos_sq_add_sin_sq (eps / 2)]
  have hsin : Real.sin eps = 2 * Real.sin (eps / 2) * Real.cos (eps / 2) := by
    have h := Real.sin_two_mul (eps / 2)
    rwa [show (2 : ℝ) * (eps / 2) = eps by ring] at h
  have hcos : Real.cos eps = 2 * Real.cos (eps / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (eps / 2)
    rwa [show (2 : ℝ) * (eps / 2) = eps by ring] at h
  change -3 * Real.cos (eps / 2) * (Real.sin (eps / 2))⁻¹ *
      (2 * Real.cos (eps / 2) ^ 4 - 3 * Real.cos (eps / 2) ^ 2 + 1) =
    (3 / 2 : ℝ) * Real.sin eps * Real.cos eps
  have hfac : 2 * Real.cos (eps / 2) ^ 4 - 3 * Real.cos (eps / 2) ^ 2 + 1 =
      (2 * Real.cos (eps / 2) ^ 2 - 1) * (Real.cos (eps / 2) ^ 2 - 1) := by ring
  rw [hfac, hsq, hsin, hcos]
  field_simp [hs]

lemma U2Trig_two_eq {eps : ℝ} (hs : Real.sin (eps / 2) ≠ 0) :
    U2Trig 2 eps = (3 / 2 : ℝ) * Real.sin eps ^ 2 := by
  have hsq : Real.cos (eps / 2) ^ 2 - 1 = -(Real.sin (eps / 2) ^ 2) := by
    linarith [Real.cos_sq_add_sin_sq (eps / 2)]
  have hsin : Real.sin eps = 2 * Real.sin (eps / 2) * Real.cos (eps / 2) := by
    have h := Real.sin_two_mul (eps / 2)
    rwa [show (2 : ℝ) * (eps / 2) = eps by ring] at h
  change 6 * Real.cos (eps / 2) ^ 2 * (Real.sin (eps / 2))⁻¹ ^ 2 *
      (Real.cos (eps / 2) ^ 2 - 1) ^ 2 = (3 / 2 : ℝ) * Real.sin eps ^ 2
  rw [hsq, hsin]
  field_simp [hs]; ring

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hfd : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t ≥ 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · exact hf0
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f f' hxp
      (fun t _ ↦ (hfd t).continuousAt.continuousWithinAt) (fun t _ ↦ hfd t)
    have hf'c : 0 ≤ f' c := hf' c hc.1.le
    have : 0 ≤ f x - f 0 := by
      have : f x - f 0 = f' c * (x - 0) := (div_eq_iff (sub_ne_zero.mpr hxp.ne')).mp hmv.symm
      nlinarith
    linarith

private lemma hasDerivAt_const_mul_pow (n : ℕ) (c k t : ℝ) (hk : c * ((n + 1 : ℕ) : ℝ) = k) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ (n + 1)) (k * t ^ n) t := by
  have h := (hasDerivAt_pow (n + 1) t).const_mul c
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  rw [← hk]; ring

private lemma sin_cos_taylor9_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 ∧
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h1 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun u ↦ u - Real.sin u) (by simp)
      (fun u ↦ (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u))
      (fun u _ ↦ sub_nonneg.mpr (Real.cos_le_one u)) ht
  have h2 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun u ↦ Real.cos u - (1 - (1 / 2 : ℝ) * u ^ 2)) (by norm_num)
      (fun u ↦ (Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u (1 : ℝ)).sub
          (hasDerivAt_const_mul_pow 1 (1 / 2) 1 u (by norm_num))))
      (fun u hu ↦ by simp only [pow_one, one_mul]; linarith [h1 u hu]) ht |>.trans_eq
      (by ring)
  have h3 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun u ↦ Real.sin u - (u - (1 / 6 : ℝ) * u ^ 3))
      (by norm_num)
      (fun u ↦ (Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id' u).sub
          (hasDerivAt_const_mul_pow 2 (1 / 6) (1 / 2) u (by norm_num))))
      (fun u hu ↦ by linarith [h2 u hu]) ht |>.trans_eq (by ring)
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ 1 - (1 / 2 : ℝ) * u ^ 2 + (1 / 24 : ℝ) * u ^ 4 - Real.cos u) (by norm_num)
      (fun u ↦ (((hasDerivAt_const u (1 : ℝ)).sub
        (hasDerivAt_const_mul_pow 1 (1 / 2) 1 u (by norm_num))).add
        (hasDerivAt_const_mul_pow 3 (1 / 24) (1 / 6) u (by norm_num))).sub
        (Real.hasDerivAt_cos u))
      (fun u hu ↦ by simp only [pow_one, one_mul]; linarith [h3 u hu]) ht |>.trans_eq (by ring)
  have h5 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ u - (1 / 6 : ℝ) * u ^ 3 + (1 / 120 : ℝ) * u ^ 5 - Real.sin u) (by norm_num)
      (fun u ↦ (((hasDerivAt_id' u).sub
        (hasDerivAt_const_mul_pow 2 (1 / 6) (1 / 2) u (by norm_num))).add
        (hasDerivAt_const_mul_pow 4 (1 / 120) (1 / 24) u (by norm_num))).sub
        (Real.hasDerivAt_sin u))
      (fun u hu ↦ by linarith [h4 u hu]) ht |>.trans_eq (by ring)
  have h6 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ Real.cos u - (1 - (1 / 2 : ℝ) * u ^ 2 + (1 / 24 : ℝ) * u ^ 4 -
        (1 / 720 : ℝ) * u ^ 6)) (by norm_num)
      (fun u ↦ (Real.hasDerivAt_cos u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub
          (hasDerivAt_const_mul_pow 1 (1 / 2) 1 u (by norm_num))).add
          (hasDerivAt_const_mul_pow 3 (1 / 24) (1 / 6) u (by norm_num))).sub
          (hasDerivAt_const_mul_pow 5 (1 / 720) (1 / 120) u (by norm_num))))
      (fun u hu ↦ by simp only [pow_one, one_mul]; linarith [h5 u hu]) ht |>.trans_eq (by ring)
  have h7 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ Real.sin u - (u - (1 / 6 : ℝ) * u ^ 3 + (1 / 120 : ℝ) * u ^ 5 -
        (1 / 5040 : ℝ) * u ^ 7)) (by norm_num)
      (fun u ↦ (Real.hasDerivAt_sin u).sub
        ((((hasDerivAt_id' u).sub
          (hasDerivAt_const_mul_pow 2 (1 / 6) (1 / 2) u (by norm_num))).add
          (hasDerivAt_const_mul_pow 4 (1 / 120) (1 / 24) u (by norm_num))).sub
          (hasDerivAt_const_mul_pow 6 (1 / 5040) (1 / 720) u (by norm_num))))
      (fun u hu ↦ by linarith [h6 u hu]) ht |>.trans_eq (by ring)
  have h8 : ∀ t ≥ 0,
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ 1 - (1 / 2 : ℝ) * u ^ 2 + (1 / 24 : ℝ) * u ^ 4 -
        (1 / 720 : ℝ) * u ^ 6 + (1 / 40320 : ℝ) * u ^ 8 - Real.cos u) (by norm_num)
      (fun u ↦ (((((hasDerivAt_const u (1 : ℝ)).sub
          (hasDerivAt_const_mul_pow 1 (1 / 2) 1 u (by norm_num))).add
          (hasDerivAt_const_mul_pow 3 (1 / 24) (1 / 6) u (by norm_num))).sub
          (hasDerivAt_const_mul_pow 5 (1 / 720) (1 / 120) u (by norm_num))).add
          (hasDerivAt_const_mul_pow 7 (1 / 40320) (1 / 5040) u (by norm_num))).sub
          (Real.hasDerivAt_cos u))
      (fun u hu ↦ by simp only [pow_one, one_mul]; linarith [h7 u hu]) ht |>.trans_eq (by ring)
  have h9 : ∀ t ≥ 0,
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    fun t ht ↦
      nonneg_of_hasDerivAt_nonneg
        (f := fun u ↦ u - (1 / 6 : ℝ) * u ^ 3 + (1 / 120 : ℝ) * u ^ 5 -
          (1 / 5040 : ℝ) * u ^ 7 + (1 / 362880 : ℝ) * u ^ 9 - Real.sin u) (by norm_num)
        (fun u ↦ (((((hasDerivAt_id' u).sub
            (hasDerivAt_const_mul_pow 2 (1 / 6) (1 / 2) u (by norm_num))).add
            (hasDerivAt_const_mul_pow 4 (1 / 120) (1 / 24) u (by norm_num))).sub
            (hasDerivAt_const_mul_pow 6 (1 / 5040) (1 / 720) u (by norm_num))).add
            (hasDerivAt_const_mul_pow 8 (1 / 362880) (1 / 40320) u (by norm_num))).sub
            (Real.hasDerivAt_sin u))
        (fun u hu ↦ by linarith [h8 u hu]) ht |>.trans_eq (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h7 x hx; linarith
  · have := h9 x hx; linarith
  · have := h6 x hx; linarith
  · have := h8 x hx; linarith

/-- Table `\ref{tab:U}` numerical consistency: at obliquity `\varepsilon = 23.44^\circ`,
`U2Trig m epsObl` agrees with the tabulated decimal constants `U2m0 m` (`U2_00`, `U2_10`,
`U2_20`) to within `10^{-6}` for `m = 0, 1, 2`. -/
theorem U2Trig_epsObl_close (m : ℕ) (hm : m ≤ 2) :
    |U2Trig m epsObl - U2m0 m| ≤ 1e-6 := by
  have heps1 : (0.40910509 : ℝ) < epsObl := by
    rw [epsObl]; linarith [Real.pi_gt_d6]
  have heps2 : epsObl < (0.40910523 : ℝ) := by
    rw [epsObl]; linarith [Real.pi_lt_d6]
  have hsin_mono_lo : Real.sin 0.40910509 ≤ Real.sin epsObl :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_d6]) heps1.le
  have hsin_mono_hi : Real.sin epsObl ≤ Real.sin 0.40910523 :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_d6]) heps2.le
  have hcos_mono_lo : Real.cos 0.40910523 ≤ Real.cos epsObl :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_d6]) heps2.le
  have hcos_mono_hi : Real.cos epsObl ≤ Real.cos 0.40910509 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_d6]) heps1.le
  have ht1 := sin_cos_taylor9_bounds (by norm_num : (0 : ℝ) ≤ 0.40910509)
  have ht2 := sin_cos_taylor9_bounds (by norm_num : (0 : ℝ) ≤ 0.40910523)
  have hs_lo : (0.39778842 : ℝ) ≤ Real.sin epsObl := by
    have h := ht1.1; norm_num at h; linarith [hsin_mono_lo]
  have hs_hi : Real.sin epsObl ≤ (0.39778856 : ℝ) := by
    have h := ht2.2.1; norm_num at h; linarith [hsin_mono_hi]
  have hc_lo : (0.91747709 : ℝ) ≤ Real.cos epsObl := by
    have h := ht2.2.2.1; norm_num at h; linarith [hcos_mono_lo]
  have hc_hi : Real.cos epsObl ≤ (0.91747718 : ℝ) := by
    have h := ht1.2.2.2; norm_num at h; linarith [hcos_mono_hi]
  have hs2_ne : Real.sin (epsObl / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_d6])).ne'
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm' with rfl | rfl | rfl
  · rw [U2Trig_zero_eq, U2m0_zero, U2_00_def, abs_le]
    constructor <;> nlinarith
  · rw [U2Trig_one_eq hs2_ne, U2m0_one, U2_10_def, abs_le]
    constructor <;> nlinarith
  · rw [U2Trig_two_eq hs2_ne, U2m0_two, U2_20_def, abs_le]
    constructor <;> nlinarith

end Papers.arxiv_2405_14593
