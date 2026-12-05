module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André LeClair, "Thermodynamic formulation
   of vacuum energy density in flat spacetime and potential implications for the cosmological
   constant", arXiv:2404.02350 (v1), https://arxiv.org/abs/2404.02350. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thermodynamic Formulation of Vacuum Energy Density (Sections II–III)

This module formalizes the foundational definitions and general properties from Sections II and III
of André LeClair, *Thermodynamic formulation of vacuum energy density in flat spacetime and
potential implications for the cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024):

- Cosmological constant energy density conversion and effective cosmological constant
  (Section II, eqs. `rhoLambda`, `rhoeff`, Assumption 1).
- Thermodynamic energy density `ρ`, pressure `p`, and entropy density `S` in terms of the free
  energy density `F(β)` (Section III.B, eqs. `prho`, `Entropy`).
- The completed Riemann zeta factor `χ(z) = π^{-z/2} Γ(z/2) ζ(z)` via Mathlib's
  `completedRiemannZeta`, its functional equation `χ(z) = χ(1 - z)` (eq. `func`), positivity,
  and explicit values at `D = 2, 3, 4`.
- The scaling function `c(r)` (eq. `cdef`), the thermodynamic c-theorem implication
  `c'(r) < 0 → ρ > (D - 1) p` (eq. `ctheoremeq`), and the vacuum energy density
  `ρ_vac = -c_D χ(D) m^D` (eqs. `cvac`, `rhovacC`).
- Required Properties 2, 3, and 4 (Section III.C): vanishing of `ρ_vac` for a CFT, vanishing of
  vacuum entropy, bosonic and fermionic zero-point energies in associative algebras (with an
  explicit `2 × 2` matrix witness for the CAR fermion), and vanishing of vacuum energy under
  supersymmetry and fractional supersymmetry `Q^p = H`.
- The `d`-dimensional angular integration factor `Ω_d` (Section IV.A, eq. `OmegaDef`).
-/

public section

namespace Papers.arxiv_2404_02350

open Real Complex

/-! ### Section II: Cosmological constant energy density relations -/

/-- Conversion of the cosmological constant `Λ` into an energy density
`ρ_Λ = Λ c^4 / (8 π G)` (Section II.A, eq. `rhoLambda`). -/
noncomputable def rhoLambdaFromCC (Λ c G : ℝ) : ℝ :=
  Λ * c ^ 4 / (8 * π * G)

/-- Effective cosmological constant energy density `ρ_Λ = ρ_vac + ρ_{Λ_0}`
(Section II.A, eq. `rhoeff`). -/
def rhoLambdaEff (ρvac ρΛ₀ : ℝ) : ℝ :=
  ρvac + ρΛ₀

@[simp]
theorem rhoLambdaFromCC_apply (Λ c G : ℝ) :
    rhoLambdaFromCC Λ c G = Λ * c ^ 4 / (8 * π * G) := by
  rw [rhoLambdaFromCC]

@[simp]
theorem rhoLambdaEff_apply (ρvac ρΛ₀ : ℝ) :
    rhoLambdaEff ρvac ρΛ₀ = ρvac + ρΛ₀ := by
  rw [rhoLambdaEff]

/-- Under Assumption 1 (Principle of Nothingness, `Λ_0 = 0`), the bare cosmological constant
energy density vanishes and `ρ_Λ = ρ_vac` (Section II.B, Assumption 1). -/
theorem rhoLambdaEff_of_bare_zero (ρvac c G : ℝ) :
    rhoLambdaEff ρvac (rhoLambdaFromCC 0 c G) = ρvac := by
  simp [rhoLambdaEff, rhoLambdaFromCC]

/-! ### Section III.B: Thermodynamic quantities and the completed zeta factor `χ` -/

/-- Thermodynamic energy density `ρ(β) = ∂_β (β F(β))` (Section III.B, eq. `prho`). -/
noncomputable def energyDensity (F : ℝ → ℝ) (β : ℝ) : ℝ :=
  deriv (fun x : ℝ ↦ x * F x) β

/-- Thermodynamic pressure `p(β) = -F(β)` (Section III.B, eq. `prho`). -/
def pressure (F : ℝ → ℝ) (β : ℝ) : ℝ :=
  -F β

/-- Thermodynamic entropy density `S(β) = β^2 ∂_β F(β)` (Section III.B, eq. `Entropy`). -/
noncomputable def entropyDensity (F : ℝ → ℝ) (β : ℝ) : ℝ :=
  β ^ 2 * deriv F β

@[simp]
theorem energyDensity_apply (F : ℝ → ℝ) (β : ℝ) :
    energyDensity F β = deriv (fun x : ℝ ↦ x * F x) β := by
  rw [energyDensity]

@[simp]
theorem pressure_apply (F : ℝ → ℝ) (β : ℝ) :
    pressure F β = -F β := by
  rw [pressure]

@[simp]
theorem entropyDensity_apply (F : ℝ → ℝ) (β : ℝ) :
    entropyDensity F β = β ^ 2 * deriv F β := by
  rw [entropyDensity]

/-- Product-rule expansion `ρ(β) = F(β) + β F'(β)` for differentiable free energy density. -/
theorem energyDensity_eq_add_mul_deriv {F : ℝ → ℝ} {β : ℝ} (hF : DifferentiableAt ℝ F β) :
    energyDensity F β = F β + β * deriv F β := by
  have h : HasDerivAt (fun x : ℝ ↦ x * F x) (1 * F β + β * deriv F β) β :=
    (hasDerivAt_id β).mul hF.hasDerivAt
  rw [energyDensity, h.deriv, one_mul]

/-- Thermodynamic identity `S(β) = β (ρ(β) + p(β))` (Section III.B, eq. `Entropy`). -/
theorem entropyDensity_eq_mul_add {F : ℝ → ℝ} {β : ℝ} (hF : DifferentiableAt ℝ F β) :
    entropyDensity F β = β * (energyDensity F β + pressure F β) := by
  rw [entropyDensity, pressure, energyDensity_eq_add_mul_deriv hF]
  ring

/-- The complex completed Riemann zeta factor `χ(z) = π^{-z/2} Γ(z/2) ζ(z)`
(Section III.B, eq. `cdef`), identified directly with Mathlib's `completedRiemannZeta`. -/
noncomputable def chi (z : ℂ) : ℂ :=
  completedRiemannZeta z

@[simp]
theorem chi_apply (z : ℂ) : chi z = completedRiemannZeta z := by
  rw [chi]

/-- Riemann's functional equation `χ(1 - z) = χ(z)` (Section III.B, eq. `func`). -/
theorem chi_one_sub (z : ℂ) : chi (1 - z) = chi z :=
  completedRiemannZeta_one_sub z

/-- Real-valued completed Riemann zeta factor `χ(D) = π^{-D/2} Γ(D/2) Re(ζ(D))` for `D ∈ ℝ`
(Section III.B, eq. `cdef`). -/
noncomputable def chiReal (D : ℝ) : ℝ :=
  π ^ (-D / 2) * Real.Gamma (D / 2) * (riemannZeta (D : ℂ)).re

@[simp]
theorem chiReal_apply (D : ℝ) :
    chiReal D = π ^ (-D / 2) * Real.Gamma (D / 2) * (riemannZeta (D : ℂ)).re := by
  rw [chiReal]

/-- Real zeta value as the real part of `riemannZeta (D : ℂ)`, which equals `∑' n, 1 / n^D`
for `D > 1`. -/
theorem re_riemannZeta_ofReal_eq_tsum {D : ℝ} (hD : 1 < D) :
    (riemannZeta (D : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ D := by
  have hre : 1 < (D : ℂ).re := by simpa using hD
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (D : ℂ)) = ((1 / (n : ℝ) ^ D : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  exact Complex.ofReal_re _

/-- For `D > 1`, `riemannZeta (D : ℂ)` is purely real. -/
theorem im_riemannZeta_ofReal_eq_zero {D : ℝ} (hD : 1 < D) :
    (riemannZeta (D : ℂ)).im = 0 := by
  have hre : 1 < (D : ℂ).re := by simpa using hD
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (D : ℂ)) = ((1 / (n : ℝ) ^ D : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  exact Complex.ofReal_im _

/-- Agreement between `chiReal D` and `(chi (D : ℂ)).re` for `D > 1`. -/
theorem chiReal_eq_re_chi {D : ℝ} (hD : 1 < D) :
    chiReal D = (chi (D : ℂ)).re := by
  have hre : 1 < (D : ℂ).re := by simpa using hD
  rw [chi, completedZeta_eq_tsum_of_one_lt_re hre, ← zeta_eq_tsum_one_div_nat_cpow hre]
  have hpi : (π : ℂ) ^ (-(D : ℂ) / 2) = ((π ^ (-D / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have hG : Complex.Gamma ((D : ℂ) / 2) = ((Real.Gamma (D / 2) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hpi, hG, ← Complex.ofReal_mul]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, chiReal]

/-- Strict positivity of `(riemannZeta (D : ℂ)).re` for `D > 1`. -/
theorem re_riemannZeta_pos {D : ℝ} (hD : 1 < D) : 0 < (riemannZeta (D : ℂ)).re := by
  rw [re_riemannZeta_ofReal_eq_tsum hD]
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ D) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr hD
  have hle : (1 / (1 : ℕ) ^ D : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ D := by
    exact hsum.le_tsum 1 (fun n _ ↦ by positivity)
  have h1 : (0 : ℝ) < 1 / (1 : ℕ) ^ D := by simp
  linarith

/-- Strict positivity of `chiReal D` for `D > 1`. -/
theorem chiReal_pos {D : ℝ} (hD : 1 < D) : 0 < chiReal D := by
  rw [chiReal]
  have hG : 0 < Real.Gamma (D / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < π ^ (-D / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hz : 0 < (riemannZeta (D : ℂ)).re := re_riemannZeta_pos hD
  positivity

/-- Exact value `χ(2) = π / 6`. -/
theorem chiReal_two : chiReal 2 = π / 6 := by
  rw [chiReal]
  have hpi : π ^ (-(2 : ℝ) / 2) = π⁻¹ := by
    rw [show -(2 : ℝ) / 2 = (-1 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg_one]
  have hG : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
  have hz : (riemannZeta ((2 : ℝ) : ℂ)).re = π ^ 2 / 6 := by
    norm_cast
    rw [riemannZeta_two]
    norm_cast
  rw [hpi, hG, hz]
  field_simp [Real.pi_ne_zero]

/-- Exact value `χ(3) = Re(ζ(3)) / (2 π)`. -/
theorem chiReal_three : chiReal 3 = (riemannZeta 3).re / (2 * π) := by
  rw [chiReal]
  have hG : Real.Gamma ((3 : ℝ) / 2) = √π / 2 := by
    have h1 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi : π ^ (-(3 : ℝ) / 2) = (π * √π)⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -(1 + (1 / 2 : ℝ)) by norm_num,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hz : (riemannZeta ((3 : ℝ) : ℂ)).re = (riemannZeta 3).re := by norm_cast
  rw [hpi, hG, hz]
  have hsq : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [Real.pi_ne_zero, hsq]

/-- Exact value `χ(4) = π^2 / 90`. -/
theorem chiReal_four : chiReal 4 = π ^ 2 / 90 := by
  rw [chiReal]
  have hpi : π ^ (-(4 : ℝ) / 2) = (π ^ 2)⁻¹ := by
    rw [show -(4 : ℝ) / 2 = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, sq]
  have hG : Real.Gamma ((4 : ℝ) / 2) = 1 := by
    rw [show (4 : ℝ) / 2 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hz : (riemannZeta ((4 : ℝ) : ℂ)).re = π ^ 4 / 90 := by
    norm_cast
    rw [riemannZeta_four]
    norm_cast
  rw [hpi, hG, hz]
  field_simp [Real.pi_ne_zero]

/-! ### Scaling function `c(r)`, c-theorem inequality, and vacuum energy `ρ_vac` -/

/-- Free energy density from a scaling function `c(r)` in `D` spacetime dimensions with
fundamental mass scale `m`: `F(β) = -(χ(D) / β^D) c(m β)` (Section III.B, eq. `cdef`). -/
noncomputable def freeEnergyOfScaling (D : ℕ) (m : ℝ) (c : ℝ → ℝ) (β : ℝ) : ℝ :=
  -(chiReal D / β ^ D) * c (m * β)

@[simp]
theorem freeEnergyOfScaling_apply (D : ℕ) (m : ℝ) (c : ℝ → ℝ) (β : ℝ) :
    freeEnergyOfScaling D m c β = -(chiReal D / β ^ D) * c (m * β) := by
  rw [freeEnergyOfScaling]

/-- Exact trace-anomaly relation for `F(β) = -(χ(D) / β^D) c(m β)`:
`ρ(β) - (D - 1) p(β) = -χ(D) m β^(1 - D) c'(m β)` for `β ≠ 0` and `D ≥ 1`. -/
theorem energyDensity_sub_mul_pressure {D : ℕ} (hD : 1 ≤ D) {m β : ℝ} (hβ : β ≠ 0)
    {c : ℝ → ℝ} (hc : DifferentiableAt ℝ c (m * β)) :
    energyDensity (freeEnergyOfScaling D m c) β -
      ((D : ℝ) - 1) * pressure (freeEnergyOfScaling D m c) β =
    -chiReal D * m / β ^ (D - 1) * deriv c (m * β) := by
  have hpow : ∀ x : ℝ, x ≠ 0 → x * (-(chiReal D / x ^ D) * c (m * x)) =
      -chiReal D * (x ^ (D - 1))⁻¹ * c (m * x) := by
    intro x hx
    cases D with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hx]
  have hEq : (fun x : ℝ ↦ x * freeEnergyOfScaling D m c x) =ᶠ[nhds β]
      (fun x : ℝ ↦ (-chiReal D * (x ^ (D - 1))⁻¹) * c (m * x)) := by
    filter_upwards [eventually_ne_nhds hβ] with x hx
    exact hpow x hx
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ (D - 1))⁻¹)
      (-((D - 1 : ℕ) : ℝ) * β ^ (D - 1 - 1) / (β ^ (D - 1)) ^ 2) β := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (D - 1)) (((D - 1 : ℕ) : ℝ) * β ^ (D - 1 - 1)) β :=
      hasDerivAt_pow (D - 1) β
    convert h1.inv (pow_ne_zero (D - 1) hβ) using 1
    ring
  have h1 : HasDerivAt (fun x : ℝ ↦ -chiReal D * (x ^ (D - 1))⁻¹)
      (-chiReal D * (-((D - 1 : ℕ) : ℝ) * β ^ (D - 1 - 1) / (β ^ (D - 1)) ^ 2)) β :=
    hinv.const_mul (-chiReal D)
  have h2 : HasDerivAt (fun x : ℝ ↦ c (m * x)) (deriv c (m * β) * m) β := by
    have hm : HasDerivAt (fun x : ℝ ↦ m * x) m β := by
      simpa using (hasDerivAt_id β).const_mul m
    exact hc.hasDerivAt.comp β hm
  have hmul : HasDerivAt (fun x : ℝ ↦ (-chiReal D * (x ^ (D - 1))⁻¹) * c (m * x))
      ((-chiReal D * (-((D - 1 : ℕ) : ℝ) * β ^ (D - 1 - 1) / (β ^ (D - 1)) ^ 2)) * c (m * β) +
        (-chiReal D * (β ^ (D - 1))⁻¹) * (deriv c (m * β) * m)) β :=
    h1.mul h2
  rw [energyDensity, hEq.deriv_eq, hmul.deriv, pressure, freeEnergyOfScaling]
  have hDcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub hD, Nat.cast_one]
  rw [hDcast]
  cases D with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.reduceSub, pow_zero, inv_one, Nat.cast_one, sub_self, neg_zero, zero_mul,
        zero_div, mul_zero, pow_one, mul_one, zero_add]
      ring
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have hpow1 : β ^ (j + 1) = β * β ^ j := pow_succ' β j
      have hpow2 : β ^ (j + 1 + 1) = β ^ 2 * β ^ j := by
        rw [pow_succ', pow_succ', sq]
        ring
      have hβj : β ^ j ≠ 0 := pow_ne_zero j hβ
      field_simp [hβ, hβj]
      rw [hpow1, hpow2]
      ring

/-- Thermodynamic c-theorem inequality (Section III.B, eq. `ctheoremeq`):
for `D ≥ 2`, `m > 0`, `β > 0`, if `∂_r c(r) < 0` at `r = m β` then `ρ > (D - 1) p`. -/
theorem c_theorem_inequality {D : ℕ} (hD : 2 ≤ D) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    {c : ℝ → ℝ} (hc : DifferentiableAt ℝ c (m * β)) (hneg : deriv c (m * β) < 0) :
    ((D : ℝ) - 1) * pressure (freeEnergyOfScaling D m c) β <
      energyDensity (freeEnergyOfScaling D m c) β := by
  have hdiff := energyDensity_sub_mul_pressure (by omega : 1 ≤ D) hβ.ne' hc
  have hchi : 0 < chiReal D := chiReal_pos (by exact_mod_cast (by omega : 1 < D))
  have hpos : 0 < -chiReal D * m / β ^ (D - 1) * deriv c (m * β) := by
    have h1 : 0 < chiReal D * m / β ^ (D - 1) := by positivity
    have h2 : 0 < -deriv c (m * β) := neg_pos.mpr hneg
    have hEq : -chiReal D * m / β ^ (D - 1) * deriv c (m * β) =
        (chiReal D * m / β ^ (D - 1)) * (-deriv c (m * β)) := by ring
    rw [hEq]
    exact mul_pos h1 h2
  linarith

/-- Vacuum energy density defined from the `r^D` coefficient `c_D` of the scaling function:
`ρ_vac = -c_D χ(D) m^D` (Section III.B, eq. `rhovacC`). -/
noncomputable def vacuumEnergy (D : ℕ) (cD m : ℝ) : ℝ :=
  -cD * chiReal D * m ^ D

@[simp]
theorem vacuumEnergy_apply (D : ℕ) (cD m : ℝ) :
    vacuumEnergy D cD m = -cD * chiReal D * m ^ D := by
  rw [vacuumEnergy]

/-- The `c_vac(r) = c_D r^D` term in the scaling function (Section III.B, eq. `cvac`) produces
a `β`-independent free energy density `F(β) = -c_D χ(D) m^D = ρ_vac`, equation of state
`p = -ρ`, and zero entropy `S = 0` (Property 3). -/
theorem vacuumTerm_freeEnergy_const {D : ℕ} {cD m β : ℝ} (hβ : β ≠ 0) :
    freeEnergyOfScaling D m (fun r ↦ cD * r ^ D) β = vacuumEnergy D cD m := by
  rw [freeEnergyOfScaling, vacuumEnergy, mul_pow]
  field_simp [pow_ne_zero D hβ]

theorem vacuumTerm_equation_of_state {D : ℕ} {cD m β : ℝ} (hβ : β ≠ 0) :
    energyDensity (freeEnergyOfScaling D m (fun r ↦ cD * r ^ D)) β = vacuumEnergy D cD m ∧
    pressure (freeEnergyOfScaling D m (fun r ↦ cD * r ^ D)) β = -vacuumEnergy D cD m ∧
    entropyDensity (freeEnergyOfScaling D m (fun r ↦ cD * r ^ D)) β = 0 := by
  have hF : freeEnergyOfScaling D m (fun r ↦ cD * r ^ D) =ᶠ[nhds β]
      fun _ ↦ vacuumEnergy D cD m := by
    filter_upwards [eventually_ne_nhds hβ] with x hx
    exact vacuumTerm_freeEnergy_const hx
  have hderivF : deriv (freeEnergyOfScaling D m (fun r ↦ cD * r ^ D)) β = 0 := by
    rw [hF.deriv_eq, deriv_const]
  have hmul : (fun x ↦ x * freeEnergyOfScaling D m (fun r ↦ cD * r ^ D) x) =ᶠ[nhds β]
      fun x ↦ x * vacuumEnergy D cD m := by
    filter_upwards [hF] with x hx
    rw [hx]
  have hderivMul : deriv (fun x ↦ x * freeEnergyOfScaling D m (fun r ↦ cD * r ^ D) x) β =
      vacuumEnergy D cD m := by
    rw [hmul.deriv_eq]
    have hd : HasDerivAt (fun x : ℝ ↦ x * vacuumEnergy D cD m) (1 * vacuumEnergy D cD m) β :=
      (hasDerivAt_id β).mul_const (vacuumEnergy D cD m)
    rw [hd.deriv, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [energyDensity, hderivMul]
  · rw [pressure, vacuumTerm_freeEnergy_const hβ]
  · rw [entropyDensity, hderivF, mul_zero]

/-! ### Section III.C: Required Properties 2, 3, and 4 -/

/-- Property 2 (Section III.C): for a CFT with constant scaling function `c(r) = c_uv`,
the `r^D` coefficient vanishes (`ρ_vac = 0`) and the equation of state is `ρ = (D - 1) p`
(e.g. `p = ρ / 3` in `D = 4`). -/
theorem cft_equation_of_state {D : ℕ} (hD : 1 ≤ D) {m cUV β : ℝ} (hβ : β ≠ 0) :
    energyDensity (freeEnergyOfScaling D m (fun _ ↦ cUV)) β =
      ((D : ℝ) - 1) * pressure (freeEnergyOfScaling D m (fun _ ↦ cUV)) β := by
  have h := energyDensity_sub_mul_pressure hD (m := m) hβ (c := fun _ ↦ cUV)
    (differentiableAt_const (x := m * β) cUV)
  rw [deriv_const, mul_zero] at h
  linarith

theorem cft_vacuumEnergy_zero (D : ℕ) (m : ℝ) :
    vacuumEnergy D 0 m = 0 := by
  simp [vacuumEnergy]

/-- Property 3 (Section III.C): any state satisfying `p = -ρ` has zero entropy density `S = 0`. -/
theorem entropyDensity_eq_zero_of_pressure_eq_neg {F : ℝ → ℝ} {β : ℝ}
    (hF : DifferentiableAt ℝ F β) (heos : pressure F β = -energyDensity F β) :
    entropyDensity F β = 0 := by
  rw [entropyDensity_eq_mul_add hF, heos, add_neg_cancel, mul_zero]

/-- Property 4 (Section III.C, bosonic oscillator, eq. `bose.3`): in any associative unital
`ℝ`-algebra, the canonical commutation relation `[a, a†] = a * a† - a† * a = 1` implies
`H = (ω / 2) (a a† + a† a) = ω (a† a + 1 / 2)` with zero-point shift `+ω / 2`. -/
theorem bosonic_hamiltonian_eq {A : Type*} [Ring A] [Algebra ℝ A]
    (ω : ℝ) (a adag : A) (hccr : a * adag - adag * a = 1) :
    (ω / 2) • (a * adag + adag * a) = ω • (adag * a + (1 / 2 : ℝ) • (1 : A)) := by
  have ha : a * adag = adag * a + 1 := eq_add_of_sub_eq' hccr
  rw [ha]
  have h1 : adag * a + 1 + adag * a = (2 : ℝ) • (adag * a) + 1 := by
    rw [two_smul]
    abel
  rw [h1, smul_add, smul_smul, smul_add, smul_smul]
  have h2 : ω / 2 * 2 = ω := by ring
  have h3 : ω / 2 = ω * (1 / 2) := by ring
  rw [h2, h3]

/-- Property 4 (Section III.C, classical bosonic oscillator EOM, eq. `bose.1`):
if `ϕ''(t) = -ω^2 ϕ(t)`, then the energy `H(t) = (1/2) (ϕ'(t)^2 + ω^2 ϕ(t)^2)` has zero
derivative. -/
theorem classical_oscillator_energy_deriv {ϕ : ℝ → ℝ} {ω t : ℝ}
    (h1 : DifferentiableAt ℝ ϕ t)
    (h2 : HasDerivAt (deriv ϕ) (-(ω ^ 2) * ϕ t) t) :
    HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (deriv ϕ x ^ 2 + ω ^ 2 * ϕ x ^ 2)) 0 t := by
  have hd1 : HasDerivAt (fun x ↦ deriv ϕ x ^ 2)
      (2 * deriv ϕ t ^ (2 - 1) * (-(ω ^ 2) * ϕ t)) t :=
    h2.pow 2
  have hd2 : HasDerivAt (fun x ↦ ω ^ 2 * ϕ x ^ 2)
      (ω ^ 2 * (2 * ϕ t ^ (2 - 1) * deriv ϕ t)) t :=
    (h1.hasDerivAt.pow 2).const_mul (ω ^ 2)
  have hsum := (hd1.add hd2).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  ring

/-- Property 4 (Section III.C, fermionic oscillator, line 661): in any associative unital
`ℝ`-algebra, the canonical anticommutation relation `{b, b†} = b * b† + b† * b = 1` implies
`H = (ω / 2) (b† b - b b†) = ω (b† b - 1 / 2)` with zero-point shift `-ω / 2`. -/
theorem fermionic_hamiltonian_eq {A : Type*} [Ring A] [Algebra ℝ A]
    (ω : ℝ) (b bdag : A) (hcar : b * bdag + bdag * b = 1) :
    (ω / 2) • (bdag * b - b * bdag) = ω • (bdag * b - (1 / 2 : ℝ) • (1 : A)) := by
  have hb : b * bdag = 1 - bdag * b := eq_sub_of_add_eq hcar
  rw [hb]
  have h1 : bdag * b - (1 - bdag * b) = (2 : ℝ) • (bdag * b) - 1 := by
    rw [two_smul]
    abel
  rw [h1, smul_sub, smul_smul, smul_sub, smul_smul]
  have h2 : ω / 2 * 2 = ω := by ring
  have h3 : ω / 2 = ω * (1 / 2) := by ring
  rw [h2, h3]

/-- Non-vacuity witness for the fermionic CAR algebra: explicit `2 × 2` real matrices
`b = E_{01}`, `b† = E_{10}` satisfying `{b, b†} = I`, `b^2 = (b†)^2 = 0`, and vacuum
eigenvalue `-ω / 2` on `e_0 = ![1, 0]`. -/
theorem fermionic_car_matrix_witness (ω : ℝ) :
    let b : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let bdag : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
    b * bdag + bdag * b = 1 ∧ b * b = 0 ∧ bdag * bdag = 0 ∧
      ((ω / 2) • (bdag * b - b * bdag)).mulVec ![1, 0] = (-(ω / 2)) • ![1, 0] := by
  intro b bdag
  have hbb : b * bdag = ![![1, 0], ![0, 0]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [b, bdag]
  have hbd : bdag * b = ![![0, 0], ![0, 1]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [b, bdag]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.add_apply, hbb, hbd, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [b]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [bdag]
  · have hdiff : bdag * b - b * bdag = ![![-1, 0], ![0, 1]] := by
      ext i j
      rw [Matrix.sub_apply, hbd, hbb]
      fin_cases i <;> fin_cases j <;> norm_num
    ext i
    rw [Matrix.smul_mulVec, hdiff]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp

/-- Property 4 (Section III.C, SUSY and fractional SUSY, lines 667–675):
if the Hamiltonian is a positive power `H = Q^p` (`p ≥ 1`, e.g. `p = 2` for SUSY or even `p`
for fractional SUSY) of a conserved charge `Q`, and `Q |vac⟩ = 0`, then `H |vac⟩ = 0` and
`⟨vac | H | vac⟩ = 0`. -/
theorem fractional_susy_vacuum_energy_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (Q : E →ₗ[ℂ] E) {p : ℕ} (hp : 1 ≤ p)
    (vac : E) (hQ : Q vac = 0) :
    (Q ^ p) vac = 0 ∧ inner ℂ vac ((Q ^ p) vac) = 0 := by
  have hQp : (Q ^ p) vac = 0 := by
    cases p with
    | zero => omega
    | succ k =>
      rw [pow_succ, mul_apply_eq_comp, hQ, map_zero]
  exact ⟨hQp, by rw [hQp, inner_zero_right]⟩

/-! ### Section IV.A: Angular phase-space factor `Ω_d` -/

/-- Angular phase-space integration factor
`Ω_d = 1 / (Γ(d/2) 2^{d-1} π^{d/2})` appearing in `∫ d^d k / (2π)^d = Ω_d ∫ k^{d-1} dk`
(Section IV.A, eq. `OmegaDef`). -/
noncomputable def omegaD (d : ℕ) : ℝ :=
  (Real.Gamma (d / 2 : ℝ) * 2 ^ (d - 1) * π ^ (d / 2 : ℝ))⁻¹

@[simp]
theorem omegaD_apply (d : ℕ) :
    omegaD d = (Real.Gamma (d / 2 : ℝ) * 2 ^ (d - 1) * π ^ (d / 2 : ℝ))⁻¹ := by
  rw [omegaD]

theorem omegaD_pos {d : ℕ} (hd : 1 ≤ d) : 0 < omegaD d := by
  rw [omegaD]
  have hG : 0 < Real.Gamma (d / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < π ^ (d / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

theorem omegaD_one : omegaD 1 = 1 / π := by
  rw [omegaD]
  have hG : Real.Gamma ((1 : ℕ) / 2 : ℝ) = √π := by
    simpa using Real.Gamma_one_half_eq
  have hpi : π ^ ((1 : ℕ) / 2 : ℝ) = √π := by
    simp [Real.sqrt_eq_rpow]
  rw [hG, hpi]
  simp only [Nat.sub_self, pow_zero, mul_one, Real.mul_self_sqrt Real.pi_pos.le, one_div]

theorem omegaD_two : omegaD 2 = 1 / (2 * π) := by
  rw [omegaD]
  norm_num [one_div]

theorem omegaD_three : omegaD 3 = 1 / (2 * π ^ 2) := by
  rw [omegaD]
  have hG : Real.Gamma ((3 : ℕ) / 2 : ℝ) = √π / 2 := by
    have h1 : ((3 : ℕ) / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi : π ^ ((3 : ℕ) / 2 : ℝ) = π * √π := by
    have h1 : ((3 : ℕ) / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hG, hpi]
  have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hcalc : √π / 2 * 2 ^ (3 - 1) * (π * √π) = 2 * π ^ 2 := by
    calc √π / 2 * 2 ^ (3 - 1) * (π * √π)
        = 2 * π * (√π * √π) := by norm_num; ring
      _ = 2 * π * π := by rw [hsq]
      _ = 2 * π ^ 2 := by ring
  rw [hcalc, one_div]

/-- Recursion relation `Ω_{d+2} / Ω_d = 1 / (2 π d)` for `d ≥ 1`. -/
theorem omegaD_add_two {d : ℕ} (hd : 1 ≤ d) :
    omegaD (d + 2) = omegaD d / (2 * π * d) := by
  rw [omegaD, omegaD]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hG : Real.Gamma (((d + 2 : ℕ) : ℝ) / 2) = (d / 2 : ℝ) * Real.Gamma (d / 2 : ℝ) := by
    have h1 : ((d + 2 : ℕ) : ℝ) / 2 = (d / 2 : ℝ) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one (by positivity)]
  have hpi : π ^ (((d + 2 : ℕ) : ℝ) / 2) = π ^ (d / 2 : ℝ) * π := by
    have h1 : ((d + 2 : ℕ) : ℝ) / 2 = (d / 2 : ℝ) + 1 := by push_cast; ring
    rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hpow : (2 : ℝ) ^ (d + 2 - 1) = 4 * 2 ^ (d - 1) := by
    have h1 : d + 2 - 1 = (d - 1) + 2 := by omega
    rw [h1, pow_add]
    ring
  rw [hG, hpi, hpow]
  have hGne : Real.Gamma (d / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpine : π ^ (d / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hGne, hpine, Real.pi_ne_zero, hd_pos.ne']
  ring

/-! ### Einstein equation vacuum shift, partition function, and Majorana modes -/

/-- Einstein equation vacuum-stress absorption (Section II.A, eqs. `GRCosmo, Tvac, rhoeff`):
moving `Λ₀ g` and `⟨T⟩ = -ρ_vac g` together yields the effective cosmological constant
`Λ = Λ₀ + (8 π G / c^4) ρ_vac` with energy density `ρ_Λ = ρ_vac + ρ_{Λ₀}`. -/
theorem einsteinTensorVacuum_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Gtensor g T : E) (Λ₀ ρvac GNewton c : ℝ) (hc : c ≠ 0) (hG : GNewton ≠ 0)
    (hEinstein : Gtensor + Λ₀ • g = (8 * π * GNewton / c ^ 4) • (T + (-ρvac) • g)) :
    Gtensor + (Λ₀ + (8 * π * GNewton / c ^ 4) * ρvac) • g = (8 * π * GNewton / c ^ 4) • T ∧
      rhoLambdaFromCC (Λ₀ + (8 * π * GNewton / c ^ 4) * ρvac) c GNewton =
        rhoLambdaEff ρvac (rhoLambdaFromCC Λ₀ c GNewton) := by
  refine ⟨?_, ?_⟩
  · have h1 : Gtensor + Λ₀ • g + ((8 * π * GNewton / c ^ 4) * ρvac) • g =
        (8 * π * GNewton / c ^ 4) • T := by
      calc Gtensor + Λ₀ • g + ((8 * π * GNewton / c ^ 4) * ρvac) • g
          = (8 * π * GNewton / c ^ 4) • (T + (-ρvac) • g) +
              ((8 * π * GNewton / c ^ 4) * ρvac) • g := by rw [hEinstein]
        _ = (8 * π * GNewton / c ^ 4) • T +
              (((8 * π * GNewton / c ^ 4) * (-ρvac)) • g +
              ((8 * π * GNewton / c ^ 4) * ρvac) • g) := by
            rw [smul_add, smul_smul, add_assoc]
        _ = (8 * π * GNewton / c ^ 4) • T := by
            rw [← add_smul, mul_neg, neg_add_cancel, zero_smul, add_zero]
    simpa only [add_smul, add_assoc] using h1
  · rw [rhoLambdaFromCC_apply, rhoLambdaEff_apply, rhoLambdaFromCC_apply]
    field_simp [hc, hG, Real.pi_ne_zero]
    ring

/-- Under Assumption 1 (void universe `Gtensor = 0`, `T = 0`, `⟨T⟩ = 0`) on a non-vanishing metric
`g ≠ 0`, Einstein's equation forces `Λ₀ = 0` (Section II.B, Assumption 1). -/
theorem minkowski_void_forces_bare_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {g : E} (hg : g ≠ 0) (Λ₀ : ℝ) (hvoid : Λ₀ • g = 0) :
    Λ₀ = 0 :=
  (smul_eq_zero.mp hvoid).resolve_right hg

/-- Classical FLRW stress tensor `T_{μν} = diag(ρ, p, p, p)` matches the vacuum form `-ρ g_{μν}`
for `g_{μν} = diag(-1, 1, 1, 1)` iff `p = -ρ` (Section II.A, eqs. `Trhop, Tvac`). -/
theorem flrwStressTensor_vacuum_eq (ρ p : ℝ) :
    Matrix.diagonal ![ρ, p, p, p] = (-ρ) • Matrix.diagonal ![-1, 1, 1, 1] ↔ p = -ρ := by
  constructor
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 1) h
    simpa using h11
  · intro hp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp]

/-- Finite-spectrum partition function `Z(β) = ∑_i exp(-β E_i)` (Section III.B, eq. `Z`). -/
noncomputable def partitionFunction {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-β * E i)

@[simp]
theorem partitionFunction_apply {n : ℕ} (E : Fin n → ℝ) (β : ℝ) :
    partitionFunction E β = ∑ i : Fin n, Real.exp (-β * E i) := by
  rw [partitionFunction]

/-- Free energy density from `Z(β)`: `F(β) = -(1 / (β V)) log Z(β)` (Section III.B, eq. `Z`). -/
noncomputable def freeEnergyOfPartition {n : ℕ} (E : Fin n → ℝ) (V β : ℝ) : ℝ :=
  -(1 / (β * V)) * Real.log (partitionFunction E β)

@[simp]
theorem freeEnergyOfPartition_apply {n : ℕ} (E : Fin n → ℝ) (V β : ℝ) :
    freeEnergyOfPartition E V β = -(1 / (β * V)) * Real.log (partitionFunction E β) := by
  rw [freeEnergyOfPartition]

theorem partitionFunction_pos {n : ℕ} (hn : 1 ≤ n) (E : Fin n → ℝ) (β : ℝ) :
    0 < partitionFunction E β := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Thermal expectation value of energy density `ρ = ∂_β(β F) = (∑ E_i e^{-β E_i}) / (V Z)`
(Section III.B, eqs. `Z, prho`). -/
theorem energyDensity_freeEnergyOfPartition {n : ℕ} (hn : 1 ≤ n) (E : Fin n → ℝ) {V β : ℝ}
    (hV : V ≠ 0) (hβ : β ≠ 0) :
    energyDensity (freeEnergyOfPartition E V) β =
      (∑ i : Fin n, E i * Real.exp (-β * E i)) / (V * partitionFunction E β) := by
  have hZ_pos : 0 < partitionFunction E β := partitionFunction_pos hn E β
  have hZ_deriv : HasDerivAt (partitionFunction E) (-∑ i : Fin n, E i * Real.exp (-β * E i)) β := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun x : ℝ ↦ Real.exp (-x * E i)) (-E i * Real.exp (-β * E i)) β := by
      intro i _
      have hlin : HasDerivAt (fun x : ℝ ↦ -x * E i) (-E i) β := by
        simpa using ((hasDerivAt_id' β).neg.mul_const (E i)).congr_deriv (by ring)
      simpa only [mul_comm (Real.exp _)] using hlin.exp
    convert HasDerivAt.sum hterm using 1
    · ext x; simp [partitionFunction]
    · simp only [Finset.sum_neg_distrib, neg_mul]
  have hlog : HasDerivAt (fun x : ℝ ↦ -(1 / V) * Real.log (partitionFunction E x))
      ((∑ i : Fin n, E i * Real.exp (-β * E i)) / (V * partitionFunction E β)) β := by
    have h1 := (hZ_deriv.log hZ_pos.ne').const_mul (-(1 / V))
    refine h1.congr_deriv ?_
    rw [mul_div_assoc', neg_mul_neg, one_div, inv_mul_eq_div, div_div]
  have hEq : (fun x : ℝ ↦ x * freeEnergyOfPartition E V x) =ᶠ[nhds β]
      (fun x : ℝ ↦ -(1 / V) * Real.log (partitionFunction E x)) := by
    filter_upwards [eventually_ne_nhds hβ] with x hx
    rw [freeEnergyOfPartition_apply]
    field_simp [hx, hV]
  rw [energyDensity, hEq.deriv_eq, hlog.deriv]

/-- Non-negativity of entropy density `S(β) = β^2 ∂_β F(β) ≥ 0` for any finite-spectrum partition
function with `V > 0` and `β ≠ 0` (Section III.B, eqs. `Z, Entropy`). -/
theorem entropyDensity_freeEnergyOfPartition_nonneg {n : ℕ} (hn : 1 ≤ n) (E : Fin n → ℝ)
    {V β : ℝ} (hV : 0 < V) (hβ : β ≠ 0) :
    0 ≤ entropyDensity (freeEnergyOfPartition E V) β := by
  have hZ_pos : 0 < partitionFunction E β := partitionFunction_pos hn E β
  have hdiff : DifferentiableAt ℝ (freeEnergyOfPartition E V) β := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ ↦ -(1 / (x * V))) β := by
      have hm : HasDerivAt (fun x : ℝ ↦ x * V) V β := by
        simpa using (hasDerivAt_id' β).mul_const V
      have hi : DifferentiableAt ℝ (fun x : ℝ ↦ -(x * V)⁻¹) β :=
        (hm.inv (mul_ne_zero hβ hV.ne')).neg.differentiableAt
      simpa only [one_div] using hi
    have hZ_diff : DifferentiableAt ℝ (partitionFunction E) β := by
      refine DifferentiableAt.fun_sum fun i _ ↦ ?_
      exact (((differentiableAt_id).neg).mul_const (E i)).exp
    exact h1.mul (hZ_diff.log hZ_pos.ne')
  rw [entropyDensity_eq_mul_add hdiff, energyDensity_freeEnergyOfPartition hn E hV.ne' hβ,
    pressure_apply, freeEnergyOfPartition_apply]
  have hprob : ∀ i : Fin n,
      0 ≤ Real.exp (-β * E i) / partitionFunction E β *
        (-Real.log (Real.exp (-β * E i) / partitionFunction E β)) := by
    intro i
    have hnum_pos : 0 < Real.exp (-β * E i) := Real.exp_pos _
    have hle_sum : Real.exp (-β * E i) ≤ partitionFunction E β :=
      Finset.single_le_sum (f := fun j : Fin n ↦ Real.exp (-β * E j))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    have hp_le1 : Real.exp (-β * E i) / partitionFunction E β ≤ 1 :=
      (div_le_one hZ_pos).mpr hle_sum
    have hp_pos : 0 < Real.exp (-β * E i) / partitionFunction E β := div_pos hnum_pos hZ_pos
    exact mul_nonneg hp_pos.le (neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le1))
  have hsum_nonneg :
      0 ≤ (1 / V) * ∑ i : Fin n, Real.exp (-β * E i) / partitionFunction E β *
        (-Real.log (Real.exp (-β * E i) / partitionFunction E β)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hprob i)
  refine hsum_nonneg.trans_eq ?_
  have hlog_eq : ∀ i : Fin n,
      Real.exp (-β * E i) / partitionFunction E β *
        (-Real.log (Real.exp (-β * E i) / partitionFunction E β)) =
      (β * (E i * Real.exp (-β * E i)) +
        Real.exp (-β * E i) * Real.log (partitionFunction E β)) / partitionFunction E β := by
    intro i
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    ring
  simp_rw [hlog_eq, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← partitionFunction_apply]
  field_simp [hV.ne', hZ_pos.ne']

/-- Property 4 (Section III.C, Majorana fermion modes, lines 655–662): for nilpotent Grassmann
modes `b^2 = (b†)^2 = 0`, the time-dependent expansion
`ψ = (b e^{i ω t} + b† e^{-i ω t}) / √2`, `ψ̄ = (-b e^{i ω t} + b† e^{-i ω t}) / √2` yields the
time-independent Hamiltonian `ω ψ̄ ψ = (ω / 2) (b† b - b b†)`. -/
theorem majorana_mode_hamiltonian {A : Type*} [Ring A] [Algebra ℂ A]
    (ω t : ℝ) (b bdag : A) (hb2 : b * b = 0) (hbd2 : bdag * bdag = 0) :
    let epos : ℂ := Complex.exp (Complex.I * ω * t)
    let eneg : ℂ := Complex.exp (-Complex.I * ω * t)
    let ψ : A := ((1 / √2 : ℝ) : ℂ) • (epos • b + eneg • bdag)
    let ψbar : A := ((1 / √2 : ℝ) : ℂ) • (-epos • b + eneg • bdag)
    (ω : ℂ) • (ψbar * ψ) = ((ω / 2 : ℝ) : ℂ) • (bdag * b - b * bdag) := by
  intro epos eneg ψ ψbar
  have hinv : epos * eneg = 1 := by
    dsimp only [epos, eneg]
    rw [← Complex.exp_add, show Complex.I * (ω : ℂ) * (t : ℂ) + -Complex.I * (ω : ℂ) * (t : ℂ) = 0
      by ring, Complex.exp_zero]
  have hinv' : eneg * epos = 1 := by rw [mul_comm, hinv]
  have hsq : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hprod : ψbar * ψ = ((1 / 2 : ℝ) : ℂ) • (bdag * b - b * bdag) := by
    dsimp only [ψbar, ψ]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hsq]
    congr 1
    simp only [mul_add, add_mul, neg_smul, neg_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hb2, hbd2, smul_zero, neg_zero, add_zero, zero_add]
    rw [smul_neg, smul_smul, smul_smul, hinv, hinv', one_smul, one_smul]
    abel
  rw [hprod, smul_smul, ← Complex.ofReal_mul]
  congr 2
  ring

end Papers.arxiv_2404_02350
